// =============================================================================
// Bombadil spec: tix LSP inside Helix
// =============================================================================
//
// Helix runs with two vertically split views (see `run.sh`), each showing a
// file from a fixture workspace.
// Bombadil types random edits, replaces whole buffers with reference-checked
// texts, undoes, redoes, reloads and switches views, in bursts separated by
// dwells that let the server settle. The spec reads each view's buffer text
// and diagnostic counts (per severity) straight off the screen; Helix's
// config (`helix/`) keeps the screen parseable.
//
// Run: `dev bombadil [fixture-dir] [bombadil args]`, e.g.
//   dev bombadil tools/bombadil/fixtures/chain --time-limit 10m --exit-on-violation
// Fixtures: a dir of .nix files (the first two, sorted, are opened) plus an
// optional `variants.json` mapping each opened file to replacement texts.
//
// Specs can't run processes, so `run.sh` precomputes the reference with
// `tix inspect` and generates `expected.ts`.
//
// Properties:
// - revertClearsDiagnostics: once every buffer matches disk (`[+]` gone),
//   diagnostics return to the on-disk reference (none, for a clean fixture)
//   within the settle time.
// - matchesReference: whenever the buffers hold texts `run.sh` checked with
//   `tix inspect` (on-disk texts and `variants.json` combinations), Helix
//   shows the same error and warning counts per file within the settle time.
//   Catches missing, extra and stale diagnostics, including cross-file ones.
// - historyIndependent: buffer texts determine settled diagnostics. Whenever
//   texts and diagnostics hold still for the settle time, the counts must
//   equal those of every earlier settled visit to the same texts, whatever
//   edits led there. Covers the random texts the reference never checked.

import { always, eventually, now } from "@antithesishq/bombadil";
import { actions, extract, type GridCell } from "@antithesishq/bombadil/terminal";
export { exitSuccess } from "@antithesishq/bombadil/terminal/defaults/properties";
import { DISK_KEY, EXPECTED, TEXTS, VISIBLE_FILES } from "./expected.ts";

/** Upper bound on how long the server may take to catch up after an edit. */
const SETTLE_SECONDS = 5;
const SETTLE_MS = SETTLE_SECONDS * 1000;

/** Helix draws this between vertically split views. */
const VIEW_SEPARATOR = "│";

/** Helix's statusline glyph for each diagnostic severity present. */
const DIAGNOSTIC_GLYPH = "●";

/** Glyph colors pinned by `helix/themes/bombadil.toml`. */
const ERROR_RGB = { r: 255, g: 0, b: 0 };
const WARNING_RGB = { r: 255, g: 255, b: 0 };

const MODIFIED_MARKER = "[+]";

/** Mode names Helix shows only in the focused view's statusline. */
const FOCUS_MODES = ["NOR", "INS", "SEL"];

const ESCAPE = "\x1b";

/** Ctrl-w w: focus the next view. */
const NEXT_VIEW = "\x17w";

/** Separates per-file texts in a buffer-contents key (matches `run.sh`). */
const KEY_SEPARATOR = "\u0000";

/** Nix fragments to insert: mixes valid edits, type errors and parse errors. */
const SNIPPETS = [
  " + z",
  " + 1",
  " + \"s\"",
  " ",
  "x",
  ".y",
  "lib.",
  "(",
  ")",
  "{",
  "}",
  ";",
  "let q = 1; in q",
  "import ./lib.nix",
  "{ y = 2; }",
];

// -----------------------------------------------------------------------------
// Reading the screen
// -----------------------------------------------------------------------------

type Counts = { errors: number; warnings: number };

type View = {
  file: string;
  focused: boolean;
  modified: boolean;
  /** Buffer text, or null when it may not be fully on screen. */
  text: string | null;
} & Counts;

function sameRgb(cell: GridCell, rgb: { r: number; g: number; b: number }): boolean {
  const color = cell.style.foregroundColor;
  if (typeof color !== "object" || !("RGB" in color)) return false;

  return color.RGB.r === rgb.r && color.RGB.g === rgb.g && color.RGB.b === rgb.b;
}

function cellsText(cells: GridCell[]): string {
  return cells.map((cell) => cell.contents).join("");
}

/** Error and warning counts from one view's statusline cells. */
function statusCounts(cells: GridCell[]): Counts {
  const counts = { errors: 0, warnings: 0 };

  cells.forEach((cell, column) => {
    if (cell.contents !== DIAGNOSTIC_GLYPH) return;

    const count = Number(cellsText(cells.slice(column + 1)).match(/^\s*(\d+)/)?.[1] ?? 0);
    if (sameRgb(cell, ERROR_RGB)) counts.errors += count;
    if (sameRgb(cell, WARNING_RGB)) counts.warnings += count;
  });

  return counts;
}

/**
 * A view's buffer text: its rows with trailing blanks trimmed. Null when a row
 * nearly fills the view, since it may be cut off or scrolled horizontally.
 */
function viewText(rows: GridCell[][]): string | null {
  const lines = rows.map((cells) => cellsText(cells).trimEnd());
  const width = rows[0]?.length ?? 0;
  if (lines.some((line) => line.length >= width - 1)) return null;

  while (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
  return lines.join("\n");
}

const views = extract((state): View[] => {
  const statusRow = state.grid.size.rows - 2;
  const status = state.grid.row(statusRow);

  // Column ranges of the views, split at the statusline separators.
  const bounds: [number, number][] = [];
  let start = 0;
  status.forEach((cell, column) => {
    if (cell.contents !== VIEW_SEPARATOR) return;
    bounds.push([start, column]);
    start = column + 1;
  });
  bounds.push([start, status.length]);

  const contentRows = Array.from({ length: statusRow }, (_, row) => state.grid.row(row));

  return bounds.map(([from, to]) => {
    const statusCells = status.slice(from, to);
    const segment = cellsText(statusCells);

    return {
      file: segment.match(/[\w.-]+\.nix/)?.[0] ?? "",
      focused: FOCUS_MODES.some((mode) => segment.includes(` ${mode} `)),
      modified: segment.includes(MODIFIED_MARKER),
      text: viewText(contentRows.map((cells) => cells.slice(from, to))),
      ...statusCounts(statusCells),
    };
  });
});

function viewOf(file: string, shown: View[] = views.current ?? []): View | undefined {
  return shown.find((view) => view.file === file);
}

/** The visible buffers' texts as one key (like `run.sh`), or null if unreadable. */
function contentsKey(shown: View[] = views.current ?? []): string | null {
  const texts = VISIBLE_FILES.map((file) => viewOf(file, shown)?.text ?? null);
  if (texts.some((text) => text === null)) return null;

  return texts.join(KEY_SEPARATOR);
}

/** Per-file diagnostic counts as shown, e.g. `leaf.nix:0/0 main.nix:1/0`. */
function shownCounts(shown: View[]): string {
  return VISIBLE_FILES.map((file) => {
    const view = viewOf(file, shown);
    return `${file}:${view?.errors ?? "?"}/${view?.warnings ?? "?"}`;
  }).join(" ");
}

function allUnmodified(): boolean {
  const current = views.current ?? [];
  return current.length > 0 && current.every((view) => !view.modified);
}

// -----------------------------------------------------------------------------
// Properties
// -----------------------------------------------------------------------------

type Expected = Record<string, Counts>;

/** Whether every visible file shows the expected counts. */
function showsExpected(expected: Expected): boolean {
  return VISIBLE_FILES.every((file) => {
    const view = viewOf(file);
    const want = expected[file];
    return (
      view !== undefined &&
      want !== undefined &&
      view.errors === want.errors &&
      view.warnings === want.warnings
    );
  });
}

/** Reference counts for the on-disk texts (all zero for a clean fixture). */
const ON_DISK: Expected = EXPECTED[DISK_KEY] ?? {};

/**
 * Once every buffer matches disk, diagnostics return to the on-disk
 * reference within the settle time, unless an edit makes some buffer differ
 * again first. Uses Helix's `[+]` flag, so it works when texts aren't readable.
 */
export const revertClearsDiagnostics = always(
  now(allUnmodified).implies(
    eventually(() => showsExpected(ON_DISK) || !allUnmodified()).within(SETTLE_SECONDS, "seconds"),
  ),
);

/**
 * Whenever the buffers hold reference-checked texts, the shown counts reach
 * the reference's within the settle time, unless the texts change first.
 */
export const matchesReference = always(() => {
  const key = contentsKey();
  const expected = key === null ? undefined : EXPECTED[key];
  if (expected === undefined) return true;

  return eventually(() => contentsKey() !== key || showsExpected(expected)).within(
    SETTLE_SECONDS,
    "seconds",
  );
});

type Settled = {
  /** Shown counts if texts and counts held still for the settle time. */
  counts: string | null;
  /** Counts from an earlier settled visit to the same texts, if different. */
  conflict: string | null;
};

/** Settled counts seen per buffer-contents key, across the whole run. */
const settledHistory = new Map<string, string>();
let lastObservation = "";
let observedSince = 0;

/**
 * Tracks how long the texts and counts have held still. Mutates module state,
 * relying on Bombadil running each extractor once per state, in order.
 */
const settled = views.map((shown): Settled => {
  const key = contentsKey(shown);
  const counts = shownCounts(shown);
  const time = Date.now();

  const observation = `${key}${KEY_SEPARATOR}${counts}`;
  if (observation !== lastObservation) {
    lastObservation = observation;
    observedSince = time;
  }
  if (key === null || time - observedSince < SETTLE_MS) return { counts: null, conflict: null };

  const earlier = settledHistory.get(key);
  if (earlier === undefined) settledHistory.set(key, counts);

  return { counts, conflict: earlier !== undefined && earlier !== counts ? earlier : null };
});

/** Same texts ⇒ same settled counts, regardless of edit history. */
export const historyIndependent = always(() => settled.current.conflict === null);

// -----------------------------------------------------------------------------
// Actions
// -----------------------------------------------------------------------------

function escapeRegex(literal: string): string {
  return literal.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

/** Regexp generator matching exactly one of `literals`. */
function oneOf(...literals: string[]): { Regexp: string } {
  return { Regexp: `(?:${literals.map(escapeRegex).join("|")})` };
}

/** Revert every buffer to its on-disk text (sent to the server as didChange). */
const RELOAD_ALL = ":reload-all\r";

/** Action templates with their relative weights. */
type Weighted = [number, { TypeText: { Regexp: string } }];

const insertSnippet: Weighted[] = ["i", "a", "A"].map((mode) => [
  5,
  { TypeText: { Regexp: `${escapeRegex(mode)}${oneOf(...SNIPPETS).Regexp}\\x1b` } },
]);

/** Keys that never change a buffer. */
const noOps: Weighted[] = [
  [6, { TypeText: oneOf(ESCAPE) }],
  [3, { TypeText: oneOf("h", "j", "k", "l", "w", "b", "gg", "ge") }],
  [1, { TypeText: oneOf(NEXT_VIEW) }],
];

/**
 * Replace the focused buffer (`%c`: change the whole file) with a
 * reference-checked text, so the buffers often land on combinations
 * `matchesReference` can judge.
 *
 * One buffer per action: an Escape followed by more keys in the same write
 * reads as Alt+key, so `…\x1b\x17w…` can't chain into the other view.
 */
function replaceFocused(): Weighted[] {
  const focused = (views.current ?? []).find((view) => view.focused)?.file;
  const texts = focused === undefined ? [] : (TEXTS[focused] ?? []);
  if (texts.length === 0) return [];

  return [[25, { TypeText: { Regexp: `%c${oneOf(...texts).Regexp}\\x1b` } }]];
}

function edits(): Weighted[] {
  return [
    ...insertSnippet,
    ...replaceFocused(),
    [10, { TypeText: oneOf(NEXT_VIEW) }],
    [20, { TypeText: oneOf("u", "uu", "uuu") }],
    [5, { TypeText: oneOf("U") }],
    [5, { TypeText: oneOf("d", "xd") }],
    [10, { TypeText: oneOf(RELOAD_ALL) }],
  ];
}

/** Chance that a burst of edits ends and a dwell begins. */
const DWELL_CHANCE = 0.35;

/** A dwell outlasts the settle time so every property gets to judge. */
const DWELL_MS = SETTLE_MS + 2000;

/** Until when only no-ops are generated. */
let dwellUntil = 0;

/**
 * Bursts of edits separated by dwells of no-ops, so the server settles on the
 * burst's result and the properties can judge it.
 */
export const helixEditing = actions(() => {
  const time = Date.now();
  if (time >= dwellUntil && Math.random() < DWELL_CHANCE) dwellUntil = time + DWELL_MS;

  const group = time < dwellUntil ? noOps : edits();
  return { branches: group.map(([weight, action]) => [weight, { value: action }]) };
});
