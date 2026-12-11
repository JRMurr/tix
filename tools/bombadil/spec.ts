// =============================================================================
// Bombadil spec: tix LSP inside Helix
// =============================================================================
//
// Helix runs with two vertically split views (see `run.sh`), each showing a
// file from a fixture workspace whose on-disk contents type-check cleanly.
// Bombadil types random edits, undoes and redoes them, and switches views.
//
// Oracle: Helix marks a buffer `[+]` while it differs from disk. Once every
// buffer is back to its on-disk text, the server must report no diagnostics.
// This catches stale results (an edit → revert that leaves an error behind),
// including cross-file staleness through imports.

import { always, eventually, now } from "@antithesishq/bombadil";
import { actions, extract, weighted } from "@antithesishq/bombadil/terminal";
export { exitSuccess } from "@antithesishq/bombadil/terminal/defaults/properties";

/** Upper bound on how long the server may take to catch up after a revert. */
const SETTLE_SECONDS = 5;

/** Helix draws this between vertically split views. */
const VIEW_SEPARATOR = "│";

/** Helix's statusline glyph for each diagnostic severity present. */
const DIAGNOSTIC_GLYPH = "●";

const MODIFIED_MARKER = "[+]";

const ESCAPE = "\x1b";

/** Ctrl-w w: focus the next view. */
const NEXT_VIEW = "\x17w";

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

type View = { file: string; modified: boolean; diagnostics: boolean };

const views = extract((state): View[] => {
  const statusRow = state.grid.size.rows - 2;
  const text = state.grid.rowText(statusRow);

  return text.split(VIEW_SEPARATOR).map((segment) => ({
    file: segment.match(/[\w.-]+\.nix/)?.[0] ?? "",
    modified: segment.includes(MODIFIED_MARKER),
    diagnostics: segment.includes(DIAGNOSTIC_GLYPH),
  }));
});

function allUnmodified(): boolean {
  const current = views.current ?? [];
  return current.length > 0 && current.every((view) => !view.modified);
}

function anyDiagnostics(): boolean {
  return (views.current ?? []).some((view) => view.diagnostics);
}

/**
 * Once every buffer matches disk, diagnostics clear within the settle time,
 * unless an edit makes some buffer differ again first.
 */
export const revertClearsDiagnostics = always(
  now(allUnmodified).implies(
    eventually(() => !anyDiagnostics() || !allUnmodified()).within(SETTLE_SECONDS, "seconds"),
  ),
);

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
  10,
  { TypeText: { Regexp: `${escapeRegex(mode)}${oneOf(...SNIPPETS).Regexp}\\x1b` } },
]);

/** Keys that never change a buffer. */
const noOps: Weighted[] = [
  [6, { TypeText: oneOf(ESCAPE) }],
  [3, { TypeText: oneOf("h", "j", "k", "l", "w", "b", "gg", "ge") }],
  [1, { TypeText: oneOf(NEXT_VIEW) }],
];

const edits: Weighted[] = [
  ...insertSnippet,
  [20, { TypeText: oneOf("u", "uu", "uuu") }],
  [5, { TypeText: oneOf("U") }],
  [5, { TypeText: oneOf("d", "xd") }],
  [5, { TypeText: oneOf(RELOAD_ALL) }],
];

/** Scale a group's weights so the group as a whole weighs `total`. */
function scaled(group: Weighted[], total: number): Weighted[] {
  const sum = group.reduce((acc, [weight]) => acc + weight, 0);
  return group.map(([weight, action]) => [(weight * total) / sum, action]);
}

/**
 * While every buffer matches disk, mostly dwell (no-ops) so the settle time
 * elapses and the oracle can judge; otherwise mostly edit.
 */
export const helixEditing = actions(() => {
  const dwelling = allUnmodified();
  const groups = dwelling
    ? [...scaled(noOps, 85), ...scaled(edits, 15)]
    : [...scaled(noOps, 25), ...scaled(edits, 75)];

  return {
    branches: groups.map(([weight, action]) => [Math.max(1, Math.round(weight)), { value: action }]),
  };
});
