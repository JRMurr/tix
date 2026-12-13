// ==============================================================================
// Golden-response tests
// ==============================================================================
//
// Record the server's answers to every request over a fixture tree, one JSON
// document per fixture, and compare their hashes with the checked-in manifest
// `tests/golden/<suite>.hashes`. Any behaviour change fails the test.
//
// The full responses are written to `$CARGO_TARGET_TMPDIR/golden/<suite>/`
// (or `$GOLDEN_OUT`) on every run. See what changed against a revision with
// `dev golden-diff [rev]`, then accept it with:
//   UPDATE_GOLDEN=1 cargo nextest run -p tix-lsp -E 'test(golden)'
//
// Per file: pulled diagnostics, document symbols, semantic tokens, inlay hints
// and code actions over the whole file, document links, folding ranges and
// formatting. At (deterministically sampled) identifier positions: hover,
// definition, type definition, references, highlights, prepare rename,
// rename, signature help, completion and selection range.
//
// Responses are normalized so they don't depend on the checkout location or
// on server-side ordering that carries no meaning (see `normalize`).

mod common;

use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{json, Value};

use common::{ClientDiagnostics, LspTestHarness};

/// Set to rewrite the manifest instead of comparing against it.
const UPDATE_ENV: &str = "UPDATE_GOLDEN";

/// Overrides where the full responses are written.
const OUT_ENV: &str = "GOLDEN_OUT";

const MANIFEST_EXT: &str = "hashes";

/// Stands in for the fixture root in recorded paths and URIs.
const ROOT_PLACEHOLDER: &str = "$ROOT";

const NEW_NAME: &str = "renamed_x";

const NIX_KEYWORDS: &[&str] = &[
    "let", "in", "if", "then", "else", "with", "inherit", "rec", "assert", "or",
];

struct Suite {
    /// Manifest and output name.
    name: &'static str,
    root: PathBuf,
    /// Fixtures, relative to `root`.
    files: Vec<String>,
    /// Identifier positions probed per file, at most.
    max_positions: usize,
}

// ==============================================================================
// Tests
// ==============================================================================

/// Fixtures larger than this are left out to keep the run short.
const FIXTURE_MAX_BYTES: u64 = 8 * 1024;

#[tokio::test]
async fn golden_fixtures() {
    let root = repo_root().join("test");
    let files = nix_files(&root, FIXTURE_MAX_BYTES, Depth::Recursive);

    run(Suite {
        name: "fixtures",
        root,
        files,
        max_positions: 120,
    })
    .await;
}

#[tokio::test]
#[ignore = "needs nix and the pinned nixpkgs"]
async fn golden_nixpkgs_lib() {
    let nixpkgs = nixpkgs_src().expect("nix eval .#nixpkgs-src failed");
    let root = nixpkgs.join("lib");
    let files = nix_files(&root, u64::MAX, Depth::TopLevel);

    run(Suite {
        name: "nixpkgs-lib",
        root,
        files,
        max_positions: 40,
    })
    .await;
}

// ==============================================================================
// Driver
// ==============================================================================

async fn run(suite: Suite) {
    assert!(!suite.files.is_empty(), "no fixtures in {}", suite.name);

    let recorded = record(&suite).await;
    let out_dir = output_dir(suite.name);
    write_outputs(&out_dir, &recorded);

    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/golden")
        .join(suite.name)
        .with_extension(MANIFEST_EXT);
    let actual: BTreeMap<String, String> = recorded
        .iter()
        .map(|(name, text)| (name.clone(), format!("{:016x}", fnv1a(text))))
        .collect();

    if std::env::var_os(UPDATE_ENV).is_some() {
        std::fs::create_dir_all(manifest.parent().unwrap()).unwrap();
        std::fs::write(&manifest, render_manifest(&actual)).unwrap();
        return;
    }

    compare(&manifest, &actual, &out_dir);
}

/// Rendered golden per fixture.
async fn record(suite: &Suite) -> BTreeMap<String, String> {
    let mut h =
        LspTestHarness::with_root_diagnostics(suite.root.clone(), ClientDiagnostics::Pull).await;
    let root = h.workspace.root_dir();

    // Everything is open before the first query, so answers don't depend on
    // what was open when.
    for file in &suite.files {
        h.open(file).await;
    }

    let mut out = BTreeMap::new();
    for file in &suite.files {
        let mut value = record_file(&mut h, file, suite.max_positions).await;
        normalize_paths(&mut value, &root);
        let value = compact(value);

        let mut rendered = String::new();
        render(&value, 0, &mut rendered);
        rendered.push('\n');
        out.insert(format!("{file}.json"), rendered);
    }

    h.shutdown().await;
    out
}

async fn record_file(h: &mut LspTestHarness, file: &str, max_positions: usize) -> Value {
    let text = h.workspace.read_file(file);
    let td = json!({ "textDocument": h.position(file, 0, 0)["textDocument"].clone() });
    let whole = json!({
        "start": { "line": 0, "character": 0 },
        "end": { "line": text.lines().count() + 1, "character": 0 },
    });

    let diags = call(h, "textDocument/diagnostic", td.clone()).await;
    let items = diags.get("items").cloned().unwrap_or(diags);

    let mut rec = serde_json::Map::new();
    rec.insert("diagnostics".into(), sorted(items.clone()));

    let file_requests = [
        ("documentSymbol", td.clone()),
        ("semanticTokens/full", td.clone()),
        ("inlayHint", with(&td, "range", whole.clone())),
        ("documentLink", td.clone()),
        ("foldingRange", td.clone()),
        (
            "formatting",
            with(
                &td,
                "options",
                json!({ "tabSize": 2, "insertSpaces": true }),
            ),
        ),
        (
            "codeAction",
            with(
                &with(&td, "range", whole),
                "context",
                json!({ "diagnostics": items }),
            ),
        ),
    ];
    for (method, params) in file_requests {
        let result = call(h, &format!("textDocument/{method}"), params).await;
        rec.insert(method.into(), normalize(method, result));
    }

    let mut positions = Vec::new();
    // Completion list -> position it was first recorded at.
    let mut seen_completions: HashMap<Value, String> = HashMap::new();
    for (line, col, token) in sample(identifiers(&text), max_positions) {
        let at = h.position(file, line, col);
        let mut entry = serde_json::Map::new();
        let at_label = format!("{line}:{col} {token}");
        entry.insert("at".into(), at_label.clone().into());

        let position_requests = [
            ("hover", at.clone()),
            ("definition", at.clone()),
            ("typeDefinition", at.clone()),
            (
                "references",
                with(&at, "context", json!({ "includeDeclaration": true })),
            ),
            ("documentHighlight", at.clone()),
            ("prepareRename", at.clone()),
            ("rename", with(&at, "newName", NEW_NAME.into())),
            ("signatureHelp", at.clone()),
            ("completion", at.clone()),
            (
                "selectionRange",
                with(&td, "positions", json!([at["position"].clone()])),
            ),
        ];
        for (method, params) in position_requests {
            let result = call(h, &format!("textDocument/{method}"), params).await;
            if is_empty(&result) {
                continue;
            }
            let mut result = normalize(method, result);
            // Completion lists mostly repeat; record each once per file.
            if method == "completion" {
                let first = seen_completions
                    .entry(result.clone())
                    .or_insert(at_label.clone());
                if *first != at_label {
                    result = format!("<same as {first}>").into();
                }
            }
            entry.insert(method.into(), result);
        }
        positions.push(Value::Object(entry));
    }
    rec.insert("positions".into(), positions.into());

    Value::Object(rec)
}

/// The result, or `{"error": message}`.
async fn call(h: &mut LspTestHarness, method: &str, params: Value) -> Value {
    match h.request(method, params).await {
        Ok(result) => result,
        Err(message) => json!({ "error": message }),
    }
}

fn with(base: &Value, key: &str, value: Value) -> Value {
    let mut out = base.clone();
    out[key] = value;
    out
}

// ==============================================================================
// Goldens
// ==============================================================================

/// Where the full responses go: `$GOLDEN_OUT`, else under the target dir.
fn output_dir(suite: &str) -> PathBuf {
    let base = std::env::var_os(OUT_ENV)
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_TARGET_TMPDIR")).join("golden"));
    base.join(suite)
}

fn write_outputs(dir: &Path, recorded: &BTreeMap<String, String>) {
    // Start over so outputs of removed fixtures go away.
    let _ = std::fs::remove_dir_all(dir);

    for (name, text) in recorded {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

/// `<hash>  <fixture>` lines, sorted by fixture.
fn render_manifest(hashes: &BTreeMap<String, String>) -> String {
    hashes
        .iter()
        .map(|(name, hash)| format!("{hash}  {name}\n"))
        .collect()
}

fn parse_manifest(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter_map(|line| line.split_once("  "))
        .map(|(hash, name)| (name.to_string(), hash.to_string()))
        .collect()
}

fn compare(manifest: &Path, actual: &BTreeMap<String, String>, out_dir: &Path) {
    let text = std::fs::read_to_string(manifest).unwrap_or_default();
    let expected = parse_manifest(&text);

    let mut failures = Vec::new();
    for (name, hash) in actual {
        match expected.get(name) {
            Some(h) if h == hash => {}
            Some(_) => failures.push(format!("changed: {name}")),
            None => failures.push(format!("new: {name}")),
        }
    }
    for name in expected.keys().filter(|n| !actual.contains_key(*n)) {
        failures.push(format!("removed: {name}"));
    }

    assert!(
        failures.is_empty(),
        "responses differ from {}:\n{}\n\nFull responses: {}\nSee what changed: dev golden-diff [rev]\nAccept: {UPDATE_ENV}=1 cargo nextest run -p tix-lsp -E 'test(golden)'",
        manifest.display(),
        failures.join("\n"),
        out_dir.display(),
    );
}

/// FNV-1a: stable across Rust versions, unlike `DefaultHasher`.
fn fnv1a(s: &str) -> u64 {
    s.bytes().fold(0xcbf29ce484222325_u64, |h, b| {
        (h ^ u64::from(b)).wrapping_mul(0x100000001b3)
    })
}

// ==============================================================================
// Normalization
// ==============================================================================

/// Per-method cleanup of a result.
fn normalize(method: &str, result: Value) -> Value {
    match method {
        "completion" => completion_labels(result),
        "semanticTokens/full" => decode_tokens(result),
        "selectionRange" => selection_chains(result),
        "references" | "documentHighlight" | "codeAction" => sorted(result),
        _ => result,
    }
}

/// Labels without detail (mostly global builtins) joined on one line, then
/// `label: detail` per remaining item, sorted: the item list is what matters,
/// the rest (sort text, edits) is noise in a golden.
fn completion_labels(result: Value) -> Value {
    let items = match result {
        Value::Object(mut list) => list.remove("items").unwrap_or_default(),
        other => other,
    };
    let Value::Array(items) = items else {
        return items;
    };

    let mut bare = Vec::new();
    let mut detailed = Vec::new();
    for item in &items {
        let label = item["label"].as_str().unwrap_or_default();
        match item["detail"].as_str() {
            Some(detail) => detailed.push(format!("{label}: {detail}")),
            None => bare.push(label),
        }
    }
    bare.sort();
    detailed.sort();

    let bare = (!bare.is_empty()).then(|| bare.join(" "));
    bare.into_iter().chain(detailed).collect()
}

/// One `line:col len type modifiers` string per token, absolute positions.
fn decode_tokens(result: Value) -> Value {
    let Some(data) = result["data"].as_array() else {
        return result;
    };

    let nums: Vec<u64> = data.iter().filter_map(Value::as_u64).collect();
    let (mut line, mut col) = (0, 0);
    let mut out = Vec::new();
    for t in nums.chunks(5) {
        let [delta_line, delta_col, len, ty, mods] = t else {
            break;
        };
        if *delta_line > 0 {
            col = 0;
        }
        line += delta_line;
        col += delta_col;
        out.push(format!("{line}:{col} {len} {ty} {mods}"));
    }
    out.into()
}

/// Each selection range as its chain of ranges, innermost first.
fn selection_chains(result: Value) -> Value {
    let Value::Array(ranges) = result else {
        return result;
    };

    let chains = ranges.into_iter().map(|mut next| {
        let mut chain = Vec::new();
        while let Value::Object(mut node) = next {
            chain.extend(node.remove("range"));
            next = node.remove("parent").unwrap_or_default();
        }
        Value::Array(chain)
    });
    chains.collect()
}

fn sorted(value: Value) -> Value {
    let Value::Array(mut items) = value else {
        return value;
    };
    items.sort_by_cached_key(|item| item.to_string());
    Value::Array(items)
}

fn is_empty(value: &Value) -> bool {
    match value {
        Value::Null => true,
        Value::Array(items) => items.is_empty(),
        _ => false,
    }
}

/// Replace the fixture root in every string with [`ROOT_PLACEHOLDER`].
fn normalize_paths(value: &mut Value, root: &Path) {
    let root = root.to_string_lossy();
    let root_uri = format!("file://{root}");
    let mut stack = vec![value];

    while let Some(next) = stack.pop() {
        match next {
            Value::String(s) if s.contains(root.as_ref()) => {
                *s = s
                    .replace(&root_uri, ROOT_PLACEHOLDER)
                    .replace(root.as_ref(), ROOT_PLACEHOLDER);
            }
            Value::Array(items) => stack.extend(items.iter_mut()),
            Value::Object(map) => {
                // Keys too: `WorkspaceEdit.changes` is keyed by URI.
                let entries = std::mem::take(map);
                for (key, value) in entries {
                    let key = key
                        .replace(&root_uri, ROOT_PLACEHOLDER)
                        .replace(root.as_ref(), ROOT_PLACEHOLDER);
                    map.insert(key, value);
                }
                stack.extend(map.values_mut());
            }
            _ => {}
        }
    }
}

/// Positions as `line:col`, ranges as `line:col-line:col`, locations as
/// `uri range`, text edits as `range "new text"` and highlights as
/// `range kind k`: the goldens stay small and diffs stay on one line.
fn compact(value: Value) -> Value {
    let map = match value {
        Value::Array(items) => return items.into_iter().map(compact).collect(),
        Value::Object(map) => map,
        Value::String(s) => return abbreviate(s).into(),
        other => return other,
    };
    let map: serde_json::Map<String, Value> =
        map.into_iter().map(|(k, v)| (k, compact(v))).collect();

    let field = |key: &str| map.get(key).and_then(Value::as_str);
    let is_exactly =
        |keys: &[&str]| map.len() == keys.len() && keys.iter().all(|k| map.contains_key(*k));

    if is_exactly(&["line", "character"]) {
        return format!("{}:{}", map["line"], map["character"]).into();
    }
    if let (true, Some(start), Some(end)) =
        (is_exactly(&["start", "end"]), field("start"), field("end"))
    {
        return format!("{start}-{end}").into();
    }
    if let (true, Some(uri), Some(range)) =
        (is_exactly(&["uri", "range"]), field("uri"), field("range"))
    {
        return format!("{uri} {range}").into();
    }
    if let (true, Some(range)) = (is_exactly(&["range", "newText"]), field("range")) {
        return format!("{range} {}", map["newText"]).into();
    }
    if let (true, Some(range)) = (is_exactly(&["range", "kind"]), field("range")) {
        return format!("{range} kind {}", map["kind"]).into();
    }
    Value::Object(map)
}

/// Strings longer than this (huge inferred types) are abbreviated.
const MAX_STRING_CHARS: usize = 400;

/// Prefix of a string past [`MAX_STRING_CHARS`], with its length and hash so
/// any change still shows.
fn abbreviate(s: String) -> String {
    let len = s.chars().count();
    if len <= MAX_STRING_CHARS {
        return s;
    }

    let hash = fnv1a(&s);
    let prefix: String = s.chars().take(MAX_STRING_CHARS / 2).collect();
    format!("{prefix}… [{len} chars, fnv {hash:016x}]")
}

/// Line width up to which a list of scalars is rendered on one line.
const INLINE_WIDTH: usize = 100;

/// Pretty JSON, with short scalar lists on one line.
fn render(value: &Value, depth: usize, out: &mut String) {
    let indent = "  ".repeat(depth + 1);
    let close = "  ".repeat(depth);

    match value {
        Value::Array(items) if items.is_empty() => out.push_str("[]"),
        Value::Object(map) if map.is_empty() => out.push_str("{}"),

        Value::Array(items) => {
            let scalars = items.iter().all(|v| !v.is_array() && !v.is_object());
            let inline: Vec<String> = items.iter().map(Value::to_string).collect();
            let inline = format!("[{}]", inline.join(", "));
            if scalars && depth * 2 + inline.len() <= INLINE_WIDTH {
                out.push_str(&inline);
                return;
            }

            out.push_str("[\n");
            for (i, item) in items.iter().enumerate() {
                out.push_str(&indent);
                render(item, depth + 1, out);
                out.push_str(if i + 1 < items.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push(']');
        }

        Value::Object(map) => {
            out.push_str("{\n");
            for (i, (key, item)) in map.iter().enumerate() {
                out.push_str(&indent);
                out.push_str(&Value::from(key.as_str()).to_string());
                out.push_str(": ");
                render(item, depth + 1, out);
                out.push_str(if i + 1 < map.len() { ",\n" } else { "\n" });
            }
            out.push_str(&close);
            out.push('}');
        }

        scalar => out.push_str(&scalar.to_string()),
    }
}

// ==============================================================================
// Positions
// ==============================================================================

/// `(line, col, token)` of every identifier, at its middle character,
/// skipping keywords and comments.
fn identifiers(text: &str) -> Vec<(u32, u32, String)> {
    let mut out = Vec::new();
    let mut in_block_comment = false;

    for (line_idx, line) in text.lines().enumerate() {
        let chars: Vec<char> = line.chars().collect();
        let at = |i: usize, s: &str| {
            s.chars()
                .enumerate()
                .all(|(k, c)| chars.get(i + k) == Some(&c))
        };

        let mut i = 0;
        while i < chars.len() {
            if in_block_comment {
                in_block_comment = !at(i, "*/");
                i += if in_block_comment { 1 } else { 2 };
                continue;
            }
            if at(i, "/*") {
                in_block_comment = true;
                i += 2;
                continue;
            }
            if chars[i] == '#' {
                break;
            }
            if !(chars[i].is_ascii_alphabetic() || chars[i] == '_') {
                i += 1;
                continue;
            }

            let start = i;
            while i < chars.len() && is_ident_char(chars[i]) {
                i += 1;
            }
            let token: String = chars[start..i].iter().collect();
            if NIX_KEYWORDS.contains(&token.as_str()) {
                continue;
            }
            // Columns are UTF-16; fixtures are ASCII where it matters.
            let middle = start + (i - start) / 2;
            out.push((line_idx as u32, middle as u32, token));
        }
    }
    out
}

fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '-')
}

/// At most `max` items, evenly spread.
fn sample<T: Clone>(items: Vec<T>, max: usize) -> Vec<T> {
    if items.len() <= max {
        return items;
    }
    (0..max)
        .map(|i| items[i * items.len() / max].clone())
        .collect()
}

// ==============================================================================
// Fixtures
// ==============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum Depth {
    TopLevel,
    Recursive,
}

/// `.nix` files under `root` up to `max_bytes`, relative and sorted.
fn nix_files(root: &Path, max_bytes: u64, depth: Depth) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];

    while let Some(dir) = stack.pop() {
        for path in std::fs::read_dir(&dir).unwrap().flatten().map(|e| e.path()) {
            if path.is_dir() {
                if depth == Depth::Recursive {
                    stack.push(path);
                }
                continue;
            }
            if path.extension().is_none_or(|ext| ext != "nix") {
                continue;
            }
            if path.metadata().unwrap().len() > max_bytes {
                continue;
            }
            let rel = path.strip_prefix(root).unwrap();
            out.push(rel.to_string_lossy().into_owned());
        }
    }

    out.sort();
    out
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(2)
        .unwrap()
        .to_path_buf()
}

/// Pinned nixpkgs, via `nix eval --raw .#nixpkgs-src`.
fn nixpkgs_src() -> Option<PathBuf> {
    let output = Command::new("nix")
        .args(["eval", "--raw", ".#nixpkgs-src"])
        .current_dir(repo_root())
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    Some(PathBuf::from(String::from_utf8(output.stdout).ok()?.trim()))
}
