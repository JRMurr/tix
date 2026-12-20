use std::panic::AssertUnwindSafe;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

use lang_check::aliases::TypeAliasRegistry;
use lang_check::diagnostic::TixDiagnosticKind;
use salsa::plumbing::AsId;
use salsa::{Database, DatabaseKeyIndex};

use super::*;
use crate::test_util::TempProject;
use tix_project::config::StubGeneration;

// =============================================================================
// Helpers
// =============================================================================

const CHECK_FILE: &str = "check_file";
const FILE_SIGNATURE: &str = "file_signature";
const IMPORTS: &str = "imports";
const PARSE: &str = "parse";
const SYNTAX: &str = "syntax";
const DIAGNOSTICS: &str = "diagnostics";

struct Fixture {
    project: TempProject,
    db: TixDatabase,
    log: EventLog,
}

impl Fixture {
    fn new(files: &[(&str, &str)]) -> Self {
        let project = TempProject::new(files);
        let (db, log) = TixDatabase::with_event_log(TypeAliasRegistry::default());
        Self { project, db, log }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.project.root_dir().join(name)
    }

    fn open(&mut self, name: &str) -> PathBuf {
        let path = self.path(name);
        let text = std::fs::read_to_string(&path).expect("fixture file exists");
        self.db.open(&path, text.into());
        path
    }

    /// Rewrite a closed file on disk and notify the database.
    fn write_disk(&mut self, name: &str, text: &str) {
        self.project.write_file(name, text);
        self.db.file_changed_on_disk(&self.path(name));
    }

    fn file(&self, name: &str) -> SourceFile {
        self.db.vfs.get(&self.path(name)).expect("file is known")
    }

    /// Whether `query` executed for `name` since the log was last cleared.
    fn ran(&self, events: &[DatabaseKeyIndex], query: &str, name: &str) -> bool {
        let id = self.file(name).as_id();
        events.iter().any(|key| {
            key.key_index() == id && self.db.ingredient_debug_name(key.ingredient_index()) == query
        })
    }

    /// Names of queries executed, for failure messages.
    fn describe(&self, events: &[DatabaseKeyIndex]) -> Vec<String> {
        events
            .iter()
            .map(|k| {
                format!(
                    "{}({:?})",
                    self.db.ingredient_debug_name(k.ingredient_index()),
                    k.key_index()
                )
            })
            .collect()
    }

    fn diag_codes(&self, name: &str) -> Vec<String> {
        self.db
            .file_diagnostics(&self.path(name))
            .iter()
            .filter_map(|d| match &d.code {
                Some(lsp_types::NumberOrString::String(code)) => Some(code.clone()),
                _ => None,
            })
            .collect()
    }
}

fn has_kind(result: &CheckResult, pred: impl Fn(&TixDiagnosticKind) -> bool) -> bool {
    result.diagnostics.iter().any(|d| pred(&d.kind))
}

const LEAF_A: &str = "{ a = 1; }";
const MID: &str = "import ./leaf.nix";
const MAIN_USES_A: &str = "let m = import ./mid.nix; in m.a + 1";

fn chain() -> Fixture {
    Fixture::new(&[
        ("main.nix", MAIN_USES_A),
        ("mid.nix", MID),
        ("leaf.nix", LEAF_A),
    ])
}

fn is_missing_field(kind: &TixDiagnosticKind) -> bool {
    matches!(kind, TixDiagnosticKind::MissingField { .. })
}

// =============================================================================
// Invalidation through closed intermediate imports
// =============================================================================

#[test]
fn leaf_export_change_rechecks_main() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    let before = fx.db.check(&main).expect("main is open");
    assert!(
        !has_kind(&before, is_missing_field),
        "{:?}",
        before.diagnostics
    );
    fx.log.take();

    fx.write_disk("leaf.nix", "{ b = 1; }");
    let after = fx.db.check(&main).expect("main is open");

    let events = fx.log.take();
    assert!(
        fx.ran(&events, CHECK_FILE, "main.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert!(
        has_kind(&after, is_missing_field),
        "{:?}",
        after.diagnostics
    );
    assert!(fx.diag_codes("main.nix").contains(&"E002".to_string()));
}

#[test]
fn leaf_body_change_keeps_main_check() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.log.take();

    // Same exported type: `{ a: int }`.
    fx.write_disk("leaf.nix", "{ a = 2; }");
    fx.db.check(&main);

    let events = fx.log.take();
    assert!(
        fx.ran(&events, FILE_SIGNATURE, "leaf.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert!(
        !fx.ran(&events, FILE_SIGNATURE, "mid.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert!(
        !fx.ran(&events, CHECK_FILE, "main.nix"),
        "{:?}",
        fx.describe(&events)
    );
}

#[test]
fn whitespace_edit_stops_at_parse() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.db.file_diagnostics(&main);
    fx.log.take();

    fx.db.change(&main, format!("  {MAIN_USES_A}\n\n").into());
    fx.write_disk("leaf.nix", &format!("\n{LEAF_A}  "));
    fx.db.check(&main);
    fx.db.file_diagnostics(&main);

    let events = fx.log.take();
    let describe = fx.describe(&events);
    assert!(fx.ran(&events, PARSE, "main.nix"), "{describe:?}");
    // Closed files have no memoized syntax, so the signature itself re-runs;
    // it compares equal, so importers stop there.
    assert!(fx.ran(&events, FILE_SIGNATURE, "leaf.nix"), "{describe:?}");
    // Byte offsets moved, so diagnostics are rebuilt.
    assert!(fx.ran(&events, DIAGNOSTICS, "main.nix"), "{describe:?}");
    for (query, file) in [
        (IMPORTS, "main.nix"),
        (FILE_SIGNATURE, "mid.nix"),
        (CHECK_FILE, "main.nix"),
    ] {
        assert!(
            !fx.ran(&events, query, file),
            "{query}({file}): {describe:?}"
        );
    }
}

#[test]
fn whitespace_edit_with_lint_stops_at_parse() {
    const SRC: &str = "let unused = 1; in 2";
    let mut fx = Fixture::new(&[("main.nix", SRC)]);
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.db.file_diagnostics(&main);
    fx.log.take();

    fx.db.change(&main, format!("\n{SRC}").into());
    fx.db.check(&main);
    let diags = fx.db.file_diagnostics(&main);

    let events = fx.log.take();
    let describe = fx.describe(&events);
    assert!(!fx.ran(&events, CHECK_FILE, "main.nix"), "{describe:?}");

    // The lint moved with the text.
    let lint = diags
        .iter()
        .find(|d| d.message.contains("unused binding"))
        .expect("unused-binding lint");
    assert_eq!(lint.range.start.line, 1);
}

// =============================================================================
// Open/close lifecycle
// =============================================================================

#[test]
fn imports_never_get_full_check() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.db.file_diagnostics(&main);

    let events = fx.log.take();
    assert!(fx.ran(&events, CHECK_FILE, "main.nix"));
    assert!(fx.ran(&events, FILE_SIGNATURE, "leaf.nix"));
    assert!(
        !fx.ran(&events, CHECK_FILE, "mid.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert!(
        !fx.ran(&events, CHECK_FILE, "leaf.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert_eq!(fx.db.live_check_files(), vec![main]);
}

/// Opening a file that imports nixpkgs reaches ~16k files. Their syntax is
/// only needed to compute their signatures, so it must not stay memoized:
/// salsa's LRU only evicts at the next revision, too late for the peak.
#[test]
fn import_signatures_memoize_no_syntax() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.db.file_diagnostics(&main);

    let events = fx.log.take();
    let describe = fx.describe(&events);
    assert!(fx.ran(&events, FILE_SIGNATURE, "leaf.nix"), "{describe:?}");
    for query in [PARSE, SYNTAX] {
        for file in ["mid.nix", "leaf.nix"] {
            assert!(
                !fx.ran(&events, query, file),
                "{query}({file}): {describe:?}"
            );
        }
    }
}

/// Like `import_signatures_memoize_no_syntax`, for doc-comment type imports.
#[test]
fn type_exports_memoize_no_syntax() {
    let mut fx = Fixture::new(&[
        (
            "main.nix",
            "let /** type: v :: import(\"./types.nix\").Point */ v = { x = 1; }; in v",
        ),
        ("types.nix", "/** type Point = { x: int }; */\n{ }"),
    ]);
    let main = fx.open("main.nix");
    let result = fx.db.check(&main).expect("main is open");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    let events = fx.log.take();
    let describe = fx.describe(&events);
    assert!(fx.ran(&events, "type_exports", "types.nix"), "{describe:?}");
    for query in [PARSE, SYNTAX] {
        assert!(
            !fx.ran(&events, query, "types.nix"),
            "{query}: {describe:?}"
        );
    }
}

/// Fields of a.nix in `reexport_shares_import_signature`.
const IMPORTED_FIELDS: usize = 200;

/// Re-exporting an import stores a reference to its signature, not a copy.
#[test]
fn reexport_shares_import_signature() {
    let fields: String = (0..IMPORTED_FIELDS)
        .map(|i| format!("f{i} = x: [x]; "))
        .collect();
    let imported = format!("{{ {fields}}}");
    let mut fx = Fixture::new(&[("a.nix", &imported), ("b.nix", "{ a = import ./a.nix; }")]);
    fx.open("b.nix");

    let FileSig::Typed(sig) = file_signature(&fx.db, fx.file("b.nix")) else {
        panic!("b has no signature");
    };
    let nodes = sig.ty().arena.len();
    assert!(nodes < IMPORTED_FIELDS, "copied: {nodes} nodes");
    assert!(sig.to_string().contains("f199"), "{sig}");
}

#[test]
fn close_frees_check_result() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    let result = Arc::downgrade(&fx.db.check(&main).expect("main is open"));
    assert!(result.upgrade().is_some());

    fx.db.close(&main);

    assert!(result.upgrade().is_none(), "check result outlived close");
    assert!(fx.db.live_check_files().is_empty());
    assert!(fx.db.check(&main).is_none());
    assert!(fx.db.file_diagnostics(&main).is_empty());
}

#[test]
fn reopen_rechecks() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);
    fx.db.close(&main);
    fx.open("main.nix");

    assert!(fx.db.check(&main).is_some());
}

#[test]
fn buffer_wins_over_disk_while_open() {
    let mut fx = chain();
    let leaf = fx.open("leaf.nix");
    fx.db.change(&leaf, "{ a = 1; b = 2; }".into());
    fx.write_disk("leaf.nix", "{ }");

    let main = fx.open("main.nix");
    let result = fx.db.check(&main).expect("main is open");
    assert!(
        !has_kind(&result, is_missing_field),
        "{:?}",
        result.diagnostics
    );

    // Closing the leaf falls back to the disk text, which lacks `a`.
    fx.db.close(&leaf);
    let result = fx.db.check(&main).expect("main is open");
    assert!(
        has_kind(&result, is_missing_field),
        "{:?}",
        result.diagnostics
    );
}

// =============================================================================
// Missing files, cycles, deep chains
// =============================================================================

#[test]
fn missing_import_resolves_once_created() {
    let mut fx = Fixture::new(&[("main.nix", "(import ./leaf.nix).a + 1")]);
    let main = fx.open("main.nix");

    let result = fx.db.check(&main).expect("main is open");
    assert!(
        has_kind(&result, |k| matches!(
            k,
            TixDiagnosticKind::ImportNotFound { .. }
        )),
        "{:?}",
        result.diagnostics
    );

    fx.write_disk("leaf.nix", "{ b = 1; }");
    let result = fx.db.check(&main).expect("main is open");
    assert!(
        !has_kind(&result, |k| matches!(
            k,
            TixDiagnosticKind::ImportNotFound { .. }
        )),
        "{:?}",
        result.diagnostics
    );
    assert!(
        has_kind(&result, is_missing_field),
        "{:?}",
        result.diagnostics
    );
}

/// Regression: a bailed-out signature stayed memoized, so the file showed ⊤
/// after memory was freed until it was edited.
#[test]
fn bailed_signature_reruns() {
    const BELOW_ANY_RSS_MB: f64 = 1.0;

    let mut fx = Fixture::new(&[("lib.nix", "{ a = 1; }"), ("other.nix", "1")]);
    fx.db.rss_limit_mb = Some(BELOW_ANY_RSS_MB);
    let lib = fx.db.file(&fx.path("lib.nix"));
    fx.db.file(&fx.path("other.nix"));
    assert_eq!(file_signature(&fx.db, lib), &FileSig::Untyped);

    // Memory freed; an unrelated edit starts a new revision.
    fx.db.rss_limit_mb = None;
    fx.write_disk("other.nix", "2");
    assert!(
        matches!(file_signature(&fx.db, lib), FileSig::Typed(_)),
        "{:?}",
        file_signature(&fx.db, lib)
    );
}

/// Like `bailed_signature_reruns`, for the partial inference behind
/// `typeof` exports.
#[test]
fn bailed_type_exports_rerun() {
    const BELOW_ANY_RSS_MB: f64 = 1.0;
    const SCOPE: &str = "/** type S = typeof scope; */\nlet scope = { f = 1; }; in scope";

    let mut fx = Fixture::new(&[("lib.nix", SCOPE), ("other.nix", "1")]);
    fx.db.rss_limit_mb = Some(BELOW_ANY_RSS_MB);
    let lib = fx.db.file(&fx.path("lib.nix"));
    fx.db.file(&fx.path("other.nix"));
    let bailed = type_exports(&fx.db, lib).clone();

    fx.db.rss_limit_mb = None;
    fx.write_disk("other.nix", "2");
    assert_ne!(type_exports(&fx.db, lib), &bailed);
}

/// Regression: a deleted file reached through a symlinked directory (macOS
/// `/var` → `/private/var`) kept its old text: the watcher's path no longer
/// canonicalized to the input's key.
#[test]
fn deletion_through_symlink_is_seen() {
    let mut fx = Fixture::new(&[
        ("real/lib.nix", "{ a = 1; }"),
        ("main.nix", "(import ./link/lib.nix).a + 1"),
    ]);
    std::os::unix::fs::symlink(fx.path("real"), fx.path("link")).unwrap();
    let main = fx.open("main.nix");
    fx.db.check(&main).expect("main is open");

    std::fs::remove_file(fx.path("real/lib.nix")).unwrap();
    fx.db.file_changed_on_disk(&fx.path("link/lib.nix"));

    let result = fx.db.check(&main).expect("main is open");
    assert!(
        has_kind(&result, |k| matches!(
            k,
            TixDiagnosticKind::ImportNotFound { .. }
        )),
        "{:?}",
        result.diagnostics
    );
}

const CYCLE_A: &str = "{ x = 1; y = (import ./b.nix).z; }";
const CYCLE_B: &str = "{ z = \"s\"; w = (import ./a.nix).x; }";

/// Signatures of a.nix and b.nix after checking `first`.
fn cycle_signatures(first: &str) -> (FileSig, FileSig) {
    let mut fx = Fixture::new(&[("a.nix", CYCLE_A), ("b.nix", CYCLE_B)]);
    let opened = fx.open(first);

    // Value-import cycles are not reported (as in the coordinator).
    let result = fx.db.check(&opened).expect("opened");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    let a = file_signature(&fx.db, fx.file("a.nix")).clone();
    let b = file_signature(&fx.db, fx.file("b.nix")).clone();
    (a, b)
}

/// Each file in a cycle sees the others' real types, whichever is checked
/// first.
#[test]
fn import_cycle_sees_real_types() {
    let (a, b) = cycle_signatures("a.nix");
    let FileSig::Typed(a_sig) = &a else {
        panic!("a: {a:?}");
    };
    let FileSig::Typed(b_sig) = &b else {
        panic!("b: {b:?}");
    };
    assert_eq!(a_sig.to_string(), "{ x: int, y: string }");
    assert_eq!(b_sig.to_string(), "{ w: int, z: string }");

    assert_eq!(cycle_signatures("b.nix"), (a, b));
}

/// A cycle whose types grow every round (`a.b.a.b...`) stops at ⊤.
#[test]
fn divergent_import_cycle_terminates() {
    let mut fx = Fixture::new(&[
        ("a.nix", "{ b = import ./b.nix; }"),
        ("b.nix", "{ a = import ./a.nix; }"),
    ]);
    let a = fx.open("a.nix");

    let result = fx.db.check(&a).expect("a is open");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
}

const TYPEOF_A: &str = "let /** type: y :: typeof import(\"./a.nix\") */ y = 1; in y";
const TYPEOF_B: &str = "let /** type: x :: typeof import(\"./b.nix\") */ x = 1; in x";

/// A type-import cycle that doesn't lead back to the checked file is not
/// reported there; its target is just ⊤.
#[test]
fn foreign_type_import_cycle_is_silent() {
    let mut fx = Fixture::new(&[
        ("main.nix", TYPEOF_A),
        ("a.nix", TYPEOF_B),
        ("b.nix", TYPEOF_A),
    ]);
    let main = fx.open("main.nix");

    let result = fx.db.check(&main).expect("main is open");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
}

#[test]
fn type_import_cycle_reports_e016() {
    let mut fx = Fixture::new(&[
        (
            "a.nix",
            "let /** type: x :: typeof import(\"./b.nix\") */ x = 1; in x",
        ),
        (
            "b.nix",
            "let /** type: y :: typeof import(\"./a.nix\") */ y = 1; in y",
        ),
    ]);
    let a = fx.open("a.nix");

    let result = fx.db.check(&a).expect("a is open");
    assert!(
        has_kind(&result, |k| matches!(
            k,
            TixDiagnosticKind::CyclicTypeImport { .. }
        )),
        "{:?}",
        result.diagnostics
    );
}

/// Files in the deep-chain test.
const CHAIN_LEN: usize = 200;

/// Far below `WORKER_STACK_SIZE`: the signature recursion must grow the
/// stack itself (it overflows here without `with_stack`).
const SMALL_STACK: usize = 256 * 1024;

#[test]
fn deep_import_chain_grows_stack() {
    let mut files: Vec<(String, String)> = (0..CHAIN_LEN - 1)
        .map(|i| {
            let next = i + 1;
            let text = format!("(import ./f{next}.nix) // {{ f{i} = {i}; }}");
            (format!("f{i}.nix"), text)
        })
        .collect();
    files.push((format!("f{}.nix", CHAIN_LEN - 1), "{ last = true; }".into()));
    let borrowed: Vec<(&str, &str)> = files
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();
    let mut fx = Fixture::new(&borrowed);
    let root = fx.open("f0.nix");

    let db = fx.db.clone();
    let result = std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(move || db.check(&root))
        .expect("spawn")
        .join()
        .expect("deep chain overflowed or panicked")
        .expect("root is open");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    let FileSig::Typed(sig) = file_signature(&fx.db, fx.file("f0.nix")) else {
        panic!("f0 has no signature");
    };
    assert!(sig.to_string().contains("last"), "{sig}");
}

// =============================================================================
// Cancellation
// =============================================================================

/// Bindings in `slow_fixture`; inference time is linear in it.
const SLOW_BINDINGS: usize = 8;

/// Fields of each binding's local polymorphic helper.
const HELPER_FIELDS: usize = 60;

/// Instantiations of each helper.
const HELPER_CALLS: usize = 40;

/// Fraction of the full check to wait before writing, so parsing is done.
const INFERENCE_START_DIVISOR: u32 = 4;

/// Heavy inference per line, linear in `bindings`.
fn slow_fixture(bindings: usize) -> String {
    let fields: String = (0..HELPER_FIELDS)
        .map(|j| format!(" v{j} = [ y ]; w{j} = z: z y;"))
        .collect();
    let calls = " (g x).a".repeat(HELPER_CALLS);

    let mut src = String::from("let\n");
    for i in 0..bindings {
        src.push_str(&format!(
            "  f{i} = x: let g = y: {{ a = y;{fields} }}; in [{calls} ];\n"
        ));
    }
    let last = bindings - 1;
    src.push_str(&format!("in f{last} 1\n"));
    src
}

#[test]
fn write_cancels_running_check() {
    let slow = slow_fixture(SLOW_BINDINGS);

    // Uncancelled baseline.
    let mut baseline = Fixture::new(&[("slow.nix", &slow)]);
    let path = baseline.open("slow.nix");
    let t0 = Instant::now();
    baseline.db.check(&path).expect("slow is open");
    let full = t0.elapsed();

    let mut fx = Fixture::new(&[("slow.nix", &slow)]);
    let path = fx.open("slow.nix");
    let check_key_seen = {
        let log = fx.log.clone();
        let db = fx.db.clone();
        let file = fx.file("slow.nix").as_id();
        move || {
            log.snapshot().iter().any(|k| {
                k.key_index() == file
                    && db.ingredient_debug_name(k.ingredient_index()) == CHECK_FILE
            })
        }
    };

    let worker_db = fx.db.clone();
    let worker_path = path.clone();
    let worker = std::thread::spawn(move || {
        salsa::Cancelled::catch(AssertUnwindSafe(|| worker_db.check(&worker_path)))
    });

    while !check_key_seen() {
        std::thread::yield_now();
    }
    drop(check_key_seen);

    // `check_file` parses first; a write landing there cancels at the next
    // query boundary instead of mid-inference.
    std::thread::sleep(full / INFERENCE_START_DIVISOR);

    let t0 = Instant::now();
    fx.db.change(&path, "1".into());
    let latency = t0.elapsed();

    let outcome = worker
        .join()
        .expect("worker panicked with a non-cancel panic");
    assert!(outcome.is_err(), "check finished instead of cancelling");
    assert!(
        latency * 4 < full,
        "cancel took {latency:?}, full check {full:?}"
    );
    // Fresh state after the write.
    assert!(fx.db.check(&path).is_some());
}

/// Elements of `big_list`. Lowering it takes about a second in a test build.
const BIG_LIST_LEN: usize = 100_000;

/// A file with little inference but a lot to lower.
fn big_list() -> String {
    let items = "{ a = 1; b = x: x; } ".repeat(BIG_LIST_LEN);
    format!("[ {items}]")
}

/// A write during lowering of an open file cancels it without waiting for
/// lowering to finish.
#[test]
fn write_cancels_lowering() {
    let src = big_list();

    // Uncancelled lowering time, parse excluded.
    let baseline = Fixture::new(&[("big.nix", &src)]);
    let file = baseline.db.file(&baseline.path("big.nix"));
    let _ = parse(&baseline.db, file);
    let t0 = Instant::now();
    let _ = module_data(&baseline.db, file);
    let lowering = t0.elapsed();

    let mut fx = Fixture::new(&[("big.nix", &src)]);
    let path = fx.open("big.nix");
    let syntax_seen = {
        let log = fx.log.clone();
        let db = fx.db.clone();
        let file = fx.file("big.nix").as_id();
        move || {
            log.snapshot().iter().any(|k| {
                k.key_index() == file && db.ingredient_debug_name(k.ingredient_index()) == SYNTAX
            })
        }
    };

    let worker_db = fx.db.clone();
    let worker_path = path.clone();
    let worker = std::thread::spawn(move || {
        salsa::Cancelled::catch(AssertUnwindSafe(|| worker_db.check(&worker_path)))
    });

    while !syntax_seen() {
        std::thread::yield_now();
    }
    drop(syntax_seen);
    std::thread::sleep(lowering / INFERENCE_START_DIVISOR);

    let t0 = Instant::now();
    fx.db.change(&path, "1".into());
    let latency = t0.elapsed();

    let outcome = worker
        .join()
        .expect("worker panicked with a non-cancel panic");
    assert!(outcome.is_err(), "check finished instead of cancelling");
    assert!(
        latency * 4 < lowering,
        "cancel took {latency:?}, lowering {lowering:?}"
    );
}

// =============================================================================
// Context args and stats
// =============================================================================

#[test]
fn context_args_come_from_preloaded_config() {
    let mut fx = Fixture::new(&[
        ("modules/a.nix", "{ helper, ... }: helper 1"),
        ("other.nix", "1"),
        ("ctx.tix", "val helper :: int -> string;"),
    ]);
    let cfg: ProjectConfig = toml::from_str(
        r#"
        [context.mods]
        includes = ["modules/*.nix"]
        stubs = ["./ctx.tix"]
        "#,
    )
    .expect("valid tix.toml");
    let dir = fx.project.root_dir();
    fx.db.set_config(
        TypeAliasRegistry::default(),
        Some((&cfg, &dir)),
        StubGeneration::Settled,
    );

    let a = fx.db.file(&fx.path("modules/a.nix"));
    let other = fx.db.file(&fx.path("other.nix"));
    assert!(context_args(&fx.db, a).0.contains_key("helper"));
    assert!(context_args(&fx.db, other).0.is_empty());
}

#[test]
fn query_stats_count_memos() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    fx.db.check(&main);

    let stats = fx.db.query_stats();
    let count = |name: &str| stats.iter().find(|s| s.name == name).map_or(0, |s| s.count);
    assert_eq!(count(CHECK_FILE), 1, "{stats:?}");
    // main's own signature too: an open file's comes from its check.
    assert_eq!(count(FILE_SIGNATURE), 3, "{stats:?}");
}

// =============================================================================
// Diagnostics golden tests
// =============================================================================

/// `"line:col-line:col SEVERITY [code] message"`, plus related info.
fn render_diag(d: &lsp_types::Diagnostic) -> String {
    let r = d.range;
    let code = match &d.code {
        Some(lsp_types::NumberOrString::String(c)) => c.clone(),
        Some(lsp_types::NumberOrString::Number(n)) => n.to_string(),
        None => "-".to_string(),
    };
    let mut out = format!(
        "{}:{}-{}:{} {:?} [{code}] {}",
        r.start.line,
        r.start.character,
        r.end.line,
        r.end.character,
        d.severity.expect("severity set"),
        d.message
    );
    for rel in d.related_information.iter().flatten() {
        let rr = rel.location.range;
        out += &format!(
            " | related {}:{}-{}:{} {}",
            rr.start.line, rr.start.character, rr.end.line, rr.end.character, rel.message
        );
    }
    if let Some(tags) = &d.tags {
        out += &format!(" | tags {tags:?}");
    }
    out
}

/// One file set, the file opened in the editor, and its expected
/// diagnostics (`render_diag`, with the project dir as `$ROOT`).
struct Golden {
    files: Vec<(&'static str, &'static str)>,
    open: &'static str,
    expected: &'static [&'static str],
}

/// Drawn from the e2e diagnostics and multi-file tests. The expectations
/// were captured from the pre-salsa server pipeline, which these matched.
fn golden_fixtures() -> Vec<Golden> {
    vec![
        Golden {
            files: vec![("main.nix", "let x = undefined_var; in x")],
            open: "main.nix",
            expected: &[
                "0:8-0:21 Warning [E005] unresolved name `undefined_var`",
                "0:4-0:5 Hint [E014] type of `x` could not be inferred — consider adding a type annotation or stub",
            ],
        },
        Golden {
            files: vec![("main.nix", "let unused = 1; z = 2; in z")],
            open: "main.nix",
            expected: &["0:4-0:10 Warning [E019] unused binding `unused` | tags [Unnecessary]"],
        },
        Golden {
            files: vec![("main.nix", "args@{ a, b }: with a; http://x.org")],
            open: "main.nix",
            expected: &[
                "0:10-0:11 Hint [E020] unused formal `b` (may be used through `args`) | tags [Unnecessary]",
                "0:15-0:22 Warning [E021] unused `with`: no name in its body resolves through it | tags [Unnecessary]",
                "0:23-0:35 Warning [E024] URL literals are deprecated; use a string | tags [Deprecated]",
            ],
        },
        Golden {
            files: vec![("main.nix", "let x = 1; x = 2; in x")],
            open: "main.nix",
            expected: &[
                "0:11-0:12 Warning [E006] duplicate key `x` in binding set | related 0:4-0:5 first defined here",
            ],
        },
        Golden {
            files: vec![("main.nix", "let f = x: x + 1; in f \"s\"")],
            open: "main.nix",
            expected: &["0:23-0:26 Error [E001] type mismatch: expected `number`, got `string`"],
        },
        Golden {
            files: vec![(
                "main.nix",
                "let\n  # tix-ignore\n  x = undefined_a;\n  y = undefined_b;\nin x + y",
            )],
            open: "main.nix",
            expected: &[
                "3:6-3:17 Warning [E005] unresolved name `undefined_b`",
                "2:2-2:3 Hint [E014] type of `x` could not be inferred — consider adding a type annotation or stub",
                "3:2-3:3 Hint [E014] type of `y` could not be inferred — consider adding a type annotation or stub",
            ],
        },
        Golden {
            files: vec![("main.nix", "# tix-nocheck\nlet x = nope; in x")],
            open: "main.nix",
            expected: &[],
        },
        Golden {
            files: vec![("main.nix", "let f = x: x; y = f; in y")],
            open: "main.nix",
            expected: &[],
        },
        Golden {
            files: vec![("main.nix", "import ./missing.nix")],
            open: "main.nix",
            expected: &["0:0-0:20 Warning [E007] import target not found: $ROOT/missing.nix"],
        },
        Golden {
            files: vec![("main.nix", "import <somewhere>")],
            open: "main.nix",
            expected: &[
                "0:0-0:18 Warning [E012] cannot resolve angle bracket import `<somewhere>` — add a type annotation or stub",
            ],
        },
        Golden {
            files: vec![
                ("main.nix", "let l = import ./leaf.nix; in l.b"),
                ("leaf.nix", "{ a = 1; }"),
            ],
            open: "main.nix",
            expected: &[
                "0:32-0:33 Error [E002] missing field `b`, did you mean `a`? (available fields: `a`)",
            ],
        },
        Golden {
            files: vec![
                ("main.nix", MAIN_USES_A),
                ("mid.nix", MID),
                ("leaf.nix", "{ b = 1; }"),
            ],
            open: "main.nix",
            expected: &[
                "0:31-0:32 Error [E002] missing field `a`, did you mean `b`? (available fields: `b`)",
            ],
        },
        Golden {
            files: vec![
                (
                    "main.nix",
                    "let callPackage = f: a: f {}; in (callPackage ./pkg.nix {}).name + 1",
                ),
                ("pkg.nix", "{ }: { name = \"n\"; }"),
            ],
            open: "main.nix",
            expected: &["0:67-0:68 Error [E003] cannot apply `+` to `string` and `int`"],
        },
        Golden {
            files: vec![
                (
                    "main.nix",
                    "let /** type: x :: import(\"./types.nix\").T */ x = { a = \"s\"; }; in x",
                ),
                ("types.nix", "/** type T = { a: int }; */ 1"),
            ],
            open: "main.nix",
            expected: &["0:50-0:62 Error [E001] type mismatch: expected `int`, got `string`"],
        },
        Golden {
            files: vec![
                (
                    "main.nix",
                    "/** type S = typeof scope; */\nlet scope = { f = x: x; }; in import ./pkg.nix scope",
                ),
                (
                    "pkg.nix",
                    "/** type: args :: import(\"./main.nix\").S */\nargs: args.f 1",
                ),
            ],
            open: "pkg.nix",
            expected: &[
                "1:0-1:14 Warning [E016] type import of `$ROOT/main.nix` is cyclic — it leads back to this file; the imported type is unconstrained",
            ],
        },
    ]
}

#[test]
fn diagnostics_match_golden() {
    for golden in golden_fixtures() {
        let mut fx = Fixture::new(&golden.files);
        let path = fx.open(golden.open);
        let root = fx.project.root_dir().display().to_string();
        let actual: Vec<String> = fx
            .db
            .file_diagnostics(&path)
            .iter()
            .map(|d| render_diag(d).replace(&root, "$ROOT"))
            .collect();
        assert_eq!(actual, golden.expected, "fixture {:?}", golden.files);
    }
}

/// A file importing itself (`override = args: import ./self.nix args`)
/// sees itself as ⊤ instead of iterating a cycle whose type grows every
/// round.
#[test]
fn self_import_is_top() {
    let mut fx = Fixture::new(&[("a.nix", "{ x = 1; self = import ./a.nix; }")]);
    let a = fx.open("a.nix");

    let result = fx.db.check(&a).expect("a is open");
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    let FileSig::Typed(sig) = file_signature(&fx.db, fx.file("a.nix")) else {
        panic!("not typed");
    };
    assert!(sig.to_string().contains("x: int"), "{sig}");
}

/// Open files in an import cycle get real types from their full checks.
#[test]
fn open_import_cycle_sees_real_types() {
    let mut fx = Fixture::new(&[("a.nix", CYCLE_A), ("b.nix", CYCLE_B)]);
    let a = fx.open("a.nix");
    let b = fx.open("b.nix");

    for path in [&a, &b] {
        let result = fx.db.check(path).expect("open");
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    }

    let sig = |name: &str| match file_signature(&fx.db, fx.file(name)) {
        FileSig::Typed(sig) => sig.to_string(),
        other => panic!("{name}: {other:?}"),
    };
    assert_eq!(sig("a.nix"), "{ x: int, y: string }");
    assert_eq!(sig("b.nix"), "{ w: int, z: string }");
}

mod hegel_tests {
    use hegel::generators;
    use hegel::TestCase;

    use super::*;

    const CASES: u64 = 64;
    const SOURCE: &str = "src.nix";

    /// Signature of `src.nix` through the database.
    fn signature(fx: &Fixture) -> FileSig {
        let file = fx.db.file(&fx.path(SOURCE));
        file_signature(&fx.db, file).clone()
    }

    /// A file's signature is the same whether it comes from SignatureOnly
    /// inference (closed) or its full check (open).
    #[hegel::test(test_cases = CASES)]
    fn open_signature_matches_closed(tc: TestCase) {
        let src = tc.draw(crate::pbt::nix_source());
        let mut fx = Fixture::new(&[(SOURCE, src.as_str())]);
        let closed = signature(&fx);

        fx.open(SOURCE);
        assert_eq!(signature(&fx), closed, "{src}");
    }

    const MAX_RING: usize = 4;

    /// A literal and its inferred type.
    const LITERALS: [(&str, &str); 4] = [
        ("1", "int"),
        ("\"s\"", "string"),
        ("true", "bool"),
        ("1.5", "float"),
    ];

    fn ring_file(index: usize) -> String {
        format!("f{index}.nix")
    }

    /// Signatures of every file in the ring, opening `first`.
    fn ring_signatures(files: &[(String, String)], first: usize) -> Vec<String> {
        let refs: Vec<(&str, &str)> = files
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str()))
            .collect();
        let mut fx = Fixture::new(&refs);
        let opened = fx.open(&ring_file(first));
        let result = fx.db.check(&opened).expect("opened");
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

        files
            .iter()
            .map(|(name, _)| match file_signature(&fx.db, fx.file(name)) {
                FileSig::Typed(sig) => sig.to_string(),
                other => panic!("{name}: {other:?}"),
            })
            .collect()
    }

    /// A ring of files, each reading a literal field of the next: every
    /// file gets its neighbour's real type, whichever file is opened first.
    #[hegel::test(test_cases = CASES)]
    fn import_ring_order_independent(tc: TestCase) {
        let len = tc.draw(
            generators::integers::<usize>()
                .min_value(2)
                .max_value(MAX_RING),
        );
        let kinds: Vec<usize> = (0..len)
            .map(|_| tc.draw(generators::integers::<usize>().max_value(LITERALS.len() - 1)))
            .collect();

        let files: Vec<(String, String)> = (0..len)
            .map(|i| {
                let next = (i + 1) % len;
                let src = format!(
                    "{{ lit = {}; next = (import ./{}).lit; }}",
                    LITERALS[kinds[i]].0,
                    ring_file(next)
                );
                (ring_file(i), src)
            })
            .collect();

        let first = tc.draw(generators::integers::<usize>().max_value(len - 1));
        let sigs = ring_signatures(&files, first);

        for (i, sig) in sigs.iter().enumerate() {
            let next = (i + 1) % len;
            let expected = format!(
                "{{ lit: {}, next: {} }}",
                LITERALS[kinds[i]].1, LITERALS[kinds[next]].1
            );
            assert_eq!(*sig, expected, "{}", files[i].0);
        }
    }
}

/// Last complete checks are kept for as many open files as `check_file`
/// memoizes, not for every open file.
#[test]
fn complete_checks_are_bounded() {
    const OPEN: usize = MAX_COMPLETE_CHECKS + 4;

    let names: Vec<String> = (0..OPEN).map(|i| format!("f{i}.nix")).collect();
    let files: Vec<(&str, &str)> = names.iter().map(|n| (n.as_str(), "1")).collect();
    let mut fx = Fixture::new(&files);

    for name in &names {
        let path = fx.open(name);
        fx.db.file_diagnostics(&path);
    }

    let kept: Vec<&String> = names
        .iter()
        .filter(|n| fx.db.last_complete_check(fx.file(n)).is_some())
        .collect();
    assert_eq!(kept.len(), MAX_COMPLETE_CHECKS);
    // The least recently checked go first.
    assert!(fx.db.last_complete_check(fx.file(&names[0])).is_none());
    assert!(fx
        .db
        .last_complete_check(fx.file(&names[OPEN - 1]))
        .is_some());
}

/// An open file imported by another open file is inferred once: its
/// signature comes from its full check.
#[test]
fn open_import_inferred_once() {
    let mut fx = chain();
    let main = fx.open("main.nix");
    let mid = fx.open("mid.nix");
    super::infer::inference_log::take();

    fx.db.check(&main).expect("main is open");
    fx.db.check(&mid).expect("mid is open");

    let mid_runs = super::infer::inference_log::take()
        .into_iter()
        .filter(|(path, _)| *path == mid)
        .count();
    assert_eq!(mid_runs, 1);
}

// =============================================================================
// Suppression by kind and file exclusion
// =============================================================================

const UNRESOLVED_SRC: &str = "let x = undefined_var; in x";

fn suppress_config(suppress: &[&str], excluded_files: &[&str]) -> crate::config::DiagnosticsConfig {
    crate::config::DiagnosticsConfig {
        suppress: suppress.iter().map(|s| s.to_string()).collect(),
        excluded_files: excluded_files.iter().map(|s| s.to_string()).collect(),
        ..Default::default()
    }
}

#[test]
fn suppress_by_name_or_code() {
    for entry in ["unresolved-name", "E005"] {
        let mut fx = Fixture::new(&[("main.nix", UNRESOLVED_SRC)]);
        fx.open("main.nix");
        fx.db
            .set_diagnostics_config(suppress_config(&[entry, "unknown-type"], &[]));
        assert_eq!(fx.diag_codes("main.nix"), Vec::<String>::new(), "{entry}");
    }
}

#[test]
fn excluded_file_gets_no_diagnostics_or_inference() {
    let mut fx = Fixture::new(&[
        ("gen/main.nix", UNRESOLVED_SRC),
        ("main.nix", UNRESOLVED_SRC),
    ]);
    fx.open("gen/main.nix");
    fx.open("main.nix");
    let pattern = format!("{}/gen/**", fx.project.root_dir().display());
    fx.db
        .set_diagnostics_config(suppress_config(&[], &[&pattern]));
    fx.log.take();

    assert!(fx.diag_codes("gen/main.nix").is_empty());
    let events = fx.log.take();
    assert!(
        !fx.ran(&events, CHECK_FILE, "gen/main.nix"),
        "{:?}",
        fx.describe(&events)
    );
    assert!(fx.diag_codes("main.nix").contains(&"E005".to_string()));
}

const GENERATED_SRC: &str =
    "# This file was @generated by crate2nix\n{ crates = { a = undefined_var; }; }";

#[test]
fn generated_file_is_skipped() {
    let mut fx = Fixture::new(&[
        ("Cargo.nix", GENERATED_SRC),
        ("main.nix", "(import ./Cargo.nix).crates.b.c + 1"),
    ]);
    fx.open("Cargo.nix");
    fx.open("main.nix");

    assert!(fx.diag_codes("Cargo.nix").is_empty());
    assert!(fx.diag_codes("main.nix").is_empty());
}

#[test]
fn generated_file_checked_when_configured() {
    let mut fx = Fixture::new(&[("Cargo.nix", GENERATED_SRC)]);
    let cfg: ProjectConfig =
        toml::from_str("[inference]\ncheck_generated = true").expect("valid tix.toml");
    let dir = fx.project.root_dir();
    fx.db.set_config(
        TypeAliasRegistry::default(),
        Some((&cfg, &dir)),
        StubGeneration::Settled,
    );
    fx.open("Cargo.nix");

    assert!(fx.diag_codes("Cargo.nix").contains(&"E005".to_string()));
}
