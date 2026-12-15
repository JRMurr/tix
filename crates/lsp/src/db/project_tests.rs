use std::path::{Path, PathBuf};
use std::time::Instant;

use lang_check::aliases::TypeAliasRegistry;
use salsa::{Database, DatabaseKeyIndex};

use super::*;
use crate::test_util::TempProject;
use tix_project::config::{ProjectConfig, ProjectSection, StubGeneration};

// =============================================================================
// Helpers
// =============================================================================

const IMPORT_GRAPH: &str = "import_graph";
const IMPORTS: &str = "imports";
const INFERENCE_QUERIES: [&str; 2] = ["check_file", "file_signature"];

fn project_config(includes: &[&str], excludes: &[&str]) -> ProjectConfig {
    let strings = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect();
    ProjectConfig {
        project: Some(ProjectSection {
            includes: strings(includes),
            excludes: strings(excludes),
            ..Default::default()
        }),
        ..Default::default()
    }
}

struct Project {
    project: TempProject,
    db: TixDatabase,
    log: EventLog,
}

impl Project {
    fn new(files: &[(&str, &str)], includes: &[&str], excludes: &[&str]) -> Self {
        let project = TempProject::new(files);
        let (mut db, log) = TixDatabase::with_event_log(TypeAliasRegistry::default());
        let cfg = project_config(includes, excludes);
        db.set_config(
            TypeAliasRegistry::default(),
            Some((&cfg, &project.root_dir())),
            StubGeneration::Settled,
        );
        Self { project, db, log }
    }

    fn path(&self, name: &str) -> PathBuf {
        self.project.root_dir().join(name)
    }

    /// Project file names relative to the root, sorted.
    fn project_names(&self) -> Vec<String> {
        let root = self.project.root_dir();
        self.db
            .project_paths()
            .iter()
            .map(|p| p.strip_prefix(&root).unwrap().display().to_string())
            .collect()
    }

    fn importer_names(&self, name: &str) -> Vec<String> {
        let root = self.project.root_dir();
        let mut names: Vec<String> = self
            .db
            .importer_paths(&self.path(name))
            .iter()
            .map(|p| p.strip_prefix(&root).unwrap().display().to_string())
            .collect();
        names.sort();
        names
    }

    fn open(&mut self, name: &str) {
        let path = self.path(name);
        let text = std::fs::read_to_string(&path).expect("fixture file exists");
        self.db.open(&path, text.into());
    }

    fn query_names(&self, events: &[DatabaseKeyIndex]) -> Vec<String> {
        events
            .iter()
            .map(|k| {
                self.db
                    .ingredient_debug_name(k.ingredient_index())
                    .into_owned()
            })
            .collect()
    }

    /// Whether `query` executed for the file `name`.
    fn ran_for(&self, events: &[DatabaseKeyIndex], query: &str, name: &str) -> bool {
        use salsa::plumbing::AsId;
        let Some(file) = self.db.vfs.get(&self.path(name)) else {
            return false;
        };
        events.iter().any(|k| {
            k.key_index() == file.as_id()
                && self.db.ingredient_debug_name(k.ingredient_index()) == query
        })
    }
}

// =============================================================================
// project_files
// =============================================================================

#[test]
fn project_files_respect_includes_and_excludes() {
    let p = Project::new(
        &[
            ("lib/a.nix", "1"),
            ("lib/b.nix", "2"),
            ("lib/Cargo.nix", "3"),
            ("vendor/c.nix", "4"),
            ("lib/notes.txt", "x"),
            ("top.nix", "5"),
        ],
        &["lib/**/*.nix", "vendor/**/*.nix"],
        &["vendor", "**/Cargo.nix"],
    );

    assert_eq!(p.project_names(), ["lib/a.nix", "lib/b.nix"]);
    assert_eq!(project_files(&p.db).len(), 2);
}

#[test]
fn created_file_joins_and_deleted_file_leaves() {
    let mut p = Project::new(&[("lib/a.nix", "1")], &["lib/*.nix"], &[]);
    let before = project_files(&p.db).len();

    p.project.write_file("lib/new.nix", "2");
    assert!(p.db.project_path_changed(&p.path("lib/new.nix")));
    assert_eq!(p.project_names(), ["lib/a.nix", "lib/new.nix"]);
    assert_eq!(project_files(&p.db).len(), before + 1);

    // Outside the includes: ignored.
    p.project.write_file("other.nix", "3");
    assert!(!p.db.project_path_changed(&p.path("other.nix")));

    std::fs::remove_file(p.path("lib/a.nix")).unwrap();
    assert!(p.db.project_path_changed(&p.path("lib/a.nix")));
    assert_eq!(p.project_names(), ["lib/new.nix"]);
}

#[test]
fn rescan_picks_up_created_file() {
    let mut p = Project::new(&[("lib/a.nix", "1")], &["lib/**/*.nix"], &[]);
    p.project.write_file("lib/sub/deep.nix", "2");

    p.db.rescan_project();

    assert_eq!(p.project_names(), ["lib/a.nix", "lib/sub/deep.nix"]);
}

#[test]
fn excluded_dir_blocks_incremental_add() {
    let mut p = Project::new(&[("lib/a.nix", "1")], &["**/*.nix"], &["result"]);
    p.project.write_file("result/out.nix", "2");

    assert!(!p.db.project_path_changed(&p.path("result/out.nix")));
    p.db.rescan_project();
    assert_eq!(p.project_names(), ["lib/a.nix"]);
}

#[test]
fn no_project_section_means_no_files() {
    let p = Project::new(&[("a.nix", "1")], &[], &[]);
    assert!(project_files(&p.db).is_empty());
}

// =============================================================================
// importers
// =============================================================================

const C: &str = "{ x = 1; }";
const IMPORTS_C: &str = "let c = import ./c.nix; in c.x";

fn abc() -> Project {
    Project::new(
        &[("a.nix", IMPORTS_C), ("b.nix", IMPORTS_C), ("c.nix", C)],
        &["*.nix"],
        &[],
    )
}

#[test]
fn importers_inverts_imports() {
    let p = abc();
    assert_eq!(p.importer_names("c.nix"), ["a.nix", "b.nix"]);
    assert!(p.importer_names("a.nix").is_empty());
}

#[test]
fn dropping_an_import_updates_importers() {
    let mut p = abc();
    p.open("a.nix");
    assert_eq!(p.importer_names("c.nix"), ["a.nix", "b.nix"]);

    p.db.change(&p.path("a.nix"), "42".into());

    assert_eq!(p.importer_names("c.nix"), ["b.nix"]);
}

#[test]
fn open_file_outside_project_counts_as_importer() {
    let mut p = Project::new(
        &[("lib/c.nix", C), ("main.nix", "import ./lib/c.nix")],
        &["lib/*.nix"],
        &[],
    );
    assert!(p.importer_names("lib/c.nix").is_empty());

    p.open("main.nix");
    assert_eq!(p.importer_names("lib/c.nix"), ["main.nix"]);

    p.db.close(&p.path("main.nix"));
    assert!(p.importer_names("lib/c.nix").is_empty());
}

#[test]
fn whitespace_edit_does_not_rebuild_import_graph() {
    let mut p = abc();
    p.open("a.nix");
    p.importer_names("c.nix");
    p.log.take();

    p.db.change(&p.path("a.nix"), format!("{IMPORTS_C}\n\n").into());
    assert_eq!(p.importer_names("c.nix"), ["a.nix", "b.nix"]);

    let events = p.log.take();
    let names = p.query_names(&events);
    assert!(!names.iter().any(|n| n == IMPORT_GRAPH), "{names:?}");
    for file in ["a.nix", "b.nix", "c.nix"] {
        assert!(!p.ran_for(&events, IMPORTS, file), "{file}: {names:?}");
    }
}

#[test]
fn non_import_edit_reruns_only_edited_files_imports() {
    let mut p = abc();
    p.open("a.nix");
    p.importer_names("c.nix");
    p.log.take();

    p.db.change(
        &p.path("a.nix"),
        "let c = import ./c.nix; in c.x + 1".into(),
    );
    assert_eq!(p.importer_names("c.nix"), ["a.nix", "b.nix"]);

    let events = p.log.take();
    let names = p.query_names(&events);
    assert!(p.ran_for(&events, IMPORTS, "a.nix"), "{names:?}");
    assert!(!p.ran_for(&events, IMPORTS, "b.nix"), "{names:?}");
    assert!(!names.iter().any(|n| n == IMPORT_GRAPH), "{names:?}");
}

// =============================================================================
// Workspace symbols
// =============================================================================

#[test]
fn workspace_symbols_find_never_opened_project_file() {
    let p = Project::new(
        &[
            (
                "lib/helpers.nix",
                "{ myHelper = x: x; nested = { innerThing = 1; }; }",
            ),
            ("lib/other.nix", "let unrelated = 1; in unrelated"),
        ],
        &["lib/*.nix"],
        &[],
    );
    p.log.take();

    let found = workspace_symbols(&p.db, "myhelper");
    let inner = workspace_symbols(&p.db, "innerthing");

    assert_eq!(found.len(), 1, "{found:?}");
    let expected_uri = lsp_types::Url::from_file_path(p.path("lib/helpers.nix")).unwrap();
    assert_eq!(found[0].location.uri, expected_uri);
    assert_eq!(found[0].kind, lsp_types::SymbolKind::FUNCTION);
    assert_eq!(inner[0].container_name.as_deref(), Some("nested"));

    let names = p.query_names(&p.log.take());
    for q in INFERENCE_QUERIES {
        assert!(!names.iter().any(|n| n == q), "{q} ran: {names:?}");
    }
}

#[test]
fn file_symbols_rerun_only_for_edited_file() {
    let mut p = abc();
    p.open("a.nix");
    workspace_symbols(&p.db, "");
    p.log.take();

    p.db.change(&p.path("a.nix"), format!("  {IMPORTS_C}").into());
    workspace_symbols(&p.db, "");

    let events = p.log.take();
    assert!(p.ran_for(&events, "file_symbols", "a.nix"));
    assert!(!p.ran_for(&events, "file_symbols", "b.nix"));
}

/// Indexing a big `[project] includes` must not leave every file's syntax
/// memoized: salsa's LRU only evicts at the next revision.
#[test]
fn index_memoizes_no_syntax_for_closed_files() {
    let mut p = abc();
    p.open("a.nix");
    p.log.take();

    assert_eq!(p.importer_names("c.nix"), ["a.nix", "b.nix"]);
    assert!(!workspace_symbols(&p.db, "x").is_empty());

    let events = p.log.take();
    let names = p.query_names(&events);
    assert!(p.ran_for(&events, IMPORTS, "b.nix"), "{names:?}");
    for query in ["parse", "syntax", "line_index"] {
        for file in ["b.nix", "c.nix"] {
            assert!(
                !p.ran_for(&events, query, file),
                "{query}({file}): {names:?}"
            );
        }
    }
}

// =============================================================================
// Scale: nixpkgs lib/
// =============================================================================

fn nixpkgs_src() -> Option<PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = std::process::Command::new("nix")
        .args(["eval", "--raw", ".#nixpkgs-src"])
        .current_dir(root)
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| PathBuf::from(String::from_utf8_lossy(&out.stdout).trim()))
}

#[test]
#[ignore = "needs nix and nixpkgs; prints timings"]
fn index_nixpkgs_lib() {
    let Some(nixpkgs) = nixpkgs_src() else {
        eprintln!("skipping: nixpkgs not available");
        return;
    };
    let (mut db, log) = TixDatabase::with_event_log(TypeAliasRegistry::default());
    let cfg = project_config(&["lib/**/*.nix"], &[]);

    let t = Instant::now();
    db.set_config(
        TypeAliasRegistry::default(),
        Some((&cfg, &nixpkgs)),
        StubGeneration::Settled,
    );
    let glob = t.elapsed();

    let t = Instant::now();
    let all = workspace_symbols(&db, "").len();
    let symbols = t.elapsed();

    let t = Instant::now();
    let platforms = db
        .importer_paths(&nixpkgs.join("lib/systems/platforms.nix"))
        .len();
    let graph = t.elapsed();

    let t = Instant::now();
    let hits = workspace_symbols(&db, "concatStrings").len();
    let requery = t.elapsed();

    let names: Vec<_> = log
        .take()
        .iter()
        .map(|k| db.ingredient_debug_name(k.ingredient_index()).into_owned())
        .collect();
    for q in INFERENCE_QUERIES {
        assert!(!names.iter().any(|n| n == q), "{q} ran");
    }

    eprintln!(
        "files={} glob={glob:?} symbols(all={all})={symbols:?} \
         importers(platforms={platforms})={graph:?} requery(hits={hits})={requery:?}",
        db.project_paths().len()
    );
    for s in db.query_stats() {
        eprintln!(
            "{:<20} count={:<6} fields={:<10} metadata={}",
            s.name, s.count, s.size_of_fields, s.size_of_metadata
        );
    }
    assert!(platforms > 0);
}
