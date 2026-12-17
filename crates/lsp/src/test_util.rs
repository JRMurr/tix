use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

static COUNTER: AtomicU32 = AtomicU32::new(0);

/// Generate a unique temporary file path for tests, avoiding collisions
/// when tests run in parallel.
pub fn temp_path(name: &str) -> PathBuf {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("tix_test_{}_{id}_{name}", std::process::id()))
}

/// Find the byte offset of a pattern in source text.
pub fn find_offset(src: &str, pattern: &str) -> u32 {
    src.find(pattern).expect("pattern not found in source") as u32
}

/// Parse `# ^<num>` marker comments from source.
///
/// Embed `# ^<num>` comments in test source where `^` points to the column
/// on the **previous line** where the cursor should be, and `<num>` is a
/// marker ID. Since `#` is a valid Nix comment, markers don't affect parsing.
///
/// Returns a BTreeMap from marker number to byte offset on the previous line.
pub fn parse_markers(src: &str) -> BTreeMap<u32, u32> {
    let mut markers = BTreeMap::new();
    let lines: Vec<&str> = src.lines().collect();

    for (line_idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if !trimmed.starts_with('#') {
            continue;
        }

        let mut search_from = 0;
        while let Some(caret_pos) = line[search_from..].find('^') {
            let abs_caret_pos = search_from + caret_pos;
            let after_caret = &line[abs_caret_pos + 1..];

            // Parse the marker number immediately after `^`.
            let num_str: String = after_caret
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .collect();
            if num_str.is_empty() {
                search_from = abs_caret_pos + 1;
                continue;
            }
            let marker_num: u32 = num_str.parse().unwrap();

            // The column of `^` on the marker line corresponds to the
            // same column on the PREVIOUS line.
            assert!(line_idx > 0, "marker on first line has no previous line");
            let prev_line_start: usize = lines[..line_idx - 1]
                .iter()
                .map(|l| l.len() + 1) // +1 for the newline
                .sum();

            let byte_offset = (prev_line_start + abs_caret_pos) as u32;
            markers.insert(marker_num, byte_offset);
            search_from = abs_caret_pos + 1 + num_str.len();
        }
    }

    markers
}

/// A temporary directory with Nix files for multi-file LSP tests.
///
/// Files are written as `(relative_name, contents)` pairs. The directory
/// and all its contents are cleaned up on drop — unless `owned` is false
/// (see [`TempProject::from_existing`]).
pub struct TempProject {
    dir: PathBuf,
    /// When false, `Drop` won't delete the directory. Used by `from_existing`
    /// to wrap directories we don't own (e.g. nixpkgs in the nix store).
    owned: bool,
}

impl TempProject {
    pub fn new(files: &[(&str, &str)]) -> Self {
        let dir = temp_path("project");
        std::fs::create_dir_all(&dir).expect("create temp dir");
        for (name, contents) in files {
            let path = dir.join(name);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).expect("create parent dirs");
            }
            std::fs::write(&path, contents).expect("write temp file");
        }
        TempProject { dir, owned: true }
    }

    /// Wrap an existing directory without taking ownership.
    ///
    /// The directory will NOT be deleted on drop — use this for directories
    /// we don't own (e.g. nixpkgs from the nix store).
    pub fn from_existing(dir: PathBuf) -> Self {
        TempProject { dir, owned: false }
    }

    pub fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name).canonicalize().expect("canonicalize")
    }

    /// Canonical root directory path (resolves symlinks).
    pub fn root_dir(&self) -> PathBuf {
        self.dir.canonicalize().unwrap_or_else(|_| self.dir.clone())
    }

    /// Write (or overwrite) a file within the project directory.
    pub fn write_file(&self, name: &str, contents: &str) {
        let path = self.dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(&path, contents).unwrap();
    }

    /// Read a file's contents from the project directory.
    pub fn read_file(&self, name: &str) -> String {
        std::fs::read_to_string(self.path(name)).expect("read temp file")
    }
}

impl Drop for TempProject {
    fn drop(&mut self) {
        if self.owned {
            let _ = std::fs::remove_dir_all(&self.dir);
        }
    }
}

// ==============================================================================
// Unit-test-only helpers: FileSnapshots built through the salsa database
// ==============================================================================

// Re-export internal types for unit tests. Placed before the module definition
// to satisfy clippy::items_after_test_module.
#[cfg(test)]
pub use internal::*;

#[cfg(test)]
mod internal {
    use rustc_hash::FxHashSet as HashSet;
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    use lang_ast::Expr;
    use lsp_types::Url;
    use rowan::ast::AstNode;
    use salsa::Setter;

    use crate::db::{Config, TixDatabase};
    use crate::snapshot::{file_snapshot, Need};
    use crate::state::FileSnapshot;
    use lang_check::aliases::{DocIndex, TypeAliasRegistry};
    use tix_project::config::{ContextConfig, ProjectConfig, StubGeneration};

    use super::temp_path;

    /// A `TixDatabase` that tests open files in and read snapshots from, the
    /// way the server does.
    pub struct TestDb {
        pub db: TixDatabase,
        /// The database's registry (context stubs loaded). Mutate it with
        /// `Arc::make_mut`; the next `update_file` pushes it to the database.
        pub registry: Arc<TypeAliasRegistry>,
    }

    impl TestDb {
        pub fn new(registry: TypeAliasRegistry) -> Self {
            Self::from_db(TixDatabase::new(registry))
        }

        /// Database configured with a tix.toml living in `config_dir`.
        pub fn with_project(
            registry: TypeAliasRegistry,
            config: &ProjectConfig,
            config_dir: &Path,
        ) -> Self {
            let mut db = TixDatabase::new(TypeAliasRegistry::default());
            db.set_config(
                registry,
                Some((config, config_dir)),
                StubGeneration::Settled,
            );
            Self::from_db(db)
        }

        fn from_db(db: TixDatabase) -> Self {
            let registry = Config::get(&db).registry(&db);
            Self { db, registry }
        }

        /// Open (or change) `path` with `contents`, as the editor would.
        pub fn update_file(&mut self, path: PathBuf, contents: String) {
            let config = Config::get(&self.db);
            if !Arc::ptr_eq(&config.registry(&self.db), &self.registry) {
                config
                    .set_registry(&mut self.db)
                    .to(Arc::clone(&self.registry));
            }
            self.db.open(&path, contents.into());
        }

        /// Snapshot with inference, as request handlers see it.
        pub fn snapshot(&self, path: &Path) -> FileSnapshot {
            file_snapshot(&self.db, path, Need::Inference)
        }
    }

    /// Single-file analysis setup for LSP tests.
    pub struct TestAnalysis {
        pub state: TestDb,
        pub path: PathBuf,
        pub root: rnix::Root,
    }

    impl TestAnalysis {
        pub fn new(src: &str) -> Self {
            Self::with_registry(src, TypeAliasRegistry::default())
        }

        pub fn with_registry(src: &str, registry: TypeAliasRegistry) -> Self {
            let path = temp_path("test.nix");
            let mut state = TestDb::new(registry);
            state.update_file(path.clone(), src.to_string());
            let root = state.snapshot(&path).syntax.parsed.tree();
            Self { state, path, root }
        }

        pub fn snapshot(&self) -> FileSnapshot {
            self.state.snapshot(&self.path)
        }

        pub fn uri(&self) -> Url {
            Url::from_file_path(&self.path).unwrap()
        }
    }

    /// Test setup with context stubs (`.tix` declarations) injected via ProjectConfig.
    ///
    /// Used by both completion and hover tests that need NixOS module context.
    /// Creates a temp directory with the stubs file, configures a ProjectConfig
    /// that matches all `.nix` files, runs analysis, and cleans up on drop.
    pub struct ContextTestSetup {
        pub state: TestDb,
        pub nix_path: PathBuf,
        temp_dir: PathBuf,
    }

    impl ContextTestSetup {
        pub fn new(src: &str, context_stubs: &str) -> Self {
            let temp_dir = temp_path("ctx");
            std::fs::create_dir_all(&temp_dir).unwrap();

            // Write context stubs to a file in the temp directory.
            let stubs_path = temp_dir.join("test_context.tix");
            std::fs::write(&stubs_path, context_stubs).unwrap();

            let nix_path = temp_dir.join("test.nix");

            // Configure project context: all .nix files get our test context stubs.
            let mut context = indexmap::IndexMap::default();
            context.insert(
                "test".to_string(),
                ContextConfig {
                    includes: vec!["*.nix".to_string()],
                    excludes: vec![],
                    stubs: vec!["test_context.tix".to_string()],
                },
            );
            let config = ProjectConfig {
                stubs: Default::default(),
                context,
                project: None,
                diagnostics: None,
                inference: Default::default(),
            };
            let mut state = TestDb::with_project(TypeAliasRegistry::default(), &config, &temp_dir);
            state.update_file(nix_path.clone(), src.to_string());

            Self {
                state,
                nix_path,
                temp_dir,
            }
        }

        pub fn snapshot(&self) -> FileSnapshot {
            self.state.snapshot(&self.nix_path)
        }

        pub fn docs(&self) -> &DocIndex {
            &self.state.registry.docs
        }

        pub fn root(&self) -> rnix::Root {
            self.snapshot().syntax.parsed.tree()
        }
    }

    impl Drop for ContextTestSetup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.temp_dir);
        }
    }

    // ==============================================================================
    // Position enumeration for PBT
    // ==============================================================================

    /// Categories of cursor positions that exercise different LSP code paths.
    #[derive(Debug, Clone)]
    pub enum InterestingPosition {
        /// On a name binding (let x = ..., { x ? default, ... }: ..., etc.)
        NameBinding { byte_offset: u32 },
        /// On a name reference (a variable use site)
        NameReference { byte_offset: u32 },
        /// On an expression node (any mapped expression)
        Expression { byte_offset: u32 },
    }

    impl InterestingPosition {
        pub fn byte_offset(&self) -> u32 {
            match self {
                Self::NameBinding { byte_offset }
                | Self::NameReference { byte_offset }
                | Self::Expression { byte_offset } => *byte_offset,
            }
        }
    }

    /// Extract all interesting cursor positions from an analyzed file.
    ///
    /// Walks the module's names and expressions via the source map to collect
    /// positions that would exercise different LSP code paths (hover, goto-def,
    /// completion, etc.). Deduplicates by byte offset.
    pub fn interesting_positions(
        snapshot: &FileSnapshot,
        root: &rnix::Root,
    ) -> Vec<InterestingPosition> {
        let analysis = &snapshot.syntax;
        let mut seen = HashSet::default();
        let mut positions = Vec::new();

        // Name bindings: let-bound names, lambda params, pattern fields, etc.
        for (name_id, _name) in analysis.module.names() {
            if let Some(ptr) = analysis.source_map.nodes_for_name(name_id).next() {
                let offset = ptr.to_node(root.syntax()).text_range().start();
                let offset = u32::from(offset);
                if seen.insert(offset) {
                    positions.push(InterestingPosition::NameBinding {
                        byte_offset: offset,
                    });
                }
            }
        }

        // Expressions: references go into NameReference, everything else into Expression.
        for (expr_id, expr) in analysis.module.exprs() {
            if let Some(ptr) = analysis.source_map.node_for_expr(expr_id) {
                let offset = ptr.to_node(root.syntax()).text_range().start();
                let offset = u32::from(offset);
                if !seen.insert(offset) {
                    continue;
                }
                if matches!(expr, Expr::Reference(_)) {
                    positions.push(InterestingPosition::NameReference {
                        byte_offset: offset,
                    });
                } else {
                    positions.push(InterestingPosition::Expression {
                        byte_offset: offset,
                    });
                }
            }
        }

        positions
    }
}
