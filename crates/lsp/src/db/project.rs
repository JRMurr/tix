// ==============================================================================
// Project indexes: project file list, workspace files, reverse imports
// ==============================================================================
//
// Syntax-only replacements for the warmup: nothing here runs inference.
//
// `Workspace` (singleton input) holds the `[project] includes` file list and
// the set of open files. The list is globbed by the wrapper (filesystem
// access stays out of queries) on `set_config`, `rescan_project`, and
// incrementally on watcher events (`project_path_changed`). Files map to
// `SourceFile`s through the Vfs, so a project file's text is read once on
// first use.
//
// `import_graph` inverts `imports()` over the workspace files. Edits that
// leave a file's imports unchanged are cut off at `imports` (compared by
// value), so the graph is only rebuilt when an import edge changes.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use salsa::{Durability, Setter};

use super::inputs::SourceFile;
use super::source::imports;
use super::{Db, TixDatabase};
use crate::project_config::{ProjectConfig, ProjectMatcher};

/// Project scope and open files. Created with the database.
#[salsa::input(singleton)]
pub struct Workspace {
    /// Compiled `[project]` globs. Read by the wrapper only.
    #[returns(clone)]
    pub matcher: Option<Arc<ProjectMatcher>>,

    /// Files matched by `[project] includes`, sorted.
    #[returns(clone)]
    pub project_paths: Arc<[PathBuf]>,

    /// Files open in the editor.
    #[returns(clone)]
    pub open_files: Arc<[SourceFile]>,
}

/// Rarely changes (config load, file create/delete): queries reading only
/// the file list skip revalidation after ordinary edits.
const PROJECT_PATHS: Durability = Durability::HIGH;

/// Changes on every open/close, like buffer text.
const OPEN_FILES: Durability = Durability::LOW;

/// Whether a file entered or left the open set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OpenState {
    Open,
    Closed,
}

pub(crate) fn new_workspace(db: &TixDatabase) -> Workspace {
    Workspace::builder(None, Arc::default(), Arc::default())
        .matcher_durability(PROJECT_PATHS)
        .project_paths_durability(PROJECT_PATHS)
        .open_files_durability(OPEN_FILES)
        .new(db)
}

/// `[project] includes` files. Inputs are created (text read) on first call.
#[salsa::tracked(returns(ref))]
pub fn project_files(db: &dyn Db) -> Arc<[SourceFile]> {
    let paths = Workspace::get(db).project_paths(db);
    paths.iter().map(|p| db.file(p)).collect()
}

/// Project files plus open files: the universe for cross-file indexes.
#[salsa::tracked(returns(ref))]
pub fn workspace_files(db: &dyn Db) -> Arc<[SourceFile]> {
    let open = Workspace::get(db).open_files(db);
    let mut seen = HashSet::default();
    project_files(db)
        .iter()
        .chain(open.iter())
        .copied()
        .filter(|f| seen.insert(*f))
        .collect()
}

/// Reverse value-import edges over the workspace files: target → importers.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct ImportGraph {
    importers: HashMap<SourceFile, Arc<[SourceFile]>>,
}

#[salsa::tracked(returns(ref))]
pub fn import_graph(db: &dyn Db) -> Arc<ImportGraph> {
    let mut reverse: HashMap<SourceFile, Vec<SourceFile>> = HashMap::default();
    for &file in workspace_files(db).iter() {
        for target in &imports(db, file).paths {
            reverse.entry(db.file(target)).or_default().push(file);
        }
    }

    Arc::new(ImportGraph {
        importers: reverse
            .into_iter()
            .map(|(target, files)| (target, files.into()))
            .collect(),
    })
}

/// Workspace files that directly import `file` (value imports), in
/// workspace order. Barrels re-exporting `file` are among them; following
/// them further is the caller's call (see `import_nav`).
#[salsa::tracked(returns(ref))]
pub fn importers(db: &dyn Db, file: SourceFile) -> Arc<[SourceFile]> {
    import_graph(db)
        .importers
        .get(&file)
        .cloned()
        .unwrap_or_default()
}

impl TixDatabase {
    /// Set the project scope from tix.toml and glob it. `None` clears it.
    pub fn set_project(&mut self, project: Option<(&ProjectConfig, &Path)>) {
        let matcher = project.and_then(|(cfg, dir)| ProjectMatcher::new(cfg, dir).map(Arc::new));
        Workspace::get(self)
            .set_matcher(self)
            .with_durability(PROJECT_PATHS)
            .to(matcher);
        self.rescan_project();
    }

    /// Re-glob the project directory (e.g. after a bulk change on disk).
    pub fn rescan_project(&mut self) {
        let workspace = Workspace::get(self);
        let mut paths = workspace
            .matcher(self)
            .map(|m| m.walk())
            .unwrap_or_default();
        paths.sort();
        self.set_project_paths(paths.into());
    }

    /// The watcher saw `path` created or deleted: add or drop it from the
    /// project files without re-walking. Returns whether the list changed.
    /// Content changes go through `file_changed_on_disk`.
    pub fn project_path_changed(&mut self, path: &Path) -> bool {
        let workspace = Workspace::get(self);
        let Some(matcher) = workspace.matcher(self) else {
            return false;
        };
        let canonical = path.canonicalize().ok();
        let key = canonical.clone().unwrap_or_else(|| path.to_path_buf());
        if !matcher.matches(&key) {
            return false;
        }

        let current = workspace.project_paths(self);
        let pos = current.binary_search(&key);
        let paths: Vec<PathBuf> = match (canonical.is_some() && key.is_file(), pos) {
            (true, Err(at)) => {
                let mut v = current.to_vec();
                v.insert(at, key);
                v
            }
            (false, Ok(at)) => {
                let mut v = current.to_vec();
                v.remove(at);
                v
            }
            _ => return false,
        };
        self.set_project_paths(paths.into());
        true
    }

    /// Paths of the `[project] includes` files.
    pub fn project_paths(&self) -> Arc<[PathBuf]> {
        Workspace::get(self).project_paths(self)
    }

    fn set_project_paths(&mut self, paths: Arc<[PathBuf]>) {
        let workspace = Workspace::get(self);
        if workspace.project_paths(self) == paths {
            return;
        }
        workspace
            .set_project_paths(self)
            .with_durability(PROJECT_PATHS)
            .to(paths);
    }

    /// Keep `Workspace::open_files` in step with `open`/`close`.
    pub(crate) fn track_open(&mut self, file: SourceFile, state: OpenState) {
        let workspace = Workspace::get(self);
        let current = workspace.open_files(self);
        let present = current.contains(&file);
        let files: Arc<[SourceFile]> = match (state, present) {
            (OpenState::Open, false) => current.iter().copied().chain([file]).collect(),
            (OpenState::Closed, true) => current.iter().copied().filter(|f| *f != file).collect(),
            _ => return,
        };
        workspace
            .set_open_files(self)
            .with_durability(OPEN_FILES)
            .to(files);
    }

    /// Paths of the files that directly import `path`.
    pub fn importer_paths(&self, path: &Path) -> Vec<PathBuf> {
        let file = self.file(path);
        importers(self, file)
            .iter()
            .map(|f| f.path(self).clone())
            .collect()
    }
}
