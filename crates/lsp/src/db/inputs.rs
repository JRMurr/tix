// ==============================================================================
// Salsa inputs: source files and configuration
// ==============================================================================

use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use dashmap::DashMap;
use lang_check::aliases::TypeAliasRegistry;
use lang_check::InferenceLimits;
use salsa::Durability;

use crate::config::DiagnosticsConfig;
use tix_project::config::LoadedContext;

/// One file, keyed by its normalized path (see [`normalize_path`]). Created
/// on demand by [`Vfs::file`], so import targets need no pre-registration.
#[salsa::input(debug)]
pub struct SourceFile {
    #[returns(ref)]
    pub path: PathBuf,

    /// `None` when the file does not exist on disk.
    #[returns(clone)]
    pub text: Option<Arc<str>>,

    /// Open in the editor. Only open files get a full `check_file`.
    #[returns(copy)]
    pub open: bool,
}

/// Global settings. Changing any field re-checks everything that read it.
#[salsa::input(singleton)]
pub struct Config {
    #[returns(clone)]
    pub registry: Arc<TypeAliasRegistry>,

    #[returns(clone)]
    pub contexts: Arc<ProjectContexts>,

    #[returns(clone)]
    pub diagnostics: DiagnosticsConfig,

    /// tix.toml's `[inference]` limits.
    #[returns(copy)]
    pub limits: InferenceLimits,
}

/// tix.toml contexts with their stubs preloaded, so resolving a file's
/// context args is a pure glob match.
#[derive(Debug, Default)]
pub struct ProjectContexts {
    pub config_dir: Option<PathBuf>,
    pub contexts: Vec<LoadedContext>,
}

/// Durability of text read from disk: changes far less often than buffers.
pub(crate) const DISK_TEXT: Durability = Durability::MEDIUM;

/// Durability of text owned by the editor.
pub(crate) const BUFFER_TEXT: Durability = Durability::LOW;

/// Path → [`SourceFile`] side table. A path always maps to the same input,
/// so looking it up inside a query needs no dependency edge: the reads of
/// the input's fields carry the dependency.
#[derive(Default)]
pub struct Vfs {
    files: DashMap<PathBuf, SourceFile>,
}

impl Vfs {
    /// Get or create the input for `path`. New inputs read the disk once;
    /// later disk changes arrive through `file_changed_on_disk`.
    pub fn file(&self, db: &dyn salsa::Database, path: &Path) -> SourceFile {
        let key = normalize_path(path);
        if let Some(file) = self.files.get(&key) {
            return *file;
        }

        *self.files.entry(key.clone()).or_insert_with(|| {
            let text = read_disk(&key);
            SourceFile::builder(key, text, false)
                .path_durability(Durability::HIGH)
                .text_durability(DISK_TEXT)
                .new(db)
        })
    }

    /// The input for `path`, if any query or edit created one.
    pub fn get(&self, path: &Path) -> Option<SourceFile> {
        self.files.get(&normalize_path(path)).map(|f| *f)
    }

    pub fn file_count(&self) -> usize {
        self.files.len()
    }
}

pub(crate) fn read_disk(path: &Path) -> Option<Arc<str>> {
    std::fs::read_to_string(path).ok().map(Arc::from)
}

/// Canonical path if it exists. Otherwise the nearest existing ancestor,
/// canonicalized, joined with the rest: a file keeps its key after deletion
/// even through a symlinked directory, and a missing import target shares
/// one with the file later created there.
pub fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(canonical) = path.canonicalize() {
        return canonical;
    }

    let lexical = lexical_normalize(path);
    let existing = lexical.ancestors().skip(1).find_map(|a| {
        let canonical = a.canonicalize().ok()?;
        Some((a, canonical))
    });
    let Some((ancestor, canonical)) = existing else {
        return lexical;
    };
    let rest = lexical
        .strip_prefix(ancestor)
        .expect("an ancestor prefixes the path");
    canonical.join(rest)
}

fn lexical_normalize(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            c => out.push(c),
        }
    }
    out
}
