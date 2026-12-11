// ==============================================================================
// FileSnapshot from database queries
// ==============================================================================
//
// Feature handlers (hover, completion, ...) read a `FileSnapshot`. This module
// builds one from the salsa database: syntax from `syntax`/`imports`/
// `context_args`, inference from `check_file` (open files only).

use std::path::{Path, PathBuf};
use std::sync::Arc;

use dashmap::DashMap;

use crate::db::{self, Config, Db, SourceFile, TixDatabase};
use crate::import_nav::SourceReader;
use crate::state::{FileSnapshot, InferenceData, SyntaxData};

/// What a handler needs from a file.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Need {
    Syntax,
    /// Syntax plus the full check result (computed on demand).
    Inference,
}

/// Handler view of one file. Closed files have no inference.
pub fn file_snapshot(db: &TixDatabase, path: &Path, need: Need) -> FileSnapshot {
    let file = db.file(path);
    let inference = match need {
        Need::Syntax => None,
        Need::Inference => db::check_file(db, file)
            .get()
            .map(|check_result| InferenceData { check_result }),
    };

    FileSnapshot {
        syntax: syntax_data(db, file),
        inference,
    }
}

/// Syntax snapshots of `paths`, for cross-file handlers.
// TODO: use the project index instead of open files only.
pub fn syntax_snapshots(db: &TixDatabase, paths: &[PathBuf]) -> DashMap<PathBuf, FileSnapshot> {
    paths
        .iter()
        .map(|path| (path.clone(), file_snapshot(db, path, Need::Syntax)))
        .collect()
}

/// The query outputs in the shape handlers read, shared (`Arc`s) rather
/// than copied. Memoized per change of the file.
#[salsa::tracked(returns(clone), no_eq, lru = 32)]
fn syntax_data(db: &dyn Db, file: SourceFile) -> Arc<SyntaxData> {
    let syntax = db::syntax(db, file);
    let data = syntax.module(db);
    let imports = db::imports(db, file);
    let registry = Config::get(db).registry(db);
    let context = db::context_args(db, file);
    let (context_arg_types, context_arg_arena) =
        crate::ty_nav::convert_context_args(&context.0, &registry);

    Arc::new(SyntaxData {
        parsed: db::parse(db, file).parse().clone(),
        line_index: db::line_index(db, file).clone(),
        module: Arc::clone(&data.module),
        module_indices: Arc::clone(&data.indices),
        source_map: Arc::clone(syntax.source_map(db)),
        name_res: Arc::clone(&data.name_res),
        scopes: Arc::clone(&data.scopes),
        import_targets: imports.targets.clone(),
        name_to_import: imports.name_to_import.clone(),
        context_arg_types,
        context_arg_arena,
    })
}

/// Reads other files through the database, so open buffers win over disk.
pub struct DbSources<'db>(pub &'db TixDatabase);

impl SourceReader for DbSources<'_> {
    fn read(&self, path: &Path) -> Option<Arc<str>> {
        self.0.file(path).text(self.0)
    }
}
