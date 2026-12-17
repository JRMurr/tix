// ==============================================================================
// FileSnapshot from database queries
// ==============================================================================
//
// Feature handlers (hover, completion, ...) read a `FileSnapshot`. This module
// builds one from the salsa database: syntax from `syntax`/`imports`/
// `context_args`, inference from `check_file` (open files only). Snapshots
// share the query outputs (`Arc`s), so building one copies no AST.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use crossbeam_channel::RecvTimeoutError;
use lang_check::CheckResult;

use crate::convert::LineIndex;
use crate::db::{self, Config, Db, SourceFile, TixDatabase};
use crate::import_nav::SyntaxSource;
use crate::state::{ContextArgTypes, FileSnapshot, InferenceData, SyntaxData};

/// What a handler needs from a file.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Need {
    Syntax,
    /// Syntax plus the full check result (computed on demand).
    Inference,
}

/// Handler view of one file. Closed files have no inference.
pub fn file_snapshot(db: &TixDatabase, path: &Path, need: Need) -> FileSnapshot {
    snapshot_of(db, db.file(path), need)
}

fn snapshot_of(db: &TixDatabase, file: SourceFile, need: Need) -> FileSnapshot {
    let syntax = syntax_data(db, file);
    let inference = match need {
        Need::Syntax => None,
        Need::Inference => db::full_check(db, file).get(),
    };

    if let Some(check) = &inference {
        db.note_complete_check(file, Arc::clone(&syntax), Arc::clone(check));
    }
    FileSnapshot {
        syntax,
        inference: inference.map(|check_result| InferenceData { check_result }),
    }
}

/// Memoized, so a snapshot is built once per change of the file, not per
/// request.
#[salsa::tracked(returns(clone), no_eq, lru = 32)]
pub(crate) fn syntax_data(db: &dyn Db, file: SourceFile) -> Arc<SyntaxData> {
    Arc::new(build_syntax(db, file, context_arg_types(db, file)))
}

/// A file's context arg types. Its inputs (config, registry) don't change
/// with the file's text, so edits reuse it.
#[salsa::tracked(returns(clone), no_eq, lru = 32)]
fn context_arg_types(db: &dyn Db, file: SourceFile) -> ContextArgTypes {
    let registry = Config::get(db).registry(db);
    let context = db::context_args(db, file);
    Arc::new(crate::ty_nav::convert_context_args(&context.0, &registry))
}

/// Syntax of another file, for cross-file navigation. Context arg types are
/// left empty: converting them per importer is costly and navigation never
/// reads them. Closed files are lowered outside salsa: references and rename
/// visit every importer, and memoized syntax would stay resident.
fn cross_file_syntax(db: &dyn Db, file: SourceFile) -> Arc<SyntaxData> {
    if file.open(db) {
        return Arc::new(build_syntax(db, file, ContextArgTypes::default()));
    }

    let text = file.text(db).unwrap_or_default();
    let syntax = db::syntax_untracked(db, &text);
    let imports = db::file_imports(db, file, &syntax.module);
    let module = syntax.module;

    Arc::new(SyntaxData {
        parsed: syntax.parsed,
        line_index: LineIndex::new(text),
        module: module.module,
        module_indices: module.indices,
        source_map: Arc::new(syntax.source_map),
        name_res: module.name_res,
        scopes: module.scopes,
        import_targets: imports.targets.clone(),
        name_to_import: imports.name_to_import.clone(),
        context_arg_types: ContextArgTypes::default(),
    })
}

fn build_syntax(db: &dyn Db, file: SourceFile, context_arg_types: ContextArgTypes) -> SyntaxData {
    let syntax = db::syntax(db, file);
    let data = syntax.module(db);
    let imports = db::imports(db, file);

    SyntaxData {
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
    }
}

// =============================================================================
// Completion: newest check, or the last complete one
// =============================================================================

/// Last complete check of an open file and the syntax it was computed from.
pub type CompleteCheck = (Arc<SyntaxData>, Arc<CheckResult>);

/// How long completion waits for the check of the newest text before
/// falling back to the last complete check.
const NEWEST_CHECK_WAIT: Duration = Duration::from_millis(150);

/// How often that wait polls for a pending write.
const CANCEL_POLL: Duration = Duration::from_millis(10);

/// Runs a job on another thread (the server's worker pool).
pub type Spawn<'a> = &'a dyn Fn(Box<dyn FnOnce() + Send>);

/// Snapshot for completion: the newest syntax and check if the check is
/// ready within `NEWEST_CHECK_WAIT`; else the last complete check with the
/// syntax it was computed from (completion maps it onto the newest tree);
/// else the newest syntax without inference.
pub fn completion_snapshot(db: &TixDatabase, path: &Path, spawn: Spawn) -> FileSnapshot {
    let file = db.file(path);
    if let Some(snap) = newest_check(db, file, spawn) {
        return snap;
    }

    if let Some((syntax, check_result)) = db.last_complete_check(file) {
        return FileSnapshot {
            syntax,
            inference: Some(InferenceData { check_result }),
        };
    }
    FileSnapshot {
        syntax: syntax_data(db, file),
        inference: None,
    }
}

/// The newest check, if it finishes within `NEWEST_CHECK_WAIT`. It runs as
/// a `spawn`ed job so the wait can give up; past the deadline it keeps
/// running, warming the memo, until done or cancelled by an edit.
fn newest_check(db: &TixDatabase, file: SourceFile, spawn: Spawn) -> Option<FileSnapshot> {
    let (tx, rx) = crossbeam_channel::bounded(1);
    let worker_db = db.clone();
    spawn(Box::new(move || {
        // Cancellation unwinds out of the job; the waiter falls back.
        let snap = snapshot_of(&worker_db, file, Need::Inference);
        let _ = tx.send(snap);
    }));

    let deadline = Instant::now() + NEWEST_CHECK_WAIT;
    loop {
        // An edit cancels the request (completion is retried on new text).
        salsa::Database::unwind_if_revision_cancelled(db);
        let now = Instant::now();
        if now >= deadline {
            return None;
        }
        match rx.recv_timeout(CANCEL_POLL.min(deadline - now)) {
            Ok(snap) => return snap.inference.is_some().then_some(snap),
            Err(RecvTimeoutError::Timeout) => continue,
            Err(RecvTimeoutError::Disconnected) => return None,
        }
    }
}

// =============================================================================
// Cross-file syntax through the database
// =============================================================================

/// Reads other files through the database, so open buffers win over disk.
/// Query reads only: a pending edit cancels the reader.
pub struct DbSources<'db>(pub &'db TixDatabase);

impl SyntaxSource for DbSources<'_> {
    fn syntax(&self, path: &Path) -> Option<Arc<SyntaxData>> {
        let file = self.0.file(path);
        if !db::file_exists(self.0, file) {
            return None;
        }
        Some(cross_file_syntax(self.0, file))
    }

    fn importers(&self, path: &Path) -> Vec<PathBuf> {
        self.0.importer_paths(path)
    }
}

#[cfg(test)]
mod tests {
    use lang_check::aliases::TypeAliasRegistry;

    use super::*;
    use crate::test_util::TempProject;

    const OLD: &str = "{ a = 1; }";
    const NEW: &str = "{ b = 1; }";

    /// An open file checked at `OLD`, then edited to `NEW`.
    fn edited() -> (TempProject, TixDatabase, PathBuf) {
        let project = TempProject::new(&[("main.nix", OLD)]);
        let path = project.root_dir().join("main.nix");
        let mut db = TixDatabase::new(TypeAliasRegistry::default());
        db.open(&path, OLD.into());
        file_snapshot(&db, &path, Need::Inference);
        db.change(&path, NEW.into());
        (project, db, path)
    }

    fn root_type(snap: &FileSnapshot) -> String {
        let check = &snap.inference.as_ref().expect("inference").check_result;
        let inf = check.inference.as_ref().expect("inference result");
        let entry = snap.syntax.module.entry_expr;
        let root = inf.expr_ty(entry).expect("root type");
        root.arena.display(root.root).to_string()
    }

    #[test]
    fn completion_uses_newest_check() {
        let (_project, db, path) = edited();

        let snap = completion_snapshot(&db, &path, &|job| job());

        assert!(root_type(&snap).contains('b'), "{}", root_type(&snap));
    }

    /// A check job still queued at the deadline (busy pool): the last
    /// complete check.
    #[test]
    fn completion_falls_back_when_queued() {
        let (_project, db, path) = edited();
        let queued = parking_lot::Mutex::new(Vec::new());

        let snap = completion_snapshot(&db, &path, &|job| queued.lock().push(job));

        assert!(root_type(&snap).contains('a'), "{}", root_type(&snap));
    }

    /// A check job that ended without a result (cancelled): the last
    /// complete check, without waiting.
    #[test]
    fn completion_falls_back_when_dropped() {
        let (_project, db, path) = edited();

        let snap = completion_snapshot(&db, &path, &drop);

        assert!(root_type(&snap).contains('a'), "{}", root_type(&snap));
    }

    /// Regression: navigation memoized every closed file it visited, and
    /// nothing evicted it.
    #[test]
    fn closed_cross_file_syntax_not_memoized() {
        let project = TempProject::new(&[("lib.nix", "{ a = 1; }")]);
        let path = project.root_dir().join("lib.nix");
        let mut db = TixDatabase::new(TypeAliasRegistry::default());

        let syntax = DbSources(&db).syntax(&path).expect("lib.nix exists");
        assert_eq!(syntax.module.names().count(), 1);

        let stats = db.query_stats();
        let memoized: Vec<_> = stats
            .iter()
            .filter(|s| ["parse", "syntax", "line_index"].contains(&s.name) && s.count > 0)
            .collect();
        assert!(memoized.is_empty(), "{memoized:?}");
    }

    /// Regression: every edit re-expanded all context arg types.
    #[test]
    fn context_arg_types_survive_edits() {
        use crate::test_util::ContextTestSetup;

        let mut ctx = ContextTestSetup::new("{ cfg, ... }: 1", "val cfg :: { x: int };");
        let before = ctx.snapshot();
        ctx.state
            .update_file(ctx.nix_path.clone(), "{ cfg, ... }: 2".into());
        let after = ctx.snapshot();

        let arena = |snap: &FileSnapshot| Arc::clone(&snap.syntax.context_arg_types["cfg"].arena);
        assert!(Arc::ptr_eq(&arena(&before), &arena(&after)));
    }
}
