// ==============================================================================
// Salsa database for the LSP
// ==============================================================================
//
// Inputs: one `SourceFile` per path (text + open flag) and a singleton
// `Config` (registry, preloaded tix.toml contexts, diagnostics settings).
// Queries derive everything else: parse → syntax → imports / context args →
// file_signature (for importers) and check_file (Full, open files only) →
// diagnostics. A closed file's signature comes from SignatureOnly inference,
// an open file's from its check, so open files are inferred once.
//
// Import targets are discovered lazily: queries map a path to its
// `SourceFile` through the `Vfs` side table, which creates the input (reading
// the disk once) the first time a path is seen. The mapping never changes,
// so the lookup needs no dependency edge; reads of the input's fields carry
// it. Later disk changes come in through `file_changed_on_disk`.

mod diags;
mod infer;
mod inputs;
mod project;
#[cfg(test)]
mod project_tests;
mod source;
mod symbols;
#[cfg(test)]
mod tests;

use std::path::{Path, PathBuf};
use std::sync::Arc;

use lang_check::aliases::TypeAliasRegistry;
use lang_check::{CancelCheck, CheckResult, InferenceLimits};
use lsp_types::Diagnostic;
use parking_lot::Mutex;
use rustc_hash::FxHashMap as HashMap;
use salsa::{Durability, Setter};

use crate::config::DiagnosticsConfig;
use crate::snapshot::CompleteCheck;
use crate::state::SyntaxData;
use tix_project::config::{ProjectConfig, StubGeneration};

pub use diags::diagnostics;
use infer::WeakCheckSlot;
pub use infer::{file_signature, full_check, type_exports, CheckSlot, FileSig, TypeExports};
pub use inputs::{normalize_path, Config, ProjectContexts, SourceFile, Vfs};
use project::OpenState;
pub use project::{
    import_graph, importers, project_files, workspace_files, ImportGraph, Workspace,
};
pub use source::{
    context_args, file_exists, file_imports, imports, line_index, module_data, parse, syntax,
    syntax_untracked, ContextArgs, FileImports, ModuleData, Parsed, Syntax,
};
pub use symbols::{
    file_symbols, outline, workspace_symbols, FileSymbol, OutlineSource, MAX_WORKSPACE_SYMBOLS,
};
#[cfg(test)]
pub(crate) use symbols::{match_quality, MatchQuality};

#[salsa::db]
pub trait Db: salsa::Database {
    /// The input for `path`, created (from disk) on first use.
    fn file(&self, path: &Path) -> SourceFile;

    /// Cancel hook for inference: unwinds with `salsa::Cancelled` once a
    /// write is pending.
    fn cancel_check(&self) -> CancelCheck;

    /// Record a freshly computed check so `close` can free it.
    fn note_check(&self, file: SourceFile, slot: &CheckSlot);

    /// Record a complete check of `file` with the syntax it was computed
    /// from, for completion's stale fallback (see `last_complete_check`).
    fn note_complete_check(
        &self,
        file: SourceFile,
        syntax: Arc<SyntaxData>,
        check: Arc<CheckResult>,
    );

    /// RSS limit (MiB) past which inference bails with partial results.
    fn rss_limit_mb(&self) -> Option<f64>;

    /// Blocks inference of `file` while an installed gate holds it.
    #[cfg(feature = "test_support")]
    fn hold_if_gated(&self, file: SourceFile);

    /// The installed gate, if `file` is marked to hold at `phase`'s first
    /// cancel poll.
    #[cfg(feature = "test_support")]
    fn poll_gate(&self, file: SourceFile, phase: CancelPhase) -> Option<Arc<crate::gate::Gate>>;
}

/// Work on a file that polls cancellation partway through.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CancelPhase {
    Lowering,
    Inference,
}

/// The cancel hook for `phase` of `file`.
pub(crate) fn file_cancel_check(
    db: &dyn Db,
    file: SourceFile,
    #[cfg_attr(not(feature = "test_support"), allow(unused_variables))] phase: CancelPhase,
) -> CancelCheck {
    let check = db.cancel_check();
    #[cfg(feature = "test_support")]
    if let Some(gate) = db.poll_gate(file, phase) {
        return CancelCheck::new(move || {
            gate.hold(|| {
                check.is_cancelled();
            });
            check.is_cancelled()
        });
    }
    #[cfg(not(feature = "test_support"))]
    let _ = file;
    check
}

/// Open files whose last complete check is kept. Matches `check_file`'s
/// `lru`, so a result its memo evicted isn't kept alive here.
pub const MAX_COMPLETE_CHECKS: usize = 16;

/// Last complete checks, evicting the least recently checked file past
/// `MAX_COMPLETE_CHECKS`.
#[derive(Default)]
struct RecentChecks {
    entries: HashMap<SourceFile, (u64, CompleteCheck)>,
    tick: u64,
}

impl RecentChecks {
    fn insert(&mut self, file: SourceFile, check: CompleteCheck) {
        self.tick += 1;
        self.entries.insert(file, (self.tick, check));
        if self.entries.len() <= MAX_COMPLETE_CHECKS {
            return;
        }

        let oldest = self
            .entries
            .iter()
            .min_by_key(|(_, (tick, _))| *tick)
            .map(|(&file, _)| file);
        if let Some(oldest) = oldest {
            self.entries.remove(&oldest);
        }
    }

    fn get(&self, file: SourceFile) -> Option<CompleteCheck> {
        self.entries.get(&file).map(|(_, check)| check.clone())
    }

    fn remove(&mut self, file: SourceFile) {
        self.entries.remove(&file);
    }
}

#[salsa::db]
#[derive(Clone)]
pub struct TixDatabase {
    storage: salsa::Storage<Self>,
    vfs: Arc<Vfs>,
    /// Slots handed out by `check_file`, for `close` and introspection.
    checks: Arc<Mutex<HashMap<SourceFile, WeakCheckSlot>>>,
    /// Last complete check per open file, for the `MAX_COMPLETE_CHECKS`
    /// most recently checked. Outside salsa, which keeps no old revisions;
    /// written only once a check finished, so cancellation never leaves a
    /// partial entry. Dropped on close.
    complete_checks: Arc<Mutex<RecentChecks>>,
    rss_limit_mb: Option<f64>,
    #[cfg(feature = "test_support")]
    gate: Option<Arc<crate::gate::Gate>>,
}

#[salsa::db]
impl salsa::Database for TixDatabase {}

#[salsa::db]
impl Db for TixDatabase {
    fn file(&self, path: &Path) -> SourceFile {
        self.vfs.file(self, path)
    }

    fn cancel_check(&self) -> CancelCheck {
        // A handle of our own: the hook must be 'static. It lives only as
        // long as the inference run, so it never blocks a writer for long.
        let handle = Mutex::new(self.clone());
        CancelCheck::new(move || {
            salsa::Database::unwind_if_revision_cancelled(&*handle.lock());
            false
        })
    }

    fn note_check(&self, file: SourceFile, slot: &CheckSlot) {
        self.checks.lock().insert(file, slot.downgrade());
    }

    fn note_complete_check(
        &self,
        file: SourceFile,
        syntax: Arc<SyntaxData>,
        check: Arc<CheckResult>,
    ) {
        // Recording a closed file would pin its result.
        if file.open(self) {
            self.complete_checks.lock().insert(file, (syntax, check));
        }
    }

    fn rss_limit_mb(&self) -> Option<f64> {
        self.rss_limit_mb
    }

    #[cfg(feature = "test_support")]
    fn hold_if_gated(&self, file: SourceFile) {
        let Some(gate) = &self.gate else {
            return;
        };
        let marked = file
            .text(self)
            .is_some_and(|text| text.contains(crate::gate::HOLD_MARKER));
        if marked {
            gate.hold(|| salsa::Database::unwind_if_revision_cancelled(self));
        }
    }

    #[cfg(feature = "test_support")]
    fn poll_gate(&self, file: SourceFile, phase: CancelPhase) -> Option<Arc<crate::gate::Gate>> {
        let gate = self.gate.as_ref()?;
        let marked = file.text(self)?.contains(crate::gate::poll_marker(phase));
        marked.then(|| Arc::clone(gate))
    }
}

/// Queries executed so far (salsa `WillExecute` events).
#[cfg(test)]
#[derive(Clone, Default)]
pub(crate) struct EventLog(Arc<Mutex<Vec<salsa::DatabaseKeyIndex>>>);

#[cfg(test)]
impl EventLog {
    pub(crate) fn take(&self) -> Vec<salsa::DatabaseKeyIndex> {
        std::mem::take(&mut *self.0.lock())
    }
}

/// Per-query memo statistics from salsa's memory report.
#[derive(Debug, Clone)]
pub struct QueryStats {
    pub name: &'static str,
    pub count: usize,
    pub size_of_fields: usize,
    pub size_of_metadata: usize,
}

impl TixDatabase {
    pub fn new(registry: TypeAliasRegistry) -> Self {
        Self::with_storage(registry, salsa::Storage::new(None))
    }

    /// Inference bails once process RSS exceeds `limit_mb`. Set before any
    /// query runs: changing it later does not invalidate memos.
    pub fn with_rss_limit(mut self, limit_mb: Option<f64>) -> Self {
        self.rss_limit_mb = limit_mb;
        self
    }

    /// Install a gate holding inference of marked files. Set before any
    /// query runs.
    #[cfg(feature = "test_support")]
    pub fn set_gate(&mut self, gate: Arc<crate::gate::Gate>) {
        self.gate = Some(gate);
    }

    #[cfg(feature = "test_support")]
    pub(crate) fn gate(&self) -> Option<Arc<crate::gate::Gate>> {
        self.gate.clone()
    }

    /// A database that records every query execution, for tests.
    #[cfg(test)]
    pub(crate) fn with_event_log(registry: TypeAliasRegistry) -> (Self, EventLog) {
        let log = EventLog::default();
        let sink = log.clone();
        let storage = salsa::Storage::new(Some(Box::new(move |event: salsa::Event| {
            if let salsa::EventKind::WillExecute { database_key } = event.kind {
                sink.0.lock().push(database_key);
            }
        })));
        (Self::with_storage(registry, storage), log)
    }

    fn with_storage(registry: TypeAliasRegistry, storage: salsa::Storage<Self>) -> Self {
        let db = Self {
            storage,
            vfs: Arc::default(),
            checks: Arc::default(),
            complete_checks: Arc::default(),
            rss_limit_mb: None,
            #[cfg(feature = "test_support")]
            gate: None,
        };
        let _config = Config::builder(
            Arc::new(registry),
            Arc::default(),
            DiagnosticsConfig::default(),
            InferenceLimits::default(),
        )
        .registry_durability(Durability::HIGH)
        .contexts_durability(Durability::HIGH)
        .diagnostics_durability(Durability::HIGH)
        .limits_durability(Durability::HIGH)
        .new(&db);
        project::new_workspace(&db);
        db
    }

    // -------------------------------------------------------------------------
    // Inputs
    // -------------------------------------------------------------------------

    /// The editor opened `path` with `text`. The buffer wins over the disk
    /// until `close`.
    pub fn open(&mut self, path: &Path, text: Arc<str>) {
        let file = self.file(path);
        // Always write, even if the text matches the disk: the durability
        // drops to BUFFER_TEXT now rather than on the first edit, where the
        // drop would defeat backdating and re-check everything downstream.
        file.set_text(self)
            .with_durability(inputs::BUFFER_TEXT)
            .to(Some(text));
        if !file.open(self) {
            file.set_open(self).to(true);
        }
        self.track_open(file, OpenState::Open);
    }

    /// The editor changed the buffer of an open file.
    pub fn change(&mut self, path: &Path, text: Arc<str>) {
        let file = self.file(path);
        self.set_text(file, Some(text), inputs::BUFFER_TEXT);
    }

    /// The editor closed `path`: fall back to the disk and free its check.
    pub fn close(&mut self, path: &Path) {
        let Some(file) = self.vfs.get(path) else {
            return;
        };
        file.set_open(self).to(false);
        self.track_open(file, OpenState::Closed);
        // Always write: restores the disk durability (see `open`).
        let text = inputs::read_disk(file.path(self));
        file.set_text(self)
            .with_durability(inputs::DISK_TEXT)
            .to(text);

        if let Some(slot) = self.checks.lock().remove(&file).and_then(|s| s.upgrade()) {
            slot.clear();
        }
        self.complete_checks.lock().remove(file);
    }

    /// The file watcher saw `path` change (or appear, or vanish). Ignored for
    /// open files: the buffer wins. Paths no query has touched are ignored.
    pub fn file_changed_on_disk(&mut self, path: &Path) {
        let Some(file) = self.vfs.get(path) else {
            return;
        };
        if file.open(self) {
            return;
        }
        let text = inputs::read_disk(file.path(self));
        self.set_text(file, text, inputs::DISK_TEXT);
    }

    /// Replace the registry and tix.toml config. Context stubs are loaded
    /// here, so context resolution inside queries never mutates the registry.
    /// Also globs the `[project] includes` files.
    pub fn set_config(
        &mut self,
        mut registry: TypeAliasRegistry,
        project: Option<(&ProjectConfig, &Path)>,
        generation: StubGeneration,
    ) {
        let contexts = match project {
            Some((cfg, dir)) => ProjectContexts {
                config_dir: Some(dir.to_path_buf()),
                contexts: tix_project::config::load_contexts(
                    cfg,
                    dir,
                    &mut registry,
                    generation,
                    &mut |w| log::warn!("{w}"),
                ),
            },
            None => ProjectContexts::default(),
        };

        let config = Config::get(self);
        config
            .set_registry(self)
            .with_durability(Durability::HIGH)
            .to(Arc::new(registry));
        config
            .set_contexts(self)
            .with_durability(Durability::HIGH)
            .to(Arc::new(contexts));
        let limits = project
            .map(|(cfg, _)| cfg.inference.limits())
            .unwrap_or_default();
        if config.limits(self) != limits {
            config
                .set_limits(self)
                .with_durability(Durability::HIGH)
                .to(limits);
        }
        self.set_project(project);
    }

    pub fn set_diagnostics_config(&mut self, dc: DiagnosticsConfig) {
        Config::get(self)
            .set_diagnostics(self)
            .with_durability(Durability::HIGH)
            .to(dc);
    }

    /// Skips the write (and the new revision) when nothing changed.
    fn set_text(&mut self, file: SourceFile, text: Option<Arc<str>>, durability: Durability) {
        if file.text(self) == text {
            return;
        }
        file.set_text(self).with_durability(durability).to(text);
    }

    // -------------------------------------------------------------------------
    // Queries
    // -------------------------------------------------------------------------

    /// Full check of an open file. `None` for closed or unknown files.
    pub fn check(&self, path: &Path) -> Option<Arc<CheckResult>> {
        let file = self.vfs.get(path)?;
        full_check(self, file).get()
    }

    /// Last complete check of an open file and the syntax it came from.
    /// May be older than the current text.
    pub fn last_complete_check(&self, file: SourceFile) -> Option<CompleteCheck> {
        self.complete_checks.lock().get(file)
    }

    /// LSP diagnostics of an open file (empty for closed files).
    pub fn file_diagnostics(&self, path: &Path) -> Arc<Vec<Diagnostic>> {
        match self.vfs.get(path) {
            Some(file) => Arc::clone(diagnostics(self, file)),
            None => Arc::default(),
        }
    }

    // -------------------------------------------------------------------------
    // Introspection (for `tix.debug.stats`)
    // -------------------------------------------------------------------------

    /// Files whose full check result is currently held in memory.
    pub fn live_check_files(&self) -> Vec<PathBuf> {
        let mut checks = self.checks.lock();
        checks.retain(|_, slot| slot.upgrade().is_some_and(|s| s.is_live()));
        let mut paths: Vec<PathBuf> = checks.keys().map(|f| f.path(self).clone()).collect();
        paths.sort();
        paths
    }

    /// Number of files known to the database (opened or reached by imports).
    pub fn file_count(&self) -> usize {
        self.vfs.file_count()
    }

    /// Memo counts and sizes per query. Like a write, this cancels running
    /// queries and waits for other handles to drop.
    pub fn query_stats(&mut self) -> Vec<QueryStats> {
        let db: &mut dyn salsa::Database = self;
        let info = db.memory_usage();
        let mut stats: Vec<QueryStats> = info
            .queries
            .into_iter()
            .map(|(name, q)| QueryStats {
                name,
                count: q.count(),
                size_of_fields: q.size_of_fields(),
                size_of_metadata: q.size_of_metadata(),
            })
            .collect();
        stats.sort_by_key(|s| s.name);
        stats
    }
}
