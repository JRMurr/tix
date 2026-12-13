// ==============================================================================
// Inference queries: signatures, type exports, full checks
// ==============================================================================
//
// `file_signature` runs SignatureOnly inference with its imports' signatures
// as import types; `check_file` runs Full inference for open files only.
// Both demand other files' signatures recursively through salsa, so an edit
// to any file in the import graph invalidates exactly the dependents whose
// inputs changed, and `Signature` equality cuts off propagation when an
// edit leaves a file's exported type unchanged.
//
// Cycles (A imports B imports A) are solved by salsa's fixpoint iteration:
// the first round sees the back edge as `FileSig::Cycle` / `TypeExports::Cycle`
// (⊤ / no exports), and rounds repeat until every signature in the cycle is
// unchanged, so each file sees the others' real types. A cycle that doesn't
// converge within `MAX_CYCLE_ROUNDS` (types that grow every round, like
// `{ b = import ./b.nix; }` ↔ `{ a = import ./a.nix; }`) falls back to ⊤.
// As in the coordinator, value-import cycles are silent; a doc-comment type
// import whose inference leads back to the checked file reports E016.

use std::path::Path;
use std::sync::{Arc, Weak};

use comment_parser::ParsedTy;
use lang_check::coordinator::TypeImportResolution;
use lang_check::imports::{
    import_errors_to_diagnostics, resolve_import_types_with, scan_type_import_anchors,
    scan_typeof_import_paths, ImportError, ImportErrorKind, ImportLookup, ImportResolution,
};
use lang_check::{CheckResult, InferOutcome, InferenceInputs, InferenceMode};
use lang_ty::stack::with_stack;
use lang_ty::Signature;
use parking_lot::Mutex;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use smol_str::SmolStr;

use super::inputs::{Config, SourceFile};
use super::source::{
    base_dir, context_args, file_exists, imports, module_data, type_import_path, with_module,
    ModuleData,
};
use super::Db;

/// A file's exported type, as seen by importers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FileSig {
    /// Not on disk.
    Missing,
    /// An import cycle's first round, or one that didn't converge;
    /// importers see ⊤.
    Cycle,
    /// Inference produced no root type.
    Untyped,
    Typed(Signature),
}

/// Fixpoint rounds before a cycle falls back to ⊤. Cycles whose types don't
/// grow converge in two or three.
const MAX_CYCLE_ROUNDS: u32 = 4;

#[salsa::tracked(returns(ref), cycle_initial = sig_initial, cycle_fn = sig_recover)]
pub fn file_signature(db: &dyn Db, file: SourceFile) -> FileSig {
    if !file_exists(db, file) {
        return FileSig::Missing;
    }

    // An open file's full check has its signature too.
    if file.open(db) {
        let entry = module_data(db, file).module.entry_expr;
        return match check_file(db, file).get() {
            Some(result) => sig_of_result(&result, entry),
            None => FileSig::Untyped,
        };
    }

    // Importing nixpkgs reaches ~16k files: their syntax must not stay
    // memoized. For open files, reusing the memo keeps whitespace edits from
    // re-running the signature.
    let inputs = with_module(db, file, |data| {
        inference_inputs(db, file, data, InferenceMode::SignatureOnly)
    });
    let result = infer(db, file, &inputs);
    sig_of_result(&result, inputs.module.entry_expr)
}

fn sig_of_result(result: &CheckResult, entry: lang_ast::ExprId) -> FileSig {
    match lang_check::extract_file_signature(result, entry) {
        Some(sig) => FileSig::Typed(Signature::new(&sig.root_ty)),
        None => FileSig::Untyped,
    }
}

fn sig_initial(
    _db: &dyn Db,
    _id: salsa::Id,
    _last: Option<&FileSig>,
    _file: SourceFile,
) -> FileSig {
    FileSig::Cycle
}

fn sig_recover(
    _db: &dyn Db,
    cycle: &salsa::Cycle,
    _last: &FileSig,
    value: FileSig,
    _file: SourceFile,
) -> FileSig {
    if cycle.iteration() < MAX_CYCLE_ROUNDS {
        return value;
    }
    FileSig::Cycle
}

/// Type aliases a file exports (`type T = ...;` doc comments), with
/// `typeof name` resolved by partial inference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExports {
    /// A cycle's first round through `typeof` exports, or one that didn't
    /// converge; importers see none.
    Cycle,
    Exports(Arc<HashMap<SmolStr, ParsedTy>>),
}

#[salsa::tracked(returns(ref), cycle_initial = exports_initial, cycle_fn = exports_recover)]
pub fn type_exports(db: &dyn Db, file: SourceFile) -> TypeExports {
    if !file_exists(db, file) {
        return TypeExports::Exports(Arc::default());
    }

    // Type-import targets are mostly closed: lower them without memoizing.
    with_module(db, file, |data| exports_of(db, file, data))
}

fn exports_of(db: &dyn Db, file: SourceFile, data: &ModuleData) -> TypeExports {
    let raw = lang_check::extract_type_exports(&data.module);
    let typeof_targets = lang_check::find_typeof_targets(&raw);
    if typeof_targets.is_empty() {
        return TypeExports::Exports(Arc::new(raw));
    }

    // Partial inference up to the last group defining a `typeof` target.
    // Mirrors the coordinator: value imports only, no type imports.
    let max_group = typeof_targets
        .iter()
        .filter_map(|name| {
            lang_check::find_scc_group_for_name(&data.module, &data.grouped_defs, name)
        })
        .max()
        .unwrap_or(0);
    let mut inputs = base_inputs(db, file, data, InferenceMode::Full);
    inputs.import_types = value_imports(db, file, data).types;
    inputs.file_base_dir = None;

    let partial = lang_check::run_partial_inference(&inputs, max_group, &typeof_targets);
    rerun_if_bailed(db, partial.outcome);
    TypeExports::Exports(Arc::new(lang_check::resolve_export_typeof(
        &raw,
        &partial.binding_types,
    )))
}

fn exports_initial(
    _db: &dyn Db,
    _id: salsa::Id,
    _last: Option<&TypeExports>,
    _file: SourceFile,
) -> TypeExports {
    TypeExports::Cycle
}

fn exports_recover(
    _db: &dyn Db,
    cycle: &salsa::Cycle,
    _last: &TypeExports,
    value: TypeExports,
    _file: SourceFile,
) -> TypeExports {
    if cycle.iteration() < MAX_CYCLE_ROUNDS {
        return value;
    }
    TypeExports::Cycle
}

/// Shared handle to a full check result. The memo holds the handle; closing
/// a file empties it so the result is freed without waiting for salsa to
/// re-execute or evict the memo.
#[derive(Clone, Default)]
pub struct CheckSlot(Arc<Mutex<Option<Arc<CheckResult>>>>);

impl CheckSlot {
    pub fn get(&self) -> Option<Arc<CheckResult>> {
        self.0.lock().clone()
    }

    pub fn clear(&self) {
        self.0.lock().take();
    }

    pub fn is_live(&self) -> bool {
        self.0.lock().is_some()
    }

    pub(crate) fn downgrade(&self) -> WeakCheckSlot {
        WeakCheckSlot(Arc::downgrade(&self.0))
    }

    fn filled(result: CheckResult) -> Self {
        Self(Arc::new(Mutex::new(Some(Arc::new(result)))))
    }
}

pub(crate) struct WeakCheckSlot(Weak<Mutex<Option<Arc<CheckResult>>>>);

impl WeakCheckSlot {
    pub(crate) fn upgrade(&self) -> Option<CheckSlot> {
        self.0.upgrade().map(CheckSlot)
    }
}

/// Full check of `file`; an empty slot for closed files.
///
/// Asks for the signature first: an open file's signature comes from its
/// check, so an import cycle through `file` then re-enters `file_signature`,
/// which recovers from cycles, never `check_file`, which can't.
pub fn full_check(db: &dyn Db, file: SourceFile) -> CheckSlot {
    if file.open(db) {
        let _ = file_signature(db, file);
    }
    check_file(db, file)
}

/// Full inference for an open file. Closed files (import targets) get an
/// empty slot: importers only ever need `file_signature`. At most 16 results
/// stay memoized (keep in step with `MAX_COMPLETE_CHECKS`). Reached only
/// through `file_signature` (see `full_check`).
#[salsa::tracked(returns(clone), no_eq, lru = 16)]
fn check_file(db: &dyn Db, file: SourceFile) -> CheckSlot {
    // Reading `open` also makes a reopen re-execute after `close` emptied
    // the slot.
    if !file.open(db) || !file_exists(db, file) {
        return CheckSlot::default();
    }

    let inputs = inference_inputs(db, file, module_data(db, file), InferenceMode::Full);
    let slot = CheckSlot::filled(infer(db, file, &inputs));
    db.note_check(file, &slot);
    slot
}

/// Runs inference of `file`. Tests record each run.
fn infer(db: &dyn Db, file: SourceFile, inputs: &InferenceInputs) -> CheckResult {
    #[cfg(test)]
    inference_log::record(file.path(db), inputs.mode);
    #[cfg(not(test))]
    let _ = file;
    #[cfg(feature = "test_support")]
    db.hold_if_gated(file);

    let result = lang_check::run_inference(inputs);
    rerun_if_bailed(db, result.outcome);
    result
}

/// A bail-out depends on process memory, which salsa doesn't track: rerun
/// the query in the next revision rather than keep the partial result.
fn rerun_if_bailed(db: &dyn Db, outcome: InferOutcome) {
    if outcome == InferOutcome::BailedOut {
        db.report_untracked_read();
    }
}

/// Inference runs on this thread, for tests.
#[cfg(test)]
pub(crate) mod inference_log {
    use std::cell::RefCell;
    use std::path::{Path, PathBuf};

    use lang_check::InferenceMode;

    thread_local! {
        static RUNS: RefCell<Vec<(PathBuf, InferenceMode)>> = const { RefCell::new(Vec::new()) };
    }

    pub(super) fn record(path: &Path, mode: InferenceMode) {
        RUNS.with(|runs| runs.borrow_mut().push((path.to_path_buf(), mode)));
    }

    /// Runs since the last call.
    pub(crate) fn take() -> Vec<(PathBuf, InferenceMode)> {
        RUNS.with(|runs| std::mem::take(&mut *runs.borrow_mut()))
    }
}

/// Inputs for inference of `file`, with value and type imports resolved
/// through other files' queries.
fn inference_inputs(
    db: &dyn Db,
    file: SourceFile,
    data: &ModuleData,
    mode: InferenceMode,
) -> InferenceInputs {
    let mut inputs = base_inputs(db, file, data, mode);

    let imports = value_imports(db, file, data);
    let mut import_diagnostics = import_errors_to_diagnostics(&imports.errors);
    // Only the full check's diagnostics reach the user; and asking whether
    // `file` is in a cycle from inside its own signature would recurse.
    let report = match mode {
        InferenceMode::Full => CycleReport::Report,
        InferenceMode::SignatureOnly => CycleReport::Ignore,
    };
    let type_imports = type_imports(db, file, data, report);
    import_diagnostics.extend(import_errors_to_diagnostics(&type_imports.errors));

    inputs.import_types = imports.types;
    inputs.import_diagnostics = import_diagnostics;
    inputs.imported_type_exports = type_imports.imported_type_exports;
    inputs.typeof_import_types = type_imports.typeof_import_types;
    inputs
}

/// Inputs without any import information.
fn base_inputs(
    db: &dyn Db,
    file: SourceFile,
    data: &ModuleData,
    mode: InferenceMode,
) -> InferenceInputs {
    InferenceInputs {
        module: Arc::clone(&data.module),
        module_indices: Arc::clone(&data.indices),
        name_res: Arc::clone(&data.name_res),
        grouped_defs: Arc::clone(&data.grouped_defs),
        registry: Config::get(db).registry(db),
        import_types: HashMap::default(),
        import_diagnostics: Vec::new(),
        context_args: Arc::clone(&context_args(db, file).0),
        rss_limit_mb: db.rss_limit_mb(),
        cancel_check: Some(db.cancel_check()),
        file_path: Some(file.path(db).clone()),
        imported_type_exports: HashMap::default(),
        typeof_import_types: HashMap::default(),
        file_base_dir: Some(base_dir(db, file)),
        mode,
    }
}

/// Value imports typed by their targets' signatures. A self-import is ⊤:
/// its type would grow every fixpoint round (`override = args: import
/// ./self.nix args`) without ever converging.
fn value_imports(db: &dyn Db, file: SourceFile, data: &ModuleData) -> ImportResolution {
    let registry = Config::get(db).registry(db);
    let own_path = file.path(db);
    resolve_import_types_with(
        &data.module,
        &data.name_res,
        &base_dir(db, file),
        |path| {
            if path == own_path {
                return ImportLookup::Untyped;
            }
            match signature_of(db, path) {
                FileSig::Typed(sig) => ImportLookup::Found(sig.ty().clone()),
                FileSig::Missing => ImportLookup::Missing,
                FileSig::Cycle | FileSig::Untyped => ImportLookup::Untyped,
            }
        },
        Some(&registry),
    )
}

/// Signature of the file at `path`. Grows the stack: the query recursion is
/// as deep as the import chain.
fn signature_of<'db>(db: &'db dyn Db, path: &Path) -> &'db FileSig {
    let target = db.file(path);
    with_stack(|| file_signature(db, target))
}

/// Whether type-import cycles become E016 diagnostics.
#[derive(Clone, Copy)]
enum CycleReport {
    Report,
    Ignore,
}

/// Cross-file type references in doc comments: `import("x").T` (needs x's
/// exports) and `typeof import("x")` (needs x's signature).
fn type_imports(
    db: &dyn Db,
    file: SourceFile,
    data: &ModuleData,
    report: CycleReport,
) -> TypeImportResolution {
    let dir = base_dir(db, file);
    let anchors = scan_type_import_anchors(&data.module, &data.indices.binding_expr);
    let typeof_paths = scan_typeof_import_paths(&data.module);
    let mut res = TypeImportResolution::default();

    for (path_str, at_expr) in anchors {
        let canonical = type_import_path(&dir, &path_str);
        let target = db.file(&canonical);
        let needs_signature = typeof_paths.contains(&path_str);

        if let TypeExports::Exports(exports) = with_stack(|| type_exports(db, target)) {
            if !exports.is_empty() {
                res.imported_type_exports
                    .insert(canonical.clone(), Arc::clone(exports));
            }
        }

        if needs_signature {
            if let FileSig::Typed(sig) = signature_of(db, &canonical) {
                res.typeof_import_types
                    .insert(canonical.clone(), sig.ty().clone());
            }
        }

        let need = match needs_signature {
            true => Need::Signature,
            false => Need::Exports,
        };
        if matches!(report, CycleReport::Report) && leads_back(db, target, need, file) {
            res.errors.push(ImportError {
                kind: ImportErrorKind::CyclicTypeImport(canonical),
                at_expr,
            });
        }
    }
    res
}

/// What an importer needs of a file: the queries that make up the import
/// graph.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Need {
    Signature,
    Exports,
}

/// Whether computing `need` of `start` depends on `file`'s own signature or
/// exports. Mirrors the queries' dependencies on the memoized import edges.
fn leads_back(db: &dyn Db, start: SourceFile, need: Need, file: SourceFile) -> bool {
    let mut seen = HashSet::default();
    let mut stack = vec![(start, need)];

    while let Some((current, need)) = stack.pop() {
        if current == file {
            return true;
        }
        if !seen.insert((current, need)) {
            continue;
        }

        let edges = imports(db, current);
        if need == Need::Exports && !edges.exports_infer {
            continue;
        }
        stack.extend(edges.paths.iter().map(|p| (db.file(p), Need::Signature)));
        if need == Need::Exports {
            continue;
        }

        for import in &edges.type_imports {
            let target = db.file(&import.path);
            stack.push((target, Need::Exports));
            if import.needs_signature {
                stack.push((target, Need::Signature));
            }
        }
    }
    false
}
