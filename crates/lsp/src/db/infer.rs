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
// Cycles (A imports B imports A) are broken by salsa's immediate fallback:
// every query in the cycle yields `FileSig::Cycle` / `TypeExports::Cycle`,
// which importers treat as ⊤. The fallback applies to all participants, so
// the result doesn't depend on which file was checked first. As in the
// coordinator, value-import cycles are silent; a doc-comment type import
// whose cycle leads back to the checked file reports E016.

use std::path::Path;
use std::sync::{Arc, Weak};

use comment_parser::ParsedTy;
use lang_check::coordinator::TypeImportResolution;
use lang_check::imports::{
    import_errors_to_diagnostics, resolve_import_types_with, scan_type_import_anchors,
    scan_typeof_import_paths, ImportError, ImportErrorKind, ImportLookup, ImportResolution,
};
use lang_check::{CheckResult, InferenceInputs, InferenceMode};
use lang_ty::stack::with_stack;
use lang_ty::Signature;
use parking_lot::Mutex;
use rustc_hash::FxHashMap as HashMap;
use smol_str::SmolStr;

use super::inputs::{Config, SourceFile};
use super::source::{
    base_dir, context_args, file_exists, lower_untracked, module_data, ModuleData,
};
use super::Db;

/// A file's exported type, as seen by importers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FileSig {
    /// Not on disk.
    Missing,
    /// Part of an import cycle; importers see ⊤.
    Cycle,
    /// Inference produced no root type.
    Untyped,
    Typed(Signature),
}

#[salsa::tracked(returns(ref), cycle_result = sig_cycle)]
pub fn file_signature(db: &dyn Db, file: SourceFile) -> FileSig {
    if !file_exists(db, file) {
        return FileSig::Missing;
    }

    // Closed files are lowered without memoizing: importing nixpkgs reaches
    // ~16k files, whose syntax would otherwise stay resident. Open files are
    // memoized anyway, and reusing that keeps whitespace edits from re-running
    // the signature.
    let lowered;
    let data = if file.open(db) {
        module_data(db, file).as_ref()
    } else {
        lowered = lower_untracked(&file.text(db).unwrap_or_default());
        &lowered
    };

    let inputs = inference_inputs(db, file, data, InferenceMode::SignatureOnly);
    let result = lang_check::run_inference(&inputs);
    match lang_check::extract_file_signature(&result, inputs.module.entry_expr) {
        Some(sig) => FileSig::Typed(Signature::new(&sig.root_ty)),
        None => FileSig::Untyped,
    }
}

fn sig_cycle(_db: &dyn Db, _id: salsa::Id, _file: SourceFile) -> FileSig {
    FileSig::Cycle
}

/// Type aliases a file exports (`type T = ...;` doc comments), with
/// `typeof name` resolved by partial inference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypeExports {
    /// Part of a cycle through `typeof` exports; importers see none.
    Cycle,
    Exports(Arc<HashMap<SmolStr, ParsedTy>>),
}

#[salsa::tracked(returns(ref), cycle_result = exports_cycle)]
pub fn type_exports(db: &dyn Db, file: SourceFile) -> TypeExports {
    if !file_exists(db, file) {
        return TypeExports::Exports(Arc::default());
    }

    let data = module_data(db, file);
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

    let binding_types = lang_check::run_partial_inference(&inputs, max_group, &typeof_targets);
    TypeExports::Exports(Arc::new(lang_check::resolve_export_typeof(
        &raw,
        &binding_types,
    )))
}

fn exports_cycle(_db: &dyn Db, _id: salsa::Id, _file: SourceFile) -> TypeExports {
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

/// Full inference for an open file. Closed files (import targets) get an
/// empty slot: importers only ever need `file_signature`. At most 16 results
/// stay memoized.
#[salsa::tracked(returns(clone), no_eq, lru = 16)]
pub fn check_file(db: &dyn Db, file: SourceFile) -> CheckSlot {
    // Reading `open` also makes a reopen re-execute after `close` emptied
    // the slot.
    if !file.open(db) || !file_exists(db, file) {
        return CheckSlot::default();
    }

    let inputs = inference_inputs(db, file, module_data(db, file), InferenceMode::Full);
    let slot = CheckSlot::filled(lang_check::run_inference(&inputs));
    db.note_check(file, &slot);
    slot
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
        module: (*data.module).clone(),
        module_indices: (*data.indices).clone(),
        name_res: (*data.name_res).clone(),
        grouped_defs: data.grouped_defs.clone(),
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

/// Value imports typed by their targets' signatures.
fn value_imports(db: &dyn Db, file: SourceFile, data: &ModuleData) -> ImportResolution {
    let registry = Config::get(db).registry(db);
    resolve_import_types_with(
        &data.module,
        &data.name_res,
        &base_dir(db, file),
        |path| match signature_of(db, path) {
            FileSig::Typed(sig) => ImportLookup::Found(sig.ty().clone()),
            FileSig::Missing => ImportLookup::Missing,
            FileSig::Cycle | FileSig::Untyped => ImportLookup::Untyped,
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
        let resolved = dir.join(&path_str);
        let canonical = resolved.canonicalize().unwrap_or(resolved);
        let target = db.file(&canonical);
        let mut cyclic = false;

        match with_stack(|| type_exports(db, target)) {
            TypeExports::Cycle => cyclic = true,
            TypeExports::Exports(exports) if !exports.is_empty() => {
                res.imported_type_exports
                    .insert(canonical.clone(), (**exports).clone());
            }
            TypeExports::Exports(_) => {}
        }

        if typeof_paths.contains(&path_str) {
            match signature_of(db, &canonical) {
                FileSig::Typed(sig) => {
                    res.typeof_import_types
                        .insert(canonical.clone(), sig.ty().clone());
                }
                FileSig::Cycle => cyclic = true,
                FileSig::Missing | FileSig::Untyped => {}
            }
        }

        if cyclic && matches!(report, CycleReport::Report) && in_cycle(db, file) {
            res.errors.push(ImportError {
                kind: ImportErrorKind::CyclicTypeImport(canonical),
                at_expr,
            });
        }
    }
    res
}

/// Whether `file` itself is part of an import cycle. A cycle reached through
/// one of its type imports leads back to it exactly when its own signature
/// or type exports fell back. Only asked for cyclic targets, so the extra
/// signature inference is rare.
fn in_cycle(db: &dyn Db, file: SourceFile) -> bool {
    matches!(file_signature(db, file), FileSig::Cycle)
        || matches!(type_exports(db, file), TypeExports::Cycle)
}
