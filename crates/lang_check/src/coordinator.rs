// ==============================================================================
// InferenceCoordinator: demand-driven cross-file type inference
// ==============================================================================
//
// Manages a concurrent cache of inferred file signatures (root types) and
// provides demand-driven inference: when file A imports file B, B is inferred
// first and A gets B's real type instead of ⊤.
//
// Two modes of operation:
//   - Active: `demand_file()` recursively infers a file and its transitive
//     imports. Used by the CLI for batch checking and by the LSP for resolving
//     unanalyzed dependencies.
//   - Passive: `set_signature()` / `get_signature()` for the LSP's event-driven
//     analysis loop, where files are analyzed one at a time and results cached.
//
// The coordinator does NOT own syntax data. Syntax extraction is
// delegated to a `SyntaxProvider` trait, which the CLI and LSP implement
// differently (pre-extracted HashMap vs on-demand parsing).

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use dashmap::DashMap;
use parking_lot::{Condvar, Mutex};
use rayon::prelude::*;

use crate::imports::{
    import_errors_to_diagnostics, resolve_import_types, ImportError, ImportErrorKind,
};
use crate::{
    run_inference, CheckResult, FileSignature, InferOutcome, InferenceInputs, SyntaxBundle,
};
use lang_ty::OwnedTy;

// ==============================================================================
// SyntaxProvider trait
// ==============================================================================

/// Provides syntax-phase data for a file. The coordinator calls this to get
/// the prerequisites for inference. Implementations handle file I/O,
/// file I/O, and context resolution.
///
/// Must be `Send + Sync` because demand-driven inference may run on rayon
/// threads concurrently.
pub trait SyntaxProvider: Send + Sync {
    /// Extract all syntax data needed for inference from a file path.
    /// Returns `None` if the file cannot be read or parsed.
    fn syntax_for_file(&self, path: &Path) -> Option<SyntaxBundle>;
}

// ==============================================================================
// FileSlot: concurrent computation tracking
// ==============================================================================

/// State of a file in the coordinator cache. Tracks whether inference is
/// in-progress (so other threads can wait) or complete.
enum FileSlot {
    /// Inference is in-progress on some thread. Other threads wait on the
    /// condvar and reuse the result when it's ready.
    Computing {
        /// Signaled when inference completes and the slot transitions to Ready.
        notify: Arc<(Mutex<bool>, Condvar)>,
    },
    /// Inference completed. The signature is `None` if inference failed or
    /// the file has no meaningful root type.
    Ready(Option<FileSignature>),
}

// ==============================================================================
// CoordinatedResult
// ==============================================================================

/// Result of a demand-driven inference for a single file.
pub struct CoordinatedResult {
    pub check_result: CheckResult,
    pub signature: Option<FileSignature>,
    /// Import paths discovered during scanning (for dependency tracking).
    pub import_paths: Vec<PathBuf>,
}

// ==============================================================================
// InferenceCoordinator
// ==============================================================================

pub struct InferenceCoordinator {
    /// Concurrent cache of file inference state.
    cache: DashMap<PathBuf, FileSlot>,

    /// Concurrent cache of resolved type exports per file.
    type_export_cache: DashMap<PathBuf, TypeExportSlot>,

    /// Reverse dependency index: imported file → set of importers.
    /// Used for invalidation cascading.
    reverse_deps: Mutex<HashMap<PathBuf, HashSet<PathBuf>>>,

    /// Forward dependency index: importer → list of imported files.
    /// Used for O(old_import_count) cleanup when deps change.
    forward_deps: Mutex<HashMap<PathBuf, Vec<PathBuf>>>,

    /// RSS limit (MB) for demand-driven inference. `None` disables it.
    rss_limit_mb: Option<f64>,
}

/// State of a file's type exports in the coordinator cache.
enum TypeExportSlot {
    /// Type export resolution in-progress — other threads wait on condvar.
    Computing { notify: Arc<(Mutex<bool>, Condvar)> },
    /// Type exports resolved.
    Ready(HashMap<smol_str::SmolStr, comment_parser::ParsedTy>),
}

// Thread-local set of files currently being inferred on this thread.
// Used to detect import cycles (A imports B imports A) and break them
// by returning ⊤ for the back-edge.
thread_local! {
    static IN_PROGRESS: RefCell<HashSet<PathBuf>> = RefCell::new(HashSet::default());
    /// Files whose type exports are being resolved via partial inference on
    /// this thread. Re-entry would wait on our own `Computing` slot forever.
    static TYPE_EXPORTS_IN_PROGRESS: RefCell<HashSet<PathBuf>> = RefCell::new(HashSet::default());
    /// Files whose in-progress work was re-entered from a dependency on this
    /// thread. Consumed by `resolve_type_imports` of that file to report the
    /// cycle where the user can see it.
    static CYCLE_HITS: RefCell<HashSet<PathBuf>> = RefCell::new(HashSet::default());
}

fn note_cycle_hit(path: &Path) {
    CYCLE_HITS.with(|s| s.borrow_mut().insert(path.to_path_buf()));
}

fn take_cycle_hit(path: &Path) -> bool {
    CYCLE_HITS.with(|s| s.borrow_mut().remove(path))
}

/// How `resolve_type_imports` obtains the root type for `typeof import(...)`.
#[derive(Clone, Copy, Debug)]
pub enum TypeofLookup {
    /// Infer the file on demand if it is not cached.
    Demand,
    /// Use the coordinator cache only.
    CacheOnly,
}

/// Resolved cross-file type references for one file.
#[derive(Default)]
pub struct TypeImportResolution {
    pub imported_type_exports:
        HashMap<PathBuf, HashMap<smol_str::SmolStr, comment_parser::ParsedTy>>,
    pub typeof_import_types: HashMap<PathBuf, OwnedTy>,
    /// Cyclic type imports, one per offending path.
    pub errors: Vec<ImportError>,
}

impl InferenceCoordinator {
    pub fn new() -> Self {
        Self::with_rss_limit(None)
    }

    /// Coordinator whose demand-driven inferences bail out once process RSS
    /// exceeds `rss_limit_mb`.
    pub fn with_rss_limit(rss_limit_mb: Option<f64>) -> Self {
        Self {
            cache: DashMap::new(),
            type_export_cache: DashMap::new(),
            reverse_deps: Mutex::new(HashMap::default()),
            forward_deps: Mutex::new(HashMap::default()),
            rss_limit_mb,
        }
    }

    /// Build a cache-hit result: no inference was run, just returning the
    /// previously computed signature.
    fn cached_result(sig: &Option<FileSignature>) -> CoordinatedResult {
        CoordinatedResult {
            check_result: CheckResult {
                inference: None,
                diagnostics: vec![],
                outcome: InferOutcome::Complete,
            },
            signature: sig.clone(),
            import_paths: vec![],
        }
    }

    // =========================================================================
    // Active mode: demand-driven inference
    // =========================================================================

    /// Infer a file and all its transitive imports on demand.
    ///
    /// If the file is already cached, returns the cached signature immediately.
    /// If another thread is computing the same file, blocks and waits for the
    /// result. Import cycles on the same thread are detected and broken with ⊤.
    ///
    /// **Blocking behavior:** When waiting for another thread, this blocks the
    /// current rayon worker on a Condvar. Deep import chains (A→B→C→D→...)
    /// serialize inference for those files, and each blocked worker is
    /// unavailable for other rayon work items. The thread pool must be larger
    /// than the maximum import chain depth to avoid starvation. In batch mode
    /// this is mitigated by the typically flat structure of most Nix projects.
    pub fn demand_file(
        &self,
        path: &Path,
        syntax_provider: &dyn SyntaxProvider,
    ) -> Option<CoordinatedResult> {
        // Fast path: already computed.
        if let Some(entry) = self.cache.get(path) {
            if let FileSlot::Ready(ref sig) = *entry {
                return Some(Self::cached_result(sig));
            }
        }

        // Cycle detection: if this thread is already inferring this file,
        // we have an import cycle. Return None (maps to ⊤ in the importer).
        let is_cycle = IN_PROGRESS.with(|s| !s.borrow_mut().insert(path.to_path_buf()));
        if is_cycle {
            note_cycle_hit(path);
            return None;
        }

        // Try to claim this file for computation. If another thread is
        // already computing it, wait for the result.
        let notify = Arc::new((Mutex::new(false), Condvar::new()));
        let should_compute = {
            let entry =
                self.cache
                    .entry(path.to_path_buf())
                    .or_insert_with(|| FileSlot::Computing {
                        notify: Arc::clone(&notify),
                    });

            match &*entry {
                FileSlot::Ready(sig) => {
                    // Another thread finished between our check and entry.
                    let result = Self::cached_result(sig);
                    IN_PROGRESS.with(|s| s.borrow_mut().remove(path));
                    return Some(result);
                }
                FileSlot::Computing {
                    notify: existing_notify,
                } => {
                    // Check if this is our own notify (we just inserted it)
                    // or another thread's.
                    if Arc::ptr_eq(existing_notify, &notify) {
                        // We inserted it — we should compute.
                        true
                    } else {
                        // Another thread is computing. Wait on their notify.
                        let their_notify = Arc::clone(existing_notify);
                        drop(entry);
                        let (lock, cvar) = &*their_notify;
                        let mut done = lock.lock();
                        while !*done {
                            cvar.wait(&mut done);
                        }
                        // Now the result should be in the cache.
                        IN_PROGRESS.with(|s| s.borrow_mut().remove(path));
                        if let Some(entry) = self.cache.get(path) {
                            if let FileSlot::Ready(ref sig) = *entry {
                                return Some(Self::cached_result(sig));
                            }
                        }
                        return None;
                    }
                }
            }
        };

        if !should_compute {
            IN_PROGRESS.with(|s| s.borrow_mut().remove(path));
            return None;
        }

        // Actually compute: extract syntax, resolve imports, run inference.
        let result = self.compute_file(path, syntax_provider);

        // Store result and notify waiters.
        // Only cache successful results — failed files (provider returned None)
        // should not be cached permanently, since the file may become available
        // later (e.g. created on disk, or temporarily unreadable).
        match &result {
            Some(r) => {
                self.cache
                    .insert(path.to_path_buf(), FileSlot::Ready(r.signature.clone()));
            }
            None => {
                self.cache.remove(path);
            }
        }
        let (lock, cvar) = &*notify;
        *lock.lock() = true;
        cvar.notify_all();

        IN_PROGRESS.with(|s| s.borrow_mut().remove(path));
        result
    }

    /// Batch inference: infer all files in parallel with demand-driven import
    /// resolution. Returns results in the same order as the input files.
    pub fn demand_batch(
        &self,
        files: &[PathBuf],
        syntax_provider: &dyn SyntaxProvider,
    ) -> Vec<(PathBuf, Option<CoordinatedResult>)> {
        files
            .par_iter()
            .map(|path| {
                let result = self.demand_file(path, syntax_provider);
                (path.clone(), result)
            })
            .collect()
    }

    // =========================================================================
    // Type export resolution
    // =========================================================================

    /// Demand resolved type exports for a file. Returns the fully resolved
    /// exports where `TypeOf(name)` has been substituted with the actual
    /// inferred type via partial inference. Results are cached.
    pub fn demand_type_exports(
        &self,
        path: &Path,
        syntax_provider: &dyn SyntaxProvider,
    ) -> Option<HashMap<smol_str::SmolStr, comment_parser::ParsedTy>> {
        // 0. Re-entry from our own partial inference (this file's typeof
        // export value-imports a file whose annotations import this file's
        // types). Waiting on the Computing slot below would deadlock.
        let is_cycle = TYPE_EXPORTS_IN_PROGRESS.with(|s| s.borrow().contains(path));
        if is_cycle {
            note_cycle_hit(path);
            return None;
        }

        // 1. Check cache
        if let Some(entry) = self.type_export_cache.get(path) {
            match &*entry {
                TypeExportSlot::Ready(exports) => return Some(exports.clone()),
                TypeExportSlot::Computing { notify } => {
                    let notify = notify.clone();
                    drop(entry);
                    let (lock, cvar) = &*notify;
                    let mut done = lock.lock();
                    while !*done {
                        cvar.wait(&mut done);
                    }
                    drop(done);
                    return self.type_export_cache.get(path).and_then(|e| match &*e {
                        TypeExportSlot::Ready(exports) => Some(exports.clone()),
                        _ => None,
                    });
                }
            }
        }

        // 2. Parse file, extract raw type exports
        let bundle = syntax_provider.syntax_for_file(path)?;
        let raw_exports = crate::extract_type_exports(&bundle.module);

        if raw_exports.is_empty() {
            self.type_export_cache.insert(
                path.to_path_buf(),
                TypeExportSlot::Ready(HashMap::default()),
            );
            return Some(HashMap::default());
        }

        // 3. Check if any exports contain typeof
        let typeof_targets = crate::find_typeof_targets(&raw_exports);

        if typeof_targets.is_empty() {
            // Pure parse-level types — no inference needed
            self.type_export_cache.insert(
                path.to_path_buf(),
                TypeExportSlot::Ready(raw_exports.clone()),
            );
            return Some(raw_exports);
        }

        // 4. Partial inference needed — claim the Computing slot
        let notify = Arc::new((Mutex::new(false), Condvar::new()));
        self.type_export_cache.insert(
            path.to_path_buf(),
            TypeExportSlot::Computing {
                notify: notify.clone(),
            },
        );
        TYPE_EXPORTS_IN_PROGRESS.with(|s| s.borrow_mut().insert(path.to_path_buf()));

        // Find max SCC group index needed
        let max_group = typeof_targets
            .iter()
            .filter_map(|name| {
                crate::find_scc_group_for_name(&bundle.module, &bundle.grouped_defs, name)
            })
            .max()
            .unwrap_or(0);

        // Resolve value-level imports for the partial inference
        let base_dir = path.parent().unwrap_or(Path::new("/"));
        let import_resolution = resolve_import_types(
            &bundle.module,
            &bundle.name_res,
            base_dir,
            |dep_path| {
                if let Some(sig) = self.get_signature(dep_path) {
                    return Some(sig);
                }
                let dep_result = self.demand_file(dep_path, syntax_provider)?;
                dep_result.signature.map(|s| s.root_ty)
            },
            Some(&bundle.registry),
        );

        let inputs = InferenceInputs {
            module: bundle.module,
            module_indices: bundle.module_indices,
            name_res: bundle.name_res,
            grouped_defs: bundle.grouped_defs,
            registry: bundle.registry,
            import_types: import_resolution.types,
            import_diagnostics: vec![],
            context_args: bundle.context_args,
            rss_limit_mb: self.rss_limit_mb,
            cancel_check: None,
            file_path: Some(path.to_path_buf()),
            imported_type_exports: HashMap::default(),
            typeof_import_types: HashMap::default(),
            file_base_dir: None,
            mode: crate::InferenceMode::Full,
        };

        let binding_types = crate::run_partial_inference(&inputs, max_group, &typeof_targets);
        TYPE_EXPORTS_IN_PROGRESS.with(|s| s.borrow_mut().remove(path));

        // 5. Resolve typeof references in exports
        let resolved_exports = crate::resolve_export_typeof(&raw_exports, &binding_types);

        // Signal completion
        let (lock, cvar) = &*notify;
        *lock.lock() = true;
        cvar.notify_all();
        self.type_export_cache.insert(
            path.to_path_buf(),
            TypeExportSlot::Ready(resolved_exports.clone()),
        );

        Some(resolved_exports)
    }

    /// Resolve the cross-file type references (`import("x").T`,
    /// `typeof import("x")`) in `module`'s doc comments.
    ///
    /// `path` is marked in progress for the duration so that a dependency
    /// whose inference leads back here is reported as a cycle in `errors`
    /// rather than silently degrading in the dependency (whose diagnostics
    /// the user never sees).
    pub fn resolve_type_imports(
        &self,
        path: &Path,
        module: &lang_ast::Module,
        binding_exprs: &HashMap<lang_ast::NameId, lang_ast::ExprId>,
        syntax_provider: Option<&dyn SyntaxProvider>,
        typeof_lookup: TypeofLookup,
    ) -> TypeImportResolution {
        let base_dir = path.parent().unwrap_or(Path::new("/"));
        let anchors = crate::imports::scan_type_import_anchors(module, binding_exprs);
        let mut res = TypeImportResolution::default();

        // compute_file already holds the entry; the LSP entry path does not.
        let inserted = IN_PROGRESS.with(|s| s.borrow_mut().insert(path.to_path_buf()));
        // Hits recorded during value-import resolution are not ours to report.
        take_cycle_hit(path);

        for (path_str, at_expr) in anchors {
            let resolved = base_dir.join(&path_str);
            let canonical = resolved.canonicalize().unwrap_or(resolved);

            if let Some(provider) = syntax_provider {
                if let Some(exports) = self.demand_type_exports(&canonical, provider) {
                    if !exports.is_empty() {
                        res.imported_type_exports.insert(canonical.clone(), exports);
                    }
                }
            }

            if let Some(sig) = self.get_signature(&canonical) {
                res.typeof_import_types.insert(canonical.clone(), sig);
            } else if let (TypeofLookup::Demand, Some(provider)) = (typeof_lookup, syntax_provider)
            {
                if let Some(dep) = self.demand_file(&canonical, provider) {
                    if let Some(sig) = dep.signature {
                        res.typeof_import_types
                            .insert(canonical.clone(), sig.root_ty);
                    }
                }
            }

            if take_cycle_hit(path) {
                res.errors.push(ImportError {
                    kind: ImportErrorKind::CyclicTypeImport(canonical),
                    at_expr,
                });
            }
        }

        if inserted {
            IN_PROGRESS.with(|s| s.borrow_mut().remove(path));
        }
        res
    }

    // =========================================================================
    // Active mode: file inference
    // =========================================================================

    /// The core computation: extract syntax, scan imports, demand dependencies,
    /// build InferenceInputs, run inference, extract signature.
    fn compute_file(
        &self,
        path: &Path,
        syntax_provider: &dyn SyntaxProvider,
    ) -> Option<CoordinatedResult> {
        let bundle = syntax_provider.syntax_for_file(path)?;

        let base_dir = path.parent().unwrap_or(Path::new("/"));

        // Scan for imports and demand each dependency's type from the cache.
        // Dependencies that aren't cached yet are inferred recursively.
        let import_resolution = resolve_import_types(
            &bundle.module,
            &bundle.name_res,
            base_dir,
            |dep_path| {
                // Try the cache first (fast path).
                if let Some(sig) = self.get_signature(dep_path) {
                    return Some(sig);
                }
                // Demand-driven: infer the dependency.
                let dep_result = self.demand_file(dep_path, syntax_provider)?;
                dep_result.signature.map(|s| s.root_ty)
            },
            Some(&bundle.registry),
        );

        let mut import_diagnostics = import_errors_to_diagnostics(&import_resolution.errors);

        // Use the resolved paths from import resolution (already computed during
        // scanning) instead of re-scanning the AST.
        let import_paths = import_resolution.resolved_paths;

        // Record dependencies for invalidation.
        self.record_deps(path, &import_paths);

        // Scan doc comments for cross-file type references and resolve them.
        let type_imports = self.resolve_type_imports(
            path,
            &bundle.module,
            &bundle.module_indices.binding_expr,
            Some(syntax_provider),
            TypeofLookup::Demand,
        );
        import_diagnostics.extend(import_errors_to_diagnostics(&type_imports.errors));
        let imported_type_exports = type_imports.imported_type_exports;
        let typeof_import_types = type_imports.typeof_import_types;

        // Build InferenceInputs and run inference.
        let inputs = InferenceInputs {
            module: bundle.module,
            module_indices: bundle.module_indices,
            name_res: bundle.name_res,
            grouped_defs: bundle.grouped_defs,
            registry: bundle.registry,
            import_types: import_resolution.types,
            import_diagnostics,
            context_args: bundle.context_args,
            rss_limit_mb: self.rss_limit_mb,
            cancel_check: None,
            file_path: Some(path.to_path_buf()),
            imported_type_exports,
            typeof_import_types,
            file_base_dir: Some(base_dir.to_path_buf()),
            mode: crate::InferenceMode::SignatureOnly,
        };

        let check_result = run_inference(&inputs);

        // Extract root type as the file's signature.
        let signature = crate::extract_file_signature(&check_result, inputs.module.entry_expr);

        Some(CoordinatedResult {
            check_result,
            signature,
            import_paths,
        })
    }

    // =========================================================================
    // Passive mode: cache read/write for LSP event-driven analysis
    // =========================================================================

    /// Get the cached root type for a file, if available.
    pub fn get_signature(&self, path: &Path) -> Option<OwnedTy> {
        self.cache.get(path).and_then(|entry| match &*entry {
            FileSlot::Ready(Some(sig)) => Some(sig.root_ty.clone()),
            _ => None,
        })
    }

    /// Store a file's signature in the cache (passive mode).
    /// Returns `true` if the signature changed (callers use this to decide
    /// whether to trigger dependent re-analysis).
    ///
    /// Uses structural equality (not identity) so that re-inferring a file
    /// with the same result doesn't trigger cascading re-analysis.
    pub fn set_signature(&self, path: &Path, sig: FileSignature) -> bool {
        let changed = self
            .cache
            .get(path)
            .map(|entry| match &*entry {
                FileSlot::Ready(Some(existing)) => !existing.root_ty.structurally_eq(&sig.root_ty),
                _ => true,
            })
            .unwrap_or(true);

        if changed {
            self.cache
                .insert(path.to_path_buf(), FileSlot::Ready(Some(sig)));
        }
        changed
    }

    /// Resolve import types for a module using the coordinator's cache.
    /// Used by the LSP's Phase B as a drop-in for `resolve_import_types_from_stubs`.
    pub fn resolve_imports(
        &self,
        module: &lang_ast::Module,
        name_res: &lang_ast::NameResolution,
        base_dir: &Path,
        registry: Option<&crate::aliases::TypeAliasRegistry>,
    ) -> crate::imports::ImportResolution {
        resolve_import_types(
            module,
            name_res,
            base_dir,
            |p| self.get_signature(p),
            registry,
        )
    }

    // =========================================================================
    // Dependency tracking & invalidation
    // =========================================================================

    /// Record the import dependencies for a file. Replaces any previous entries.
    pub fn record_deps(&self, importer: &Path, imported: &[PathBuf]) {
        let mut reverse = self.reverse_deps.lock();
        let mut forward = self.forward_deps.lock();

        // Remove old entries using the forward index.
        if let Some(old_deps) = forward.remove(importer) {
            for dep in &old_deps {
                if let Some(set) = reverse.get_mut(dep) {
                    set.remove(importer);
                }
            }
        }

        // Insert new entries.
        for dep in imported {
            reverse
                .entry(dep.clone())
                .or_default()
                .insert(importer.to_path_buf());
        }
        forward.insert(importer.to_path_buf(), imported.to_vec());
    }

    /// Invalidate a file and all its transitive dependents. Returns the list
    /// of paths that were evicted (excluding the root path itself).
    pub fn invalidate(&self, path: &Path) -> Vec<PathBuf> {
        let mut evicted = Vec::new();
        let mut visited = HashSet::default();
        // Snapshot reverse_deps once to avoid multiple lock acquisitions
        // during recursion and to prevent TOCTOU races with concurrent
        // cache modifications.
        let reverse_deps = self.reverse_deps.lock().clone();
        self.invalidate_inner(path, &reverse_deps, &mut visited, &mut evicted);
        evicted
    }

    fn invalidate_inner(
        &self,
        path: &Path,
        reverse_deps: &HashMap<PathBuf, HashSet<PathBuf>>,
        visited: &mut HashSet<PathBuf>,
        evicted: &mut Vec<PathBuf>,
    ) {
        if !visited.insert(path.to_path_buf()) {
            return;
        }
        self.cache.remove(path);
        self.type_export_cache.remove(path);
        if let Some(dependents) = reverse_deps.get(path) {
            for dep in dependents {
                evicted.push(dep.clone());
                self.invalidate_inner(dep, reverse_deps, visited, evicted);
            }
        }
    }

    /// Return the set of files that import the given path.
    pub fn get_dependents(&self, path: &Path) -> Vec<PathBuf> {
        self.reverse_deps
            .lock()
            .get(path)
            .map(|set| set.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// Remove signatures for a batch of files. Used by the CLI's
    /// reference-counted eviction to drop signatures whose importers
    /// have all been processed.
    pub fn remove_signatures_batch(&self, paths: &[PathBuf]) {
        for path in paths {
            self.cache.remove(path.as_path());
        }
    }

    /// Remove a file's signature and return its dependents (for didClose).
    pub fn remove_signature(&self, path: &Path) -> Vec<PathBuf> {
        self.cache.remove(path);
        self.get_dependents(path)
    }

    /// Clear all cached state (used on registry reload).
    pub fn clear(&self) {
        self.cache.clear();
        self.type_export_cache.clear();
        self.reverse_deps.lock().clear();
        self.forward_deps.lock().clear();
    }
}

impl Default for InferenceCoordinator {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aliases::TypeAliasRegistry;
    use indoc::indoc;
    use lang_ty::{OutputTy, TypeArena};
    use std::io::Write;

    /// Helper: create a FileSignature from an OutputTy value.
    fn make_sig(ty: OutputTy) -> FileSignature {
        let mut arena = TypeArena::new();
        let root = arena.intern(ty);
        FileSignature {
            root_ty: OwnedTy::new(Arc::new(arena), root),
        }
    }

    /// Helper: compare an OwnedTy to an OutputTy structurally.
    fn owned_ty_eq(owned: &OwnedTy, expected: &OutputTy) -> bool {
        let ty = owned.get();
        match ty {
            OutputTy::Extern(inner) => inner.get() == expected,
            other => other == expected,
        }
    }

    /// A test syntax provider that reads .nix files from disk and parses them.
    struct TestSyntaxProvider {
        registry: Arc<TypeAliasRegistry>,
    }

    impl TestSyntaxProvider {
        fn new() -> Self {
            Self {
                registry: Arc::new(TypeAliasRegistry::default()),
            }
        }
    }

    impl SyntaxProvider for TestSyntaxProvider {
        fn syntax_for_file(&self, path: &Path) -> Option<SyntaxBundle> {
            let contents = std::fs::read_to_string(path).ok()?;
            let r = lang_ast::run_syntax_pipeline_for_file(path, &contents);
            Some(SyntaxBundle {
                path: path.to_path_buf(),
                module: r.module,
                module_indices: r.module_indices,
                name_res: r.name_res,
                grouped_defs: r.grouped_defs,
                registry: Arc::clone(&self.registry),
                context_args: Arc::default(),
            })
        }
    }

    /// Helper: write a temp .nix file and return its canonical path.
    fn write_nix(dir: &Path, name: &str, contents: &str) -> PathBuf {
        let path = dir.join(name);
        let mut f = std::fs::File::create(&path).unwrap();
        f.write_all(contents.as_bytes()).unwrap();
        path.canonicalize().unwrap()
    }

    #[test]
    fn passive_set_get_roundtrip() {
        let coord = InferenceCoordinator::new();
        let path = PathBuf::from("/tmp/test_passive.nix");
        let sig = make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int));

        assert!(coord.get_signature(&path).is_none());
        coord.set_signature(&path, sig);
        let retrieved = coord.get_signature(&path);
        assert!(retrieved.is_some());
        assert!(owned_ty_eq(
            &retrieved.unwrap(),
            &OutputTy::Primitive(lang_ty::PrimitiveTy::Int)
        ));
    }

    #[test]
    fn set_signature_returns_changed() {
        let coord = InferenceCoordinator::new();
        let path = PathBuf::from("/tmp/test_changed.nix");
        let sig_int = make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int));
        let sig_str = make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::String));

        // Clone shares the same Arc, so PartialEq (ptr-based) will match.
        let sig_int_clone = sig_int.clone();
        assert!(coord.set_signature(&path, sig_int));
        assert!(!coord.set_signature(&path, sig_int_clone));
        assert!(coord.set_signature(&path, sig_str));
    }

    #[test]
    fn invalidation_cascades() {
        let coord = InferenceCoordinator::new();
        let a = PathBuf::from("/a.nix");
        let b = PathBuf::from("/b.nix");
        let c = PathBuf::from("/c.nix");

        // a imports b, b imports c
        coord.set_signature(&a, make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)));
        coord.set_signature(&b, make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)));
        coord.set_signature(&c, make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)));
        coord.record_deps(&a, std::slice::from_ref(&b));
        coord.record_deps(&b, std::slice::from_ref(&c));

        // Invalidate c → should cascade to b and a.
        let evicted = coord.invalidate(&c);
        assert!(evicted.contains(&b));
        assert!(evicted.contains(&a));
        assert!(coord.get_signature(&a).is_none());
        assert!(coord.get_signature(&b).is_none());
        assert!(coord.get_signature(&c).is_none());
    }

    #[test]
    fn demand_file_simple() {
        let dir = tempfile::tempdir().unwrap();
        let b_path = write_nix(dir.path(), "b.nix", "42");
        let a_contents = format!("import {}", b_path.display());
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let result = coord.demand_file(&a_path, &provider);
        assert!(result.is_some());

        // b should now be cached.
        assert!(coord.get_signature(&b_path).is_some());
    }

    /// Demand inference only needs the signature, so it skips per-expr types.
    #[test]
    fn demand_file_is_signature_only() {
        let dir = tempfile::tempdir().unwrap();
        let path = write_nix(dir.path(), "a.nix", "let f = x: x; in f 1");

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let result = coord.demand_file(&path, &provider).unwrap();
        let inference = result.check_result.inference.unwrap();
        assert!(inference.expr_ty_map.iter().next().is_none());
        assert_eq!(result.signature.unwrap().root_ty.to_string(), "int");
    }

    #[test]
    fn demand_file_cycle_detection() {
        let dir = tempfile::tempdir().unwrap();

        // Create a cycle: a.nix imports b.nix, b.nix imports a.nix.
        let a_path = dir.path().join("a.nix");
        let b_path = dir.path().join("b.nix");

        // Write b first so we can reference its path in a.
        std::fs::write(&b_path, format!("import {}", a_path.display())).unwrap();
        std::fs::write(&a_path, format!("import {}", b_path.display())).unwrap();

        let a_path = a_path.canonicalize().unwrap();
        let _b_path = b_path.canonicalize().unwrap();

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // Should not deadlock — cycle is broken with ⊤.
        let result = coord.demand_file(&a_path, &provider);
        assert!(result.is_some());
        // Both files should be cached (even if one got ⊤ for the back-edge).
        assert!(coord.get_signature(&a_path).is_some() || coord.cache.contains_key(&a_path));
    }

    #[test]
    fn demand_batch_parallel() {
        let dir = tempfile::tempdir().unwrap();
        let a_path = write_nix(dir.path(), "a.nix", "1");
        let b_path = write_nix(dir.path(), "b.nix", "2");
        let c_path = write_nix(dir.path(), "c.nix", "3");

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let results = coord.demand_batch(&[a_path, b_path, c_path], &provider);
        assert_eq!(results.len(), 3);
        for (_, result) in &results {
            assert!(result.is_some());
        }
    }

    #[test]
    fn diamond_dependency() {
        let dir = tempfile::tempdir().unwrap();

        // d.nix is the shared dependency
        let d_path = write_nix(dir.path(), "d.nix", "42");

        // b.nix and c.nix both import d.nix
        let b_contents = format!("import {}", d_path.display());
        let b_path = write_nix(dir.path(), "b.nix", &b_contents);
        let c_contents = format!("import {}", d_path.display());
        let c_path = write_nix(dir.path(), "c.nix", &c_contents);

        // a.nix imports both b.nix and c.nix
        let a_contents = format!(
            "let b = import {}; c = import {}; in {{ inherit b c; }}",
            b_path.display(),
            c_path.display()
        );
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let result = coord.demand_file(&a_path, &provider);
        assert!(result.is_some());

        // All four files should be cached.
        assert!(coord.get_signature(&a_path).is_some());
        assert!(coord.get_signature(&b_path).is_some());
        assert!(coord.get_signature(&c_path).is_some());
        assert!(coord.get_signature(&d_path).is_some());
    }

    #[test]
    fn clear_resets_everything() {
        let coord = InferenceCoordinator::new();
        let path = PathBuf::from("/tmp/test_clear.nix");
        coord.set_signature(
            &path,
            make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)),
        );
        coord.record_deps(&path, &[PathBuf::from("/tmp/dep.nix")]);

        coord.clear();
        assert!(coord.get_signature(&path).is_none());
        assert!(coord.get_dependents(&path).is_empty());
    }

    /// Regression: invalidation with cycles in the reverse_deps graph must
    /// not loop infinitely. The visited set (W1) prevents re-entering nodes.
    #[test]
    fn invalidation_with_cycle_in_deps() {
        let coord = InferenceCoordinator::new();
        let a = PathBuf::from("/cycle_a.nix");
        let b = PathBuf::from("/cycle_b.nix");

        coord.set_signature(&a, make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)));
        coord.set_signature(&b, make_sig(OutputTy::Primitive(lang_ty::PrimitiveTy::Int)));

        // Create a cycle: a→b and b→a in reverse deps.
        coord.record_deps(&a, std::slice::from_ref(&b));
        coord.record_deps(&b, std::slice::from_ref(&a));

        // Should not infinite-loop.
        let evicted = coord.invalidate(&a);
        // b should be evicted (it depends on a).
        assert!(evicted.contains(&b));
        assert!(coord.get_signature(&a).is_none());
        assert!(coord.get_signature(&b).is_none());
    }

    /// After invalidating a dependency and re-demanding the importer, the
    /// importer should be re-inferred with fresh dependency types.
    #[test]
    fn invalidation_then_re_demand() {
        let dir = tempfile::tempdir().unwrap();
        let b_path = write_nix(dir.path(), "b.nix", "42");
        let a_contents = format!("import {}", b_path.display());
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // First demand: infer A (which imports B).
        let result = coord.demand_file(&a_path, &provider);
        assert!(result.is_some());
        assert!(coord.get_signature(&b_path).is_some());

        // Invalidate B → should cascade to A.
        let evicted = coord.invalidate(&b_path);
        assert!(evicted.contains(&a_path));
        assert!(coord.get_signature(&a_path).is_none());
        assert!(coord.get_signature(&b_path).is_none());

        // Re-demand A → should re-infer with fresh B.
        let result2 = coord.demand_file(&a_path, &provider);
        assert!(result2.is_some());
        assert!(coord.get_signature(&b_path).is_some());
    }

    /// Demand-inferred imports honour the coordinator's RSS limit.
    #[test]
    fn demand_respects_rss_limit() {
        // Any running process exceeds 1 MB RSS, so inference must bail.
        const TINY_LIMIT_MB: f64 = 1.0;

        let dir = tempfile::tempdir().unwrap();
        let b_path = write_nix(dir.path(), "b.nix", "{ x = 1; y = x: x; }");
        let a_contents = format!("import {}", b_path.display());
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::with_rss_limit(Some(TINY_LIMIT_MB));

        let a = coord.demand_file(&a_path, &provider).unwrap();
        assert_eq!(a.check_result.outcome, InferOutcome::BailedOut);
    }

    /// Two threads demanding the same file concurrently: exactly one computes,
    /// the other waits. Both should get a valid result.
    #[test]
    fn concurrent_demand_same_file() {
        let dir = tempfile::tempdir().unwrap();
        let a_path = write_nix(dir.path(), "a.nix", "1 + 2");

        let provider = Arc::new(TestSyntaxProvider::new());
        let coord = Arc::new(InferenceCoordinator::new());

        let coord1 = Arc::clone(&coord);
        let coord2 = Arc::clone(&coord);
        let provider1 = Arc::clone(&provider);
        let provider2 = Arc::clone(&provider);
        let path1 = a_path.clone();
        let path2 = a_path.clone();

        let t1 = std::thread::spawn(move || coord1.demand_file(&path1, &*provider1));
        let t2 = std::thread::spawn(move || coord2.demand_file(&path2, &*provider2));

        let r1 = t1.join().unwrap();
        let r2 = t2.join().unwrap();

        // Both threads should get a result.
        assert!(r1.is_some());
        assert!(r2.is_some());
    }

    /// When the syntax provider returns None for a file in an import chain,
    /// the importer should still get a result (the unavailable import maps to ⊤).
    #[test]
    fn provider_returns_none_mid_chain() {
        let dir = tempfile::tempdir().unwrap();

        // Create a.nix that imports a nonexistent path — the provider will
        // return None for the missing dependency.
        let missing = dir.path().join("nonexistent.nix");
        let a_contents = format!("import {}", missing.display());
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // Should still produce a result for a.nix despite the missing dep.
        let result = coord.demand_file(&a_path, &provider);
        assert!(result.is_some());
    }

    /// Failed files (provider returns None) should not be cached permanently,
    /// allowing re-inference when the file becomes available.
    #[test]
    fn failed_file_not_cached() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("missing.nix");

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // File doesn't exist → provider returns None.
        let result = coord.demand_file(&path, &provider);
        assert!(result.is_none());

        // Should NOT be cached as Ready(None).
        assert!(!coord.cache.contains_key(&path));
    }

    // =========================================================================
    // Layered inference integration tests
    // =========================================================================

    /// End-to-end test: cross-file type flow via layered inference.
    /// b.nix = 42, a.nix = import ./b.nix → a.nix should get type `int`.
    #[test]
    fn layered_cross_file_type_flow() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();
        let b_path = write_nix(dir.path(), "b.nix", "42");
        let a_contents = format!("import {}", b_path.display());
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        // Build the import edge map.
        let mut import_edges = HashMap::default();
        import_edges.insert(a_path.clone(), vec![b_path.clone()]);
        import_edges.insert(b_path.clone(), vec![]);

        // Build layers.
        let layers = file_graph::build_file_layers(&import_edges);
        assert_eq!(layers.len(), 2);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // Infer layer by layer.
        for layer in &layers {
            for path in layer {
                let result = coord
                    .demand_file(path, &provider)
                    .expect("inference should succeed");

                // Cache the signature for subsequent layers.
                if let Some(sig) = result.signature {
                    coord.set_signature(path, sig);
                }
            }
        }

        // a.nix should have type `int` (from b.nix), not ⊤.
        let a_ty = coord
            .get_signature(&a_path)
            .expect("a.nix should be cached");
        assert!(owned_ty_eq(
            &a_ty,
            &OutputTy::Primitive(lang_ty::PrimitiveTy::Int)
        ));
    }

    /// Diamond dependency: shared dep inferred once, type flows correctly
    /// through both paths.
    #[test]
    fn layered_diamond_dependency() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();
        let d_path = write_nix(dir.path(), "d.nix", "\"hello\"");
        let b_contents = format!("import {}", d_path.display());
        let b_path = write_nix(dir.path(), "b.nix", &b_contents);
        let c_contents = format!("import {}", d_path.display());
        let c_path = write_nix(dir.path(), "c.nix", &c_contents);
        let a_contents = format!(
            "let b = import {}; c = import {}; in {{ inherit b c; }}",
            b_path.display(),
            c_path.display()
        );
        let a_path = write_nix(dir.path(), "a.nix", &a_contents);

        let mut import_edges = HashMap::default();
        import_edges.insert(d_path.clone(), vec![]);
        import_edges.insert(b_path.clone(), vec![d_path.clone()]);
        import_edges.insert(c_path.clone(), vec![d_path.clone()]);
        import_edges.insert(a_path.clone(), vec![b_path.clone(), c_path.clone()]);

        let layers = file_graph::build_file_layers(&import_edges);
        assert_eq!(layers.len(), 3);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        for layer in &layers {
            layer.iter().for_each(|path| {
                let result = coord
                    .demand_file(path, &provider)
                    .expect("inference should succeed");
                if let Some(sig) = result.signature {
                    coord.set_signature(path, sig);
                }
            });
        }

        // b.nix and c.nix should both be `string` (from d.nix).
        let b_ty = coord.get_signature(&b_path).expect("b.nix cached");
        assert!(owned_ty_eq(
            &b_ty,
            &OutputTy::Primitive(lang_ty::PrimitiveTy::String)
        ));
        let c_ty = coord.get_signature(&c_path).expect("c.nix cached");
        assert!(owned_ty_eq(
            &c_ty,
            &OutputTy::Primitive(lang_ty::PrimitiveTy::String)
        ));
    }

    /// Cycle: A ↔ B doesn't deadlock. Files complete with ⊤ for back-edges.
    #[test]
    fn layered_cycle_no_deadlock() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();
        let a_path_raw = dir.path().join("a.nix");
        let b_path_raw = dir.path().join("b.nix");

        std::fs::write(&b_path_raw, format!("import {}", a_path_raw.display())).unwrap();
        std::fs::write(&a_path_raw, format!("import {}", b_path_raw.display())).unwrap();

        let a_path = a_path_raw.canonicalize().unwrap();
        let b_path = b_path_raw.canonicalize().unwrap();

        let mut import_edges = HashMap::default();
        import_edges.insert(a_path.clone(), vec![b_path.clone()]);
        import_edges.insert(b_path.clone(), vec![a_path.clone()]);

        let layers = file_graph::build_file_layers(&import_edges);
        // Both should be in the same SCC layer.
        assert_eq!(layers.len(), 1);
        assert_eq!(layers[0].len(), 2);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // Should not deadlock.
        for path in &layers[0] {
            let result = coord.demand_file(path, &provider);
            assert!(
                result.is_some(),
                "inference should succeed for {}",
                path.display()
            );
            if let Some(r) = result {
                if let Some(sig) = r.signature {
                    coord.set_signature(path, sig);
                }
            }
        }
    }

    /// Regression test: `{ binaries ? null }` should accept non-null callers
    /// across file boundaries. The default `null` lower bound must not
    /// collapse the parameter type to `null` in the exported signature.
    #[test]
    fn optional_null_default_cross_file() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();

        // Library: function with optional parameter defaulting to null
        let lib_path = write_nix(
            dir.path(),
            "lib.nix",
            r#"{ package, binaries ? null }:
  if binaries == null then
    package
  else
    builtins.concatStringsSep " " binaries"#,
        );

        // Caller: passes an explicit list for binaries — must NOT be a type error
        let call_contents = format!(
            r#"let
  wrap-bin = import {};
  result = wrap-bin {{
    package = "hello";
    binaries = ["foo" "bar"];
  }};
  result_default = wrap-bin {{
    package = "world";
  }};
in
{{ inherit result result_default; }}"#,
            lib_path.display()
        );
        let call_path = write_nix(dir.path(), "call.nix", &call_contents);

        // Build the import edge map.
        let mut import_edges = HashMap::default();
        import_edges.insert(call_path.clone(), vec![lib_path.clone()]);
        import_edges.insert(lib_path.clone(), vec![]);

        // Build layers and infer.
        let layers = file_graph::build_file_layers(&import_edges);
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        for layer in &layers {
            for path in layer {
                let result = coord
                    .demand_file(path, &provider)
                    .expect("inference should succeed");
                if let Some(sig) = result.signature {
                    coord.set_signature(path, sig);
                }
            }
        }

        // Check the lib signature: binaries should accept [string] | null, not just null.
        let lib_sig = coord
            .get_signature(&lib_path)
            .expect("lib.nix should have a signature");
        let sig_str = format!("{lib_sig}");
        assert!(
            !sig_str.contains("null &") && !sig_str.contains("& null"),
            "lib.nix signature should be `{{ binaries?: [string] | null, ... }} -> string`, \
             not contain `null &` intersection, but got: {sig_str}"
        );

        // The caller file must have zero type errors.
        let call_result = coord
            .demand_file(&call_path, &provider)
            .expect("call.nix inference should succeed");
        let errors: Vec<_> = call_result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            errors.is_empty(),
            "optional `? null` parameter should accept non-null callers across files, \
             but got {} type error(s): {:?}",
            errors.len(),
            errors,
        );
    }

    /// Regression: `{ modules ? null }: builtins.toString modules` exported
    /// across files must accept `modules = ["x"]` from callers. `toString` is
    /// fully polymorphic (`a -> string`), so it gives the param no concrete
    /// upper bound — without the default-marker fix the Negative empty-fallback
    /// expanded the `null` lower bound and collapsed the param to `null`.
    #[test]
    fn optional_null_default_polymorphic_body_cross_file() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();

        let lib_path = write_nix(
            dir.path(),
            "lib.nix",
            "{ modules ? null }: builtins.toString modules",
        );

        let call_contents = format!(
            indoc! {r#"
                let
                  bake = import {};
                  result = bake {{ modules = ["x"]; }};
                  result_default = bake {{}};
                in {{ inherit result result_default; }}
            "#},
            lib_path.display()
        );
        let call_path = write_nix(dir.path(), "call.nix", &call_contents);

        let mut import_edges = HashMap::default();
        import_edges.insert(call_path.clone(), vec![lib_path.clone()]);
        import_edges.insert(lib_path.clone(), vec![]);

        let layers = file_graph::build_file_layers(&import_edges);
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        for layer in &layers {
            for path in layer {
                let result = coord
                    .demand_file(path, &provider)
                    .expect("inference should succeed");
                if let Some(sig) = result.signature {
                    coord.set_signature(path, sig);
                }
            }
        }

        let lib_sig = coord
            .get_signature(&lib_path)
            .expect("lib.nix should have a signature");
        let sig_str = format!("{lib_sig}");
        assert!(
            !sig_str.contains("modules?: null") && !sig_str.contains("modules: null"),
            "lib.nix sig must keep `modules` polymorphic, got: {sig_str}"
        );

        let call_result = coord
            .demand_file(&call_path, &provider)
            .expect("call.nix inference should succeed");
        let errors: Vec<_> = call_result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            errors.is_empty(),
            "caller should not produce type errors, got {} error(s): {:?}",
            errors.len(),
            errors,
        );
    }

    /// Regression: same shape but with string interpolation `${modules}` in
    /// the body. Interpolation desugars to a polymorphic toString call, so
    /// the bug surface is identical. Caller passes a string (interp requires
    /// stringable input, so `["x"]` would surface as a separate type error).
    #[test]
    fn optional_null_default_interp_body_cross_file() {
        use crate::file_graph;

        let dir = tempfile::tempdir().unwrap();

        let lib_path = write_nix(
            dir.path(),
            "lib.nix",
            indoc! {r#"
                { account_fallback ? null }:
                if account_fallback == null then "" else "bucket-${account_fallback}"
            "#},
        );

        let call_contents = format!(
            indoc! {r#"
                let
                  bake = import {};
                  result = bake {{ account_fallback = "stage"; }};
                  result_default = bake {{}};
                in {{ inherit result result_default; }}
            "#},
            lib_path.display()
        );
        let call_path = write_nix(dir.path(), "call.nix", &call_contents);

        let mut import_edges = HashMap::default();
        import_edges.insert(call_path.clone(), vec![lib_path.clone()]);
        import_edges.insert(lib_path.clone(), vec![]);

        let layers = file_graph::build_file_layers(&import_edges);
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        for layer in &layers {
            for path in layer {
                let result = coord
                    .demand_file(path, &provider)
                    .expect("inference should succeed");
                if let Some(sig) = result.signature {
                    coord.set_signature(path, sig);
                }
            }
        }

        let lib_sig = coord
            .get_signature(&lib_path)
            .expect("lib.nix should have a signature");
        let sig_str = format!("{lib_sig}");
        assert!(
            !sig_str.contains("account_fallback?: null")
                && !sig_str.contains("account_fallback: null"),
            "lib.nix sig must keep `account_fallback` polymorphic, got: {sig_str}"
        );

        let call_result = coord
            .demand_file(&call_path, &provider)
            .expect("call.nix inference should succeed");
        let errors: Vec<_> = call_result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            errors.is_empty(),
            "caller should not produce type errors, got {} error(s): {:?}",
            errors.len(),
            errors,
        );
    }

    #[test]
    fn cross_file_typeof_export_motivating_case() {
        let dir = tempfile::tempdir().unwrap();

        // File A: exports a type alias using typeof, and imports B
        let b_path = write_nix(dir.path(), "package.nix", "args: args.mkDerivation { }");

        let a_src = format!(
            "/**\n  type Scope = typeof scope;\n*/\n\
             let scope = {{ mkDerivation = x: x; }};\n    \
             pkg = import {} scope;\nin pkg",
            b_path.display()
        );
        let _a_path = write_nix(dir.path(), "default.nix", &a_src);

        // File B: annotates its parameter with the imported type
        let a_canonical = dir.path().join("default.nix").canonicalize().unwrap();
        let b_src = format!(
            "/**\n  type: args :: import(\"{}\").Scope\n*/\nargs: args.mkDerivation {{}}",
            a_canonical.display()
        );
        // Overwrite package.nix with the annotated version
        std::fs::write(&b_path, b_src).unwrap();

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        // Demand package.nix — should resolve Scope via partial inference of default.nix
        let result = coord.demand_file(&b_path, &provider);
        assert!(result.is_some(), "package.nix should infer successfully");

        let result = result.unwrap();
        // Should not have type mismatch errors from the annotation
        let type_errors: Vec<_> = result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            type_errors.is_empty(),
            "should have no type errors from cross-file typeof import, but got: {type_errors:?}"
        );
    }

    fn has_cyclic_type_import(result: &CoordinatedResult) -> bool {
        result.check_result.diagnostics.iter().any(|d| {
            matches!(
                d.kind,
                crate::diagnostic::TixDiagnosticKind::CyclicTypeImport { .. }
            )
        })
    }

    /// `typeof import` in both directions: the demanded file reports the
    /// cycle and inference completes.
    #[test]
    fn cyclic_typeof_import_pair_reports_cycle() {
        let dir = tempfile::tempdir().unwrap();
        let a_path = write_nix(dir.path(), "a.nix", "1");
        let b_path = write_nix(dir.path(), "b.nix", "1");
        let a_src = format!(
            "let /** type: x :: typeof import(\"{}\") */ x = 1; in x",
            b_path.display()
        );
        let b_src = format!(
            "let /** type: y :: typeof import(\"{}\") */ y = 1; in y",
            a_path.display()
        );
        std::fs::write(&a_path, a_src).unwrap();
        std::fs::write(&b_path, b_src).unwrap();

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();
        let result = coord.demand_file(&a_path, &provider).expect("a.nix infers");

        assert!(
            has_cyclic_type_import(&result),
            "expected E016, got: {:?}",
            result.check_result.diagnostics
        );
    }

    /// `import("...").T` in both directions.
    #[test]
    fn cyclic_import_type_pair_reports_cycle() {
        let dir = tempfile::tempdir().unwrap();
        let a_path = write_nix(dir.path(), "a.nix", "1");
        let b_path = write_nix(dir.path(), "b.nix", "1");
        let a_src = format!(
            "/** type A = import(\"{}\").B; */\nlet /** type: x :: A */ x = 1; in x",
            b_path.display()
        );
        let b_src = format!(
            "/** type B = import(\"{}\").A; */\nlet /** type: y :: B */ y = 1; in y",
            a_path.display()
        );
        std::fs::write(&a_path, a_src).unwrap();
        std::fs::write(&b_path, b_src).unwrap();

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();
        let result = coord.demand_file(&a_path, &provider).expect("a.nix infers");

        assert!(
            has_cyclic_type_import(&result),
            "expected E016, got: {:?}",
            result.check_result.diagnostics
        );
    }

    /// Partial inference of B's `typeof` export value-imports C, and C's
    /// annotation demands B's exports again on the same thread. This must
    /// not wait on B's own in-progress slot.
    #[test]
    fn type_export_reentry_does_not_deadlock() {
        let dir = tempfile::tempdir().unwrap();
        let a_path = write_nix(dir.path(), "a.nix", "1");
        let b_path = write_nix(dir.path(), "b.nix", "1");
        let c_path = write_nix(dir.path(), "c.nix", "1");
        let a_src = format!(
            "let /** type: x :: import(\"{}\").T */ x = 1; in x",
            b_path.display()
        );
        let b_src = format!(
            "/** type T = typeof v; */\nlet v = import {}; in v",
            c_path.display()
        );
        let c_src = format!(
            "let /** type: y :: import(\"{}\").T */ y = 1; in y",
            b_path.display()
        );
        std::fs::write(&a_path, a_src).unwrap();
        std::fs::write(&b_path, b_src).unwrap();
        std::fs::write(&c_path, c_src).unwrap();

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();
        let result = coord.demand_file(&a_path, &provider).expect("a.nix infers");
        assert!(result.check_result.inference.is_some());
    }

    #[test]
    fn cross_file_type_import_mismatch_produces_error() {
        let dir = tempfile::tempdir().unwrap();

        // File A: exports a Config type
        let a_path = write_nix(
            dir.path(),
            "config.nix",
            "/**\n  type Config = { name: string, port: int };\n*/\n{ name, port }: { inherit name port; }",
        );

        // File B: annotates with Config but passes wrong type (int instead of attrset)
        let b_src = format!(
            "let\n  /**\n    type: cfg :: import(\"{}\").Config\n  */\n  cfg = 42;\nin cfg",
            a_path.display()
        );
        let b_path = write_nix(dir.path(), "app.nix", &b_src);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let result = coord.demand_file(&b_path, &provider);
        assert!(result.is_some());

        let result = result.unwrap();
        let type_errors: Vec<_> = result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            !type_errors.is_empty(),
            "annotating cfg as Config but assigning int should produce a type error"
        );
    }

    #[test]
    fn cross_file_typeof_mismatch_produces_error() {
        let dir = tempfile::tempdir().unwrap();

        // File A: exports typeof scope where scope is an attrset
        let a_path = write_nix(
            dir.path(),
            "scope.nix",
            "/**\n  type Scope = typeof scope;\n*/\nlet scope = { x = 1; }; in scope",
        );

        // File B: annotates with Scope but uses the value as a string (type mismatch)
        let b_src = format!(
            "let\n  /**\n    type: s :: import(\"{}\").Scope\n  */\n  s = \"not an attrset\";\nin s",
            a_path.display()
        );
        let b_path = write_nix(dir.path(), "consumer.nix", &b_src);

        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let result = coord.demand_file(&b_path, &provider);
        assert!(result.is_some());

        let result = result.unwrap();
        let type_errors: Vec<_> = result
            .check_result
            .diagnostics
            .iter()
            .filter(|d| {
                matches!(
                    d.kind,
                    crate::diagnostic::TixDiagnosticKind::TypeMismatch { .. }
                )
            })
            .collect();
        assert!(
            !type_errors.is_empty(),
            "annotating s as Scope (attrset) but assigning string should produce a type error"
        );
    }

    #[test]
    fn demand_type_exports_no_exports() {
        let dir = tempfile::tempdir().unwrap();
        let path = write_nix(dir.path(), "a.nix", "42");
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let exports = coord.demand_type_exports(&path, &provider);
        assert!(exports.is_some());
        assert!(exports.unwrap().is_empty());
    }

    #[test]
    fn demand_type_exports_pure_parse() {
        let dir = tempfile::tempdir().unwrap();
        let path = write_nix(
            dir.path(),
            "a.nix",
            "/**\n  type Config = { x: int };\n*/\nlet x = 42; in x",
        );
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let exports = coord.demand_type_exports(&path, &provider).unwrap();
        assert!(exports.contains_key("Config"), "should have Config export");
        assert!(
            matches!(exports["Config"], comment_parser::ParsedTy::AttrSet(_)),
            "Config should be AttrSet"
        );
    }

    #[test]
    fn demand_type_exports_with_typeof() {
        let dir = tempfile::tempdir().unwrap();
        let path = write_nix(
            dir.path(),
            "a.nix",
            "/**\n  type Scope = typeof scope;\n*/\nlet scope = { x = 1; }; in scope",
        );
        let provider = TestSyntaxProvider::new();
        let coord = InferenceCoordinator::new();

        let exports = coord.demand_type_exports(&path, &provider).unwrap();
        assert!(exports.contains_key("Scope"), "should have Scope export");
        // TypeOf should be resolved — no TypeOf nodes remaining
        let targets = crate::find_typeof_targets(&exports);
        assert!(
            targets.is_empty(),
            "typeof should be resolved, but found: {targets:?}"
        );
        // The resolved type should be an attrset
        match &exports["Scope"] {
            comment_parser::ParsedTy::AttrSet(a) => {
                assert!(a.fields.contains_key("x"), "should have field x");
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::aliases::TypeAliasRegistry;
    use hegel::generators;
    use std::io::Write;

    /// Number of files in a generated project.
    const MAX_FILES: usize = 4;

    /// One type-level reference from a file's annotation to another file.
    #[derive(Clone, Copy, Debug)]
    enum TypeEdge {
        /// `typeof import("<target>")`
        TypeOf,
        /// `import("<target>").T`, where the target exports `type T = typeof v;`
        /// and `v` value-imports the next file.
        ExportTypeOf,
    }

    struct TestSyntaxProvider {
        registry: Arc<TypeAliasRegistry>,
    }

    impl SyntaxProvider for TestSyntaxProvider {
        fn syntax_for_file(&self, path: &Path) -> Option<SyntaxBundle> {
            let contents = std::fs::read_to_string(path).ok()?;
            let r = lang_ast::run_syntax_pipeline_for_file(path, &contents);
            Some(SyntaxBundle {
                path: path.to_path_buf(),
                module: r.module,
                module_indices: r.module_indices,
                name_res: r.name_res,
                grouped_defs: r.grouped_defs,
                registry: Arc::clone(&self.registry),
                context_args: Arc::default(),
            })
        }
    }

    /// Random directed graph of type-level references between `n` files,
    /// with every file pointing at at least one other so cycles are common.
    /// Any topology must infer without panicking or hanging.
    #[hegel::test]
    fn random_type_import_graph_terminates(tc: hegel::TestCase) {
        let n = tc.draw(
            generators::integers::<usize>()
                .min_value(2)
                .max_value(MAX_FILES),
        );
        let dir = tempfile::tempdir().unwrap();
        let paths: Vec<PathBuf> = (0..n)
            .map(|i| {
                let path = dir.path().join(format!("f{i}.nix"));
                std::fs::File::create(&path).unwrap();
                path.canonicalize().unwrap()
            })
            .collect();

        for (i, path) in paths.iter().enumerate() {
            let target = tc.draw(generators::integers::<usize>().max_value(n - 1));
            let next = tc.draw(generators::integers::<usize>().max_value(n - 1));
            let edge = tc.draw(generators::sampled_from(vec![
                TypeEdge::TypeOf,
                TypeEdge::ExportTypeOf,
            ]));
            let target_path = paths[target].display();
            let src = match edge {
                TypeEdge::TypeOf => format!(
                    "/** type T = typeof v; */\nlet /** type: x :: typeof import(\"{target_path}\") */ x = {i}; v = x; in v"
                ),
                TypeEdge::ExportTypeOf => format!(
                    "/** type T = typeof v; */\nlet /** type: x :: import(\"{target_path}\").T */ x = {i}; v = import {}; in v",
                    paths[next].display()
                ),
            };
            let mut f = std::fs::File::create(path).unwrap();
            f.write_all(src.as_bytes()).unwrap();
        }

        let provider = TestSyntaxProvider {
            registry: Arc::new(TypeAliasRegistry::default()),
        };
        let coord = InferenceCoordinator::new();
        for path in &paths {
            let result = coord.demand_file(path, &provider);
            assert!(result.is_some(), "{} should infer", path.display());
        }
    }
}
