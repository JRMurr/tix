// ==============================================================================
// Type Alias Registry
// ==============================================================================
//
// Holds type aliases and global val declarations loaded from .tix stub files.
// `TypeAliasRegistry` is built before inference begins and passed into `CheckCtx`
// so that `TypeVarValue::Reference` names resolve against loaded aliases, and
// unresolved names can fall back to global val declarations.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use comment_parser::{ParsedTy, ParsedTyRef, SourceLocation, TixDeclFile, TixDeclaration};
use lang_ty::{AttrSetTy, LitOrigin, SArena};
use smol_str::SmolStr;

const BUILTIN_STUBS: &str = include_str!("../../../stubs/lib.tix");
const NIXOS_CONTEXT_STUBS: &str = include_str!("../../../stubs/contexts/nixos.tix");
const HM_CONTEXT_STUBS: &str = include_str!("../../../stubs/contexts/home-manager.tix");
/// The stubs above parsed by `build.rs`: decoding the NixOS one takes tens of
/// milliseconds, parsing it hundreds.
const BUILTIN_STUBS_TIXB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/lib.tixb"));
const NIXOS_CONTEXT_TIXB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/nixos.tixb"));
const HM_CONTEXT_TIXB: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/home-manager.tixb"));

/// A compiled-in stub, through its build-time encoding.
fn parse_compiled_in(
    source: &str,
    tixb: &[u8],
) -> Result<comment_parser::TixDeclFile, comment_parser::TixError> {
    match comment_parser::compiled::decode(tixb, source) {
        Some(file) => Ok(file),
        None => comment_parser::parse_tix_file(source),
    }
}

// =============================================================================
// DocIndex — documentation storage for .tix declarations and fields
// =============================================================================
//
// Stores doc comments extracted from .tix stub files so they can be surfaced
// in LSP hover and other features. Separate from the type data in the registry
// because docs are presentation-layer and not needed during inference.

#[derive(Debug, Clone, Default)]
pub struct DocIndex {
    /// Docs for top-level declarations (type aliases, vals, modules) by name.
    decl_docs: HashMap<SmolStr, SmolStr>,

    /// Docs for fields within type aliases.
    /// Key: alias name (e.g. "NixosConfig"), Value: field path → doc.
    /// Field path is relative to the alias (e.g. ["services", "enable"]).
    field_docs: HashMap<SmolStr, HashMap<Vec<SmolStr>, SmolStr>>,
}

impl DocIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// Look up the doc comment for a top-level declaration by name.
    pub fn decl_doc(&self, name: &str) -> Option<&SmolStr> {
        self.decl_docs.get(name)
    }

    /// Look up the doc comment for a field within a type alias.
    /// `alias` is the type alias name (e.g. "NixosConfig").
    /// `path` is the dotted path to the field (e.g. ["services", "enable"]).
    ///
    /// When no doc exists at the exact path, falls back to searching for a
    /// longer path that ends with the same segments. This lets flat re-exports
    /// (e.g. `lib.findFirst`) inherit docs from their submodule source
    /// (e.g. `lib.lists.findFirst`) without duplicating doc comments.
    pub fn field_doc(&self, alias: &str, path: &[SmolStr]) -> Option<&SmolStr> {
        let entries = self.field_docs.get(alias)?;
        if let Some(doc) = entries.get(path) {
            return Some(doc);
        }
        // Fallback: find a longer path whose suffix matches `path`.
        // e.g. path=["findFirst"] matches stored ["lists", "findFirst"].
        entries
            .iter()
            .find(|(stored_path, _)| stored_path.len() > path.len() && stored_path.ends_with(path))
            .map(|(_, doc)| doc)
    }

    /// Number of aliases with field docs.
    pub fn field_docs_count(&self) -> usize {
        self.field_docs.values().map(|m| m.len()).sum()
    }

    /// Number of declaration-level docs.
    pub fn decl_docs_count(&self) -> usize {
        self.decl_docs.len()
    }

    /// Insert a declaration-level doc.
    fn insert_decl_doc(&mut self, name: SmolStr, doc: SmolStr) {
        self.decl_docs.insert(name, doc);
    }

    /// Insert a field-level doc.
    fn insert_field_doc(&mut self, alias: SmolStr, path: Vec<SmolStr>, doc: SmolStr) {
        self.field_docs.entry(alias).or_default().insert(path, doc);
    }
}

// =============================================================================
// DeclLocation — source location of a declaration in a .tix stub file
// =============================================================================

/// Points to a declaration (type alias, module, or val) in a `.tix` stub file
/// on disk. Used by `textDocument/typeDefinition` and `textDocument/definition`
/// to navigate to stub declarations. When `source` is present, the LSP can
/// jump to the original source (e.g. in nixpkgs) instead of the `.tix` file.
#[derive(Debug, Clone)]
pub struct DeclLocation {
    pub file_path: PathBuf,
    pub span: (usize, usize),
    /// Original source location from `@source` annotation in the `.tix` file.
    /// When present with a matching source root, the LSP jumps here instead
    /// of to the `.tix` file.
    pub source: Option<SourceLocation>,
}

/// Filename of the source-root mapping the stub generator writes next to
/// generated `.tix` files (`id=path` per line). Read back by
/// [`TypeAliasRegistry::set_builtin_stubs_dir`] so `@source` annotations in
/// pre-baked stubs dirs resolve without runtime generation.
pub const SOURCE_ROOTS_FILE: &str = "source-roots.txt";

// =============================================================================
// TypeAliasRegistry
// =============================================================================

/// One context type's canonical form, built by the first file needing it.
type FrozenContext = Arc<std::sync::OnceLock<lang_ty::SchemeRef>>;

#[derive(Debug, Clone, Default)]
pub struct TypeAliasRegistry {
    /// Type alias name -> body (e.g. `Derivation` -> `{ name: string, ... }`).
    /// The large maps are `Arc`s so a per-file clone is cheap.
    aliases: Arc<HashMap<SmolStr, ParsedTy>>,

    /// One file's inline aliases (`# type X = ...;`), shadowing `aliases`.
    local_aliases: HashMap<SmolStr, ParsedTy>,

    /// Top-level val declarations (e.g. `mkDerivation` -> `{ name: string, ... } -> Derivation`)
    global_vals: Arc<HashMap<SmolStr, ParsedTy>>,

    /// Documentation extracted from .tix stub files. Arc so LSP handlers can
    /// snapshot it per request without deep-cloning the maps.
    pub docs: Arc<DocIndex>,

    /// Override directory for built-in context stubs. When set,
    /// `load_context_by_name("nixos")` checks for `<dir>/nixos.tix` before
    /// falling back to the compiled-in minimal stubs. Set via the
    /// `TIX_BUILTIN_STUBS` environment variable.
    builtin_stubs_dir: Option<PathBuf>,

    /// Module stubs already loaded from `builtin_stubs_dir` (by alias name).
    /// Prevents re-reading and re-parsing large stubs (e.g. pkgs.tix) on
    /// every call to `load_context_by_name`.
    loaded_module_stubs: HashSet<SmolStr>,

    /// Cached context args from `load_context_by_name`. Avoids re-reading and
    /// re-parsing multi-MB context stubs (e.g. nixos.tix at 3.9MB) on every
    /// call when `tix check` processes many files with the same context.
    cached_context_args: HashMap<SmolStr, Arc<HashMap<SmolStr, ParsedTy>>>,

    /// Context arg types canonicalized for freezing; see `frozen_context`.
    frozen_contexts: Arc<Mutex<HashMap<ParsedTy, FrozenContext>>>,

    /// Source locations for declarations (type aliases, modules, vals) loaded
    /// from disk-based `.tix` files. Multiple locations per name when it
    /// appears in several stub files. Populated by `load_tix_file_with_path`
    /// — compiled-in stubs (via `load_tix_file`) intentionally have no locations.
    decl_locations: Arc<HashMap<SmolStr, Vec<DeclLocation>>>,

    /// Source locations for fields within type aliases, from `@source` annotations
    /// on attrset fields. Key: alias name, Value: field path → SourceLocation.
    /// Used for go-to-definition on NixOS config fields and similar context-provided
    /// attrset keys.
    field_source_locations: Arc<HashMap<SmolStr, HashMap<Vec<SmolStr>, SourceLocation>>>,

    /// Maps source identifiers to root paths for resolving `@source` annotations.
    /// e.g. `"nixpkgs"` → `/nix/store/...-source`, `"home-manager"` → `/nix/store/...-hm`.
    /// Set during stub generation/loading when the source roots are known.
    source_roots: HashMap<SmolStr, PathBuf>,
}

/// Shared, read-only map of context argument names to their declared types.
/// Wrapped in `Arc` so that cloning is a cheap refcount bump — important when
/// large context stubs (e.g. 24K+ val declarations from pkgs.tix) are shared
/// across many files during `tix check`.
pub type ContextArgs = Arc<HashMap<SmolStr, ParsedTy>>;

/// Controls where val declarations are routed during `load_declarations`.
enum ValTarget<'a> {
    /// Store in the registry's `global_vals` map (normal .tix file loading).
    GlobalVals,
    /// Collect into a separate map (context stub loading).
    ContextMap(&'a mut HashMap<SmolStr, ParsedTy>),
}

impl TypeAliasRegistry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Create a registry pre-loaded with the shipped nixpkgs stubs.
    pub fn with_builtins() -> Self {
        let mut registry = Self::new();
        match parse_compiled_in(BUILTIN_STUBS, BUILTIN_STUBS_TIXB) {
            Ok(file) => registry.load_tix_file(&file),
            Err(e) => log::warn!("Failed to parse builtin stubs: {e}"),
        }
        registry
    }

    /// Set the override directory for built-in context stubs.
    /// When resolving `@nixos` or `/** context: nixos */`, the registry
    /// will check for `<dir>/nixos.tix` before falling back to the
    /// compiled-in minimal stubs.
    ///
    /// Clears `cached_context_args` and `loaded_module_stubs` so that
    /// subsequent lookups re-read from the new directory.
    pub fn set_builtin_stubs_dir(&mut self, dir: PathBuf) {
        // Invalidate caches so that subsequent calls to `load_context_by_name()`
        // and `try_load_module_stub()` re-read from the new directory instead
        // of returning stale results from the previous stubs dir.
        self.cached_context_args.clear();
        self.loaded_module_stubs.clear();

        // If the directory contains lib.tix, reload it with path tracking.
        // The type data is identical to what `with_builtins()` already loaded
        // (inserts overwrite), but now `DeclLocation` entries exist so
        // go-to-definition works for lib stubs like `lib.id`, `mkDerivation`, etc.
        let lib_path = dir.join("lib.tix");
        if lib_path.is_file() {
            match std::fs::read_to_string(&lib_path) {
                Ok(source) => match comment_parser::compiled::parse_tix_path(&lib_path, &source) {
                    Ok(file) => self.load_tix_file_with_path(&file, &lib_path),
                    Err(e) => log::warn!("Failed to parse {}: {e}", lib_path.display()),
                },
                Err(e) => log::warn!("Failed to read {}: {e}", lib_path.display()),
            }
        }

        // Load the source-root mapping the generator wrote next to the stubs
        // (`id=path` lines). Without it, `@source nixpkgs:...` annotations in
        // a pre-baked stubs dir (TIX_BUILTIN_STUBS) can't resolve to files —
        // hover docs work but go-to-definition silently fails.
        let roots_path = dir.join(SOURCE_ROOTS_FILE);
        if roots_path.is_file() {
            match std::fs::read_to_string(&roots_path) {
                Ok(contents) => {
                    for line in contents.lines() {
                        let line = line.trim();
                        if line.is_empty() || line.starts_with('#') {
                            continue;
                        }
                        match line.split_once('=') {
                            Some((id, root)) => {
                                self.set_source_root(id.trim(), PathBuf::from(root.trim()));
                            }
                            None => {
                                log::warn!("Malformed line in {}: {line:?}", roots_path.display())
                            }
                        }
                    }
                }
                Err(e) => log::warn!("Failed to read {}: {e}", roots_path.display()),
            }
        }

        self.builtin_stubs_dir = Some(dir);
    }

    /// Load declarations from a parsed .tix file into the registry.
    pub fn load_tix_file(&mut self, file: &TixDeclFile) {
        let mut target = ValTarget::GlobalVals;
        self.load_declarations(&file.declarations, &mut target);
        self.load_field_docs(&file.field_docs);
        self.load_field_sources(&file.field_sources);
    }

    /// Load declarations from a parsed .tix file, recording source locations
    /// for type aliases and modules so `textDocument/typeDefinition` can
    /// navigate to them. Use this for stubs loaded from disk; compiled-in
    /// stubs should use `load_tix_file` (no path to record).
    pub fn load_tix_file_with_path(&mut self, file: &TixDeclFile, path: &Path) {
        self.load_tix_file(file);
        self.record_decl_locations(&file.declarations, path);
    }

    /// Walk declarations and record `DeclLocation` entries for each
    /// `TypeAlias`, `Module` (using the capitalized alias name), and `ValDecl`
    /// (keyed by the val's bare name). Pushes to existing entries so
    /// declarations spread across multiple files accumulate all their locations.
    fn record_decl_locations(&mut self, declarations: &[TixDeclaration], path: &Path) {
        for decl in declarations {
            match decl {
                TixDeclaration::TypeAlias {
                    name, span, source, ..
                } => {
                    Arc::make_mut(&mut self.decl_locations)
                        .entry(name.clone())
                        .or_default()
                        .push(DeclLocation {
                            file_path: path.to_path_buf(),
                            span: *span,
                            source: source.clone(),
                        });
                }
                TixDeclaration::Module {
                    name,
                    declarations: nested,
                    span,
                    source,
                    ..
                } => {
                    let decl_loc = DeclLocation {
                        file_path: path.to_path_buf(),
                        span: *span,
                        source: source.clone(),
                    };
                    // Modules generate a capitalized alias (e.g. "lib" -> "Lib")
                    // used for type alias lookups.
                    let alias_name = capitalize(name);
                    Arc::make_mut(&mut self.decl_locations)
                        .entry(alias_name.clone())
                        .or_default()
                        .push(decl_loc.clone());
                    // Also register under the original (uncapitalized) name so
                    // goto-definition on Select field names (e.g. `strings` in
                    // `lib.strings.toLower`) resolves correctly.
                    if alias_name.as_str() != name.as_str() {
                        Arc::make_mut(&mut self.decl_locations)
                            .entry(name.clone())
                            .or_default()
                            .push(decl_loc);
                    }
                    // Recurse into nested modules.
                    self.record_decl_locations(nested, path);
                }
                TixDeclaration::ValDecl {
                    name, span, source, ..
                } => {
                    Arc::make_mut(&mut self.decl_locations)
                        .entry(name.clone())
                        .or_default()
                        .push(DeclLocation {
                            file_path: path.to_path_buf(),
                            span: *span,
                            source: source.clone(),
                        });
                }
            }
        }
    }

    /// Look up source locations for a declaration name in `.tix` files.
    /// Works for type aliases, module names, and val declarations.
    /// Returns an empty slice for compiled-in stubs and names not loaded from
    /// disk. Multiple entries when the name appears across several files.
    pub fn decl_locations(&self, name: &str) -> &[DeclLocation] {
        self.decl_locations
            .get(name)
            .map(|v| v.as_slice())
            .unwrap_or_default()
    }

    /// Look up the `@source` location for a field within a type alias.
    /// `alias` is the type alias name (e.g. "NixosConfig").
    /// `path` is the dotted field path (e.g. ["time", "timeZone"]).
    pub fn field_source_location(&self, alias: &str, path: &[SmolStr]) -> Option<&SourceLocation> {
        self.field_source_locations.get(alias)?.get(path)
    }

    /// Register a source root for resolving `@source` annotations.
    /// e.g. `set_source_root("nixpkgs", "/nix/store/...-source")`.
    pub fn set_source_root(&mut self, id: impl Into<SmolStr>, root: PathBuf) {
        self.source_roots.insert(id.into(), root);
    }

    /// Source roots for resolving `@source` annotations in `DeclLocation`s.
    pub fn source_roots(&self) -> &HashMap<SmolStr, PathBuf> {
        &self.source_roots
    }

    /// Recursively load declarations. `val_target` controls where val
    /// declarations are routed: `GlobalVals` adds them to the registry's
    /// `global_vals` map; `ContextMap` collects them into a separate map
    /// for context-scoped parameters.
    fn load_declarations(
        &mut self,
        declarations: &[TixDeclaration],
        val_target: &mut ValTarget<'_>,
    ) {
        for decl in declarations {
            match decl {
                TixDeclaration::TypeAlias {
                    name, body, doc, ..
                } => {
                    self.insert_alias(name.clone(), body.clone());
                    if let Some(doc) = doc {
                        Arc::make_mut(&mut self.docs).insert_decl_doc(name.clone(), doc.clone());
                    }
                }
                TixDeclaration::ValDecl { name, ty, doc, .. } => {
                    match val_target {
                        ValTarget::GlobalVals => {
                            Arc::make_mut(&mut self.global_vals).insert(name.clone(), ty.clone());
                        }
                        ValTarget::ContextMap(ref mut map) => {
                            map.insert(name.clone(), ty.clone());
                        }
                    }
                    if let Some(doc) = doc {
                        Arc::make_mut(&mut self.docs).insert_decl_doc(name.clone(), doc.clone());
                    }
                }
                TixDeclaration::Module {
                    name,
                    declarations,
                    doc,
                    ..
                } => {
                    // Convert the module into an attrset type and register it
                    // as a type alias with the capitalized module name.
                    // e.g. `module lib { val id :: a -> a; }` -> alias "Lib" = { id: a -> a, ... }
                    let new_attrset = module_to_attrset(declarations);
                    let alias_name = capitalize(name);

                    // If the alias already exists as an attrset (from a previous
                    // stub file declaring the same module), merge fields instead
                    // of silently overwriting. This allows splitting large module
                    // declarations across multiple .tix files.
                    let merged = match (self.aliases.get(&alias_name), &new_attrset) {
                        (Some(ParsedTy::AttrSet(existing)), ParsedTy::AttrSet(new)) => {
                            ParsedTy::AttrSet(merge_parsed_attrsets(existing, new))
                        }
                        _ => new_attrset,
                    };
                    self.insert_alias(alias_name.clone(), merged);

                    if let Some(doc) = doc {
                        Arc::make_mut(&mut self.docs)
                            .insert_decl_doc(alias_name.clone(), doc.clone());
                    }

                    // Module val docs become field docs on the capitalized alias.
                    // e.g. `module lib { ## identity fn \n val id :: a -> a; }` →
                    //   field doc on Lib.id
                    self.collect_module_field_docs(&alias_name, declarations, &[]);

                    // Also register nested modules as top-level aliases so they
                    // can be referenced by val declarations (e.g. alias targets
                    // like `val python3Packages :: Python313Packages;` inside
                    // `module pkgs { ... }`).
                    self.register_nested_module_aliases(declarations);
                    self.register_module_type_aliases(declarations);
                }
            }
        }
    }

    /// Register `type` declarations inside a module (at any depth) as
    /// top-level aliases: module vals refer to them by bare name.
    fn register_module_type_aliases(&mut self, declarations: &[TixDeclaration]) {
        for decl in declarations {
            match decl {
                TixDeclaration::TypeAlias {
                    name, body, doc, ..
                } => {
                    self.insert_alias(name.clone(), body.clone());
                    if let Some(doc) = doc {
                        Arc::make_mut(&mut self.docs).insert_decl_doc(name.clone(), doc.clone());
                    }
                }
                TixDeclaration::Module {
                    declarations: nested,
                    ..
                } => self.register_module_type_aliases(nested),
                TixDeclaration::ValDecl { .. } => {}
            }
        }
    }

    /// Load field-level doc comments from a parsed .tix file into the doc index.
    fn load_field_docs(&mut self, field_docs: &[comment_parser::FieldDoc]) {
        for field_doc in field_docs {
            if field_doc.path.len() >= 2 {
                let alias = field_doc.path[0].clone();
                let field_path = field_doc.path[1..].to_vec();
                Arc::make_mut(&mut self.docs).insert_field_doc(
                    alias,
                    field_path,
                    field_doc.doc.clone(),
                );
            }
        }
    }

    /// Load field-level `@source` annotations from a parsed .tix file.
    fn load_field_sources(&mut self, field_sources: &[comment_parser::FieldSource]) {
        for fs in field_sources {
            if fs.path.len() >= 2 {
                let alias = fs.path[0].clone();
                let field_path = fs.path[1..].to_vec();
                Arc::make_mut(&mut self.field_source_locations)
                    .entry(alias)
                    .or_default()
                    .insert(field_path, fs.source.clone());
            }
        }
    }

    /// Recursively collect doc comments from module val declarations and
    /// register them as field docs on the capitalized module alias.
    fn collect_module_field_docs(
        &mut self,
        alias_name: &SmolStr,
        declarations: &[TixDeclaration],
        prefix: &[SmolStr],
    ) {
        for decl in declarations {
            match decl {
                TixDeclaration::ValDecl { name, doc, .. } => {
                    if let Some(doc) = doc {
                        let mut path = prefix.to_vec();
                        path.push(name.clone());
                        Arc::make_mut(&mut self.docs).insert_field_doc(
                            alias_name.clone(),
                            path,
                            doc.clone(),
                        );
                    }
                }
                TixDeclaration::Module {
                    name,
                    declarations: nested,
                    doc,
                    ..
                } => {
                    if let Some(doc) = doc {
                        let mut path = prefix.to_vec();
                        path.push(name.clone());
                        Arc::make_mut(&mut self.docs).insert_field_doc(
                            alias_name.clone(),
                            path,
                            doc.clone(),
                        );
                    }
                    let mut child_prefix = prefix.to_vec();
                    child_prefix.push(name.clone());
                    self.collect_module_field_docs(alias_name, nested, &child_prefix);
                }
                TixDeclaration::TypeAlias { .. } => {}
            }
        }
    }

    /// Register nested module declarations as top-level type aliases.
    /// This enables references like `val python3Packages :: Python313Packages;`
    /// inside `module pkgs { ... }` where `python313Packages` is a nested module.
    fn register_nested_module_aliases(&mut self, declarations: &[TixDeclaration]) {
        for decl in declarations {
            if let TixDeclaration::Module {
                name,
                declarations: nested,
                ..
            } = decl
            {
                let alias_name = capitalize(name);
                // Only register if not already present — don't overwrite
                // explicitly declared top-level aliases.
                Arc::make_mut(&mut self.aliases)
                    .entry(alias_name)
                    .or_insert_with(|| module_to_attrset(nested));
                // Recurse into deeper nesting.
                self.register_nested_module_aliases(nested);
            }
        }
    }

    /// Register a single inline type alias (from a doc comment in a .nix file).
    /// Inline aliases shadow any existing alias with the same name. Kept
    /// apart from the stub aliases, so the shared maps and context cache
    /// are untouched.
    pub fn load_inline_alias(&mut self, name: SmolStr, body: ParsedTy) {
        self.local_aliases.insert(name, body);
    }

    /// Look up a type alias by name.
    pub fn get(&self, name: &str) -> Option<&ParsedTy> {
        self.local_aliases
            .get(name)
            .or_else(|| self.aliases.get(name))
    }

    /// Number of registered type aliases.
    pub fn alias_count(&self) -> usize {
        self.aliases.len()
    }

    /// Get the global val declarations map.
    /// Add or replace an alias. Context args may name it, so their
    /// canonical forms are rebuilt; clones made earlier keep theirs.
    fn insert_alias(&mut self, name: SmolStr, body: ParsedTy) {
        Arc::make_mut(&mut self.aliases).insert(name, body);
        self.frozen_contexts = Arc::default();
    }

    /// The canonical form of context arg type `ty`, from `build` on the
    /// first request. Cleared when aliases change, since `ty` may name them.
    /// Types reaching an inline alias are built per call.
    pub fn frozen_context(
        &self,
        ty: &ParsedTy,
        build: impl FnOnce() -> lang_ty::SchemeRef,
    ) -> lang_ty::SchemeRef {
        if !self.local_aliases.is_empty() && !self.is_file_independent(ty) {
            return build();
        }

        let cached = self.frozen_contexts.lock().unwrap().get(ty).cloned();
        let cell = match cached {
            Some(cell) => cell,
            None if !self.is_file_independent(ty) => return build(),
            None => Arc::clone(
                self.frozen_contexts
                    .lock()
                    .unwrap()
                    .entry(ty.clone())
                    .or_default(),
            ),
        };

        // Built outside the map's lock; concurrent misses wait for one build.
        cell.get_or_init(build).clone()
    }

    /// Whether `ty` means the same in every file: through its aliases it
    /// reaches no `typeof`, `import(...)` or inline alias, which resolve
    /// per file.
    fn is_file_independent(&self, ty: &ParsedTy) -> bool {
        self.file_independent(ty, &mut HashSet::default())
    }

    fn file_independent(&self, ty: &ParsedTy, seen: &mut HashSet<SmolStr>) -> bool {
        let mut all = |tys: &mut dyn Iterator<Item = &ParsedTyRef>| {
            for ty in tys {
                if !self.file_independent(&ty.0, seen) {
                    return false;
                }
            }
            true
        };
        match ty {
            ParsedTy::TypeOf(_) | ParsedTy::TypeOfImport(_) | ParsedTy::ImportType(..) => false,
            ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(name)) => {
                if !seen.insert(name.clone()) {
                    return true;
                }
                if self.local_aliases.contains_key(name) {
                    return false;
                }
                self.aliases
                    .get(name)
                    .is_none_or(|body| self.file_independent(body, seen))
            }
            ParsedTy::TyVar(comment_parser::TypeVarValue::Generic(_))
            | ParsedTy::Primitive(_)
            | ParsedTy::StrLit(_)
            | ParsedTy::Top
            | ParsedTy::Bottom => true,
            ParsedTy::List(inner)
            | ParsedTy::Pred(inner)
            | ParsedTy::Neg(inner)
            | ParsedTy::Param(inner)
            | ParsedTy::Return(inner)
            | ParsedTy::FieldAccess(inner, _)
            | ParsedTy::Abs { body: inner, .. } => all(&mut std::iter::once(inner)),
            ParsedTy::Lambda { param, body } => all(&mut [param, body].into_iter()),
            ParsedTy::Map { src, mapper, .. } => all(&mut [src, mapper].into_iter()),
            ParsedTy::AttrSet(attr) => all(&mut attr.fields.values().chain(&attr.dyn_ty)),
            ParsedTy::Union(members) | ParsedTy::Intersection(members) => all(&mut members.iter()),
            ParsedTy::App { head, args } => all(&mut std::iter::once(head).chain(args)),
            ParsedTy::KeyOp(op) => all(&mut op.args().chain(op.key_set())),
            ParsedTy::Op(op) => all(&mut op.args.iter()),
        }
    }

    pub fn global_vals(&self) -> &HashMap<SmolStr, ParsedTy> {
        &self.global_vals
    }

    /// Return the embedded source for a built-in context by name.
    ///
    /// Known contexts: `"nixos"`, `"home-manager"`.
    /// Note: `"callpackage"` (and other module-derived contexts) are handled
    /// by `load_context_by_name` via alias lookup, not by this function.
    pub fn builtin_context_source(name: &str) -> Option<&'static str> {
        Self::builtin_context(name).map(|(source, _)| source)
    }

    /// A compiled-in context stub and its build-time encoding.
    fn builtin_context(name: &str) -> Option<(&'static str, &'static [u8])> {
        match name {
            "nixos" => Some((NIXOS_CONTEXT_STUBS, NIXOS_CONTEXT_TIXB)),
            "home-manager" => Some((HM_CONTEXT_STUBS, HM_CONTEXT_TIXB)),
            _ => None,
        }
    }

    /// Parse a `.tix` source string as context stubs, loading any type aliases
    /// into `self.aliases` (so they can be referenced by val declarations) and
    /// returning the val declarations as a name→ParsedTy map.
    ///
    /// Top-level `module foo { val config :: ...; }` blocks contribute their
    /// fields as context args as well. When a top-level `val` and a module
    /// field share a name, the top-level `val` wins — it's the more explicit
    /// declaration. When two top-level modules declare the same field name,
    /// the second one wins (`HashMap::insert` semantics).
    ///
    /// Unlike `load_context_by_name` (the `@name` path), this function does
    /// NOT add a lowercase self-reference for the module name. If a user
    /// authoring a custom stub wants `foo :: Foo` in their context, they can
    /// write `val foo :: Foo;` explicitly. The `@name` path retains its
    /// self-reference for nixpkgs compatibility (`pkgs.pkgs`).
    ///
    /// Unlike `load_tix_file`, val declarations are NOT added to `global_vals`
    /// — they represent lambda parameter types for a specific context, not
    /// globally available names.
    pub fn load_context_stubs(
        &mut self,
        source: &str,
    ) -> Result<HashMap<SmolStr, ParsedTy>, Box<dyn std::error::Error>> {
        let file = comment_parser::parse_tix_file(source)?;
        Ok(self.load_context_decls(&file))
    }

    /// `load_context_stubs` for a stub read from `path`, also recording
    /// declaration locations for `textDocument/typeDefinition`.
    pub fn load_context_stubs_with_path(
        &mut self,
        source: &str,
        path: &Path,
    ) -> Result<HashMap<SmolStr, ParsedTy>, Box<dyn std::error::Error>> {
        let file = comment_parser::compiled::parse_tix_path(path, source)?;
        let args = self.load_context_decls(&file);
        self.record_decl_locations(&file.declarations, path);
        Ok(args)
    }

    fn load_context_decls(&mut self, file: &TixDeclFile) -> HashMap<SmolStr, ParsedTy> {
        let mut context_args = HashMap::default();

        // Pre-populate from top-level modules: each `module foo { val x :: ...; }`
        // contributes its fields as context args. `load_declarations` (below) then
        // overlays top-level `val` entries via insert(), which overwrites — giving
        // explicit vals priority when names collide.
        for decl in &file.declarations {
            if let TixDeclaration::Module { declarations, .. } = decl {
                if let ParsedTy::AttrSet(attr) = module_to_attrset(declarations) {
                    for (field_name, field_ref) in &attr.fields {
                        context_args.insert(field_name.clone(), (*field_ref.0).clone());
                    }
                }
            }
        }

        let mut target = ValTarget::ContextMap(&mut context_args);
        self.load_declarations(&file.declarations, &mut target);
        self.load_field_docs(&file.field_docs);
        self.load_field_sources(&file.field_sources);
        context_args
    }

    /// Load context stubs for a named built-in context (e.g. "nixos").
    ///
    /// If `builtin_stubs_dir` is set, checks for `<dir>/<name>.tix` first.
    /// Falls back to the compiled-in minimal stubs if the file doesn't exist
    /// or the override dir isn't set.
    ///
    /// Returns `None` if the name doesn't match any known context.
    /// Returns `Some(Err(...))` if the source fails to parse.
    pub fn load_context_by_name(
        &mut self,
        name: &str,
    ) -> Option<Result<ContextArgs, Box<dyn std::error::Error>>> {
        // Return cached result if available. Context stubs are immutable once
        // loaded, so the parsed args are safe to reuse across files.
        let cache_key = SmolStr::from(name);
        if let Some(cached) = self.cached_context_args.get(&cache_key) {
            return Some(Ok(Arc::clone(cached)));
        }

        // Check override directory first.
        if let Some(ref dir) = self.builtin_stubs_dir {
            let path = dir.join(format!("{name}.tix"));
            if path.is_file() {
                log::debug!("Loading context stubs for @{name} from {}", path.display());
                return Some(match std::fs::read_to_string(&path) {
                    Ok(source) => {
                        let result = self.load_context_stubs_with_path(&source, &path);
                        match result {
                            Ok(args) => {
                                // Context files like nixos.tix declare `val pkgs :: Pkgs;`
                                // — the Pkgs alias may have a corresponding module stub
                                // (pkgs.tix) that needs loading to populate all fields.
                                self.preload_module_stubs_for_context_args(&args);
                                let arc = Arc::new(args);
                                self.cached_context_args.insert(cache_key, Arc::clone(&arc));
                                Ok(arc)
                            }
                            Err(e) => Err(e),
                        }
                    }
                    Err(e) => Err(format!("failed to read {}: {e}", path.display()).into()),
                });
            }
        }

        // Fall back to compiled-in stubs.
        if let Some((source, tixb)) = Self::builtin_context(name) {
            let result = parse_compiled_in(source, tixb)
                .map(|file| self.load_context_decls(&file))
                .map_err(Into::into);
            return Some(match result {
                Ok(args) => {
                    self.preload_module_stubs_for_context_args(&args);
                    let arc = Arc::new(args);
                    self.cached_context_args.insert(cache_key, Arc::clone(&arc));
                    Ok(arc)
                }
                Err(e) => Err(e),
            });
        }

        // Derive context from a module alias: @callpackage -> Pkgs, @lib -> Lib, etc.
        // If the corresponding alias exists as an attrset, extract its fields as
        // context args. This avoids duplicating module declarations in separate
        // context stub files — e.g. `module pkgs { ... }` in lib.tix already
        // defines all the fields that a callPackage-style file would need.
        //
        // Well-known aliases map context names to their canonical alias:
        //   "callpackage" -> "Pkgs" (callPackage-style files get the full package set)
        // For other names, capitalize: "foo" -> "Foo".
        let alias_name = match name {
            "callpackage" => SmolStr::from("Pkgs"),
            other => capitalize(other),
        };

        // If builtin_stubs_dir has a matching module stub, load it first
        // to ensure the alias is fully populated before extracting fields.
        // e.g. @callpackage → Pkgs → module pkgs → pkgs.tix
        self.try_load_module_stub(&alias_name);

        if let Some(ParsedTy::AttrSet(attr)) = self.aliases.get(&alias_name).cloned() {
            let mut context_args = HashMap::default();
            for (field_name, field_ty) in &attr.fields {
                context_args.insert(field_name.clone(), (*field_ty.0).clone());
            }
            // Also map the module name itself to the full alias type. In nixpkgs,
            // `pkgs.pkgs` is a self-reference, so files with `{ pkgs, ... }:`
            // should get `pkgs :: Pkgs`. This overrides the field's own type,
            // which generated stubs may have cut off as `{ ... }`.
            let module_name = SmolStr::from(alias_name.to_ascii_lowercase());
            context_args.insert(
                module_name,
                ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(alias_name.clone())),
            );
            let arc = Arc::new(context_args);
            self.cached_context_args.insert(cache_key, Arc::clone(&arc));
            return Some(Ok(arc));
        }

        None
    }

    /// Best-effort load of a module stub from `builtin_stubs_dir`.
    ///
    /// Given an alias name like `"Pkgs"`, looks for `pkgs.tix` in the stubs
    /// directory. If found and not already loaded, parses it and merges its
    /// declarations into the registry. This is a no-op when `builtin_stubs_dir`
    /// isn't set or the file doesn't exist.
    fn try_load_module_stub(&mut self, alias_name: &SmolStr) {
        if self.loaded_module_stubs.contains(alias_name) {
            return;
        }
        if let Some(ref dir) = self.builtin_stubs_dir {
            let module_name = alias_name.to_ascii_lowercase();
            let module_path = dir.join(format!("{module_name}.tix"));
            match std::fs::read_to_string(&module_path) {
                Ok(source) => match comment_parser::compiled::parse_tix_path(&module_path, &source)
                {
                    Ok(file) => {
                        self.load_tix_file_with_path(&file, &module_path);
                        self.loaded_module_stubs.insert(alias_name.clone());
                    }
                    Err(e) => {
                        log::warn!("Failed to parse {}: {e}", module_path.display())
                    }
                },
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                    log::warn!("Failed to read {}: {e}", module_path.display())
                }
                Err(_) => {} // File doesn't exist — not an error.
            }
        }
    }

    /// Scan context args for type alias references and preload their module
    /// stubs from `builtin_stubs_dir`.
    ///
    /// Context files like `nixos.tix` declare `val pkgs :: Pkgs;` — the `Pkgs`
    /// alias from `lib.tix` only has hand-curated entries, but `pkgs.tix` in
    /// the generated stubs directory has all ~24K nixpkgs attributes. Without
    /// this preloading, `pkgs.` completions only show the hand-curated subset.
    fn preload_module_stubs_for_context_args(&mut self, args: &HashMap<SmolStr, ParsedTy>) {
        // Collect references first to avoid borrow issues.
        let refs: Vec<SmolStr> = args
            .values()
            .filter_map(|ty| match ty {
                ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(name)) => {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect();
        for alias_name in refs {
            self.try_load_module_stub(&alias_name);
        }
    }

    /// Validate the registry's aliases and vals.
    ///
    /// Recursion beneath a list, lambda, or attrset constructor is a valid
    /// recursive type (`type Node = { next: Node | null }`). A cycle with no
    /// constructor on it (`type A = A`, `type A = A | int`, `type A = B; type
    /// B = A`) has no finite meaning and is rejected, as are malformed alias
    /// applications and recursion that changes a parameterized alias's
    /// arguments.
    pub fn validate(&self) -> Result<(), Vec<AliasError>> {
        let mut errors = Vec::new();
        let mut visited = HashMap::<SmolStr, VisitState>::default();

        for name in self.aliases.keys() {
            if self.has_unguarded_cycle(name, 0, &mut visited) {
                errors.push(AliasError::Cycle(name.clone()));
            }
        }

        let lookup = |head: &ParsedTy| self.lookup_head(head);
        let decls = self.aliases.iter().chain(self.global_vals.iter());
        for (decl, ty) in decls {
            for error in ty.app_errors(&lookup) {
                errors.push(AliasError::App {
                    decl: decl.clone(),
                    error,
                });
            }
        }

        for (alias, body) in self.aliases.iter() {
            if let Some(usage) = non_regular_use(alias, body) {
                errors.push(AliasError::NonRegular {
                    alias: alias.clone(),
                    usage,
                });
            }
        }

        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors)
        }
    }

    /// How an application head resolves against this registry. Imports are
    /// resolved per file, so they are unchecked here.
    pub fn lookup_head(&self, head: &ParsedTy) -> comment_parser::HeadLookup<'_> {
        use comment_parser::{HeadLookup, TypeVarValue};
        match head {
            ParsedTy::TyVar(TypeVarValue::Reference(name)) => match self.get(name) {
                Some(body) => HeadLookup::Alias(body),
                None => HeadLookup::Unknown,
            },
            _ => HeadLookup::Unchecked,
        }
    }

    /// DFS cycle detection. `guard_depth` counts the constructors between the
    /// DFS root and the current alias; a back-edge at the same depth as the
    /// alias was entered at is unguarded.
    fn has_unguarded_cycle(
        &self,
        name: &SmolStr,
        guard_depth: usize,
        visited: &mut HashMap<SmolStr, VisitState>,
    ) -> bool {
        match visited.get(name) {
            Some(VisitState::InProgress {
                guard_depth_at_entry,
            }) => {
                return *guard_depth_at_entry == guard_depth;
            }
            Some(VisitState::Done) => return false,
            None => {}
        }

        visited.insert(
            name.clone(),
            VisitState::InProgress {
                guard_depth_at_entry: guard_depth,
            },
        );

        if let Some(body) = self.get(name) {
            for (ref_name, ref_depth) in collect_references_with_depth(body) {
                if self.get(ref_name.as_str()).is_some()
                    && self.has_unguarded_cycle(&ref_name, guard_depth + ref_depth, visited)
                {
                    return true;
                }
            }
        }

        visited.insert(name.clone(), VisitState::Done);
        false
    }
}

/// An invalid alias declaration or use, from [`TypeAliasRegistry::validate`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AliasError {
    /// `type A = A | int`: no constructor between the alias and itself.
    Cycle(SmolStr),
    /// A malformed application in the alias or val `decl`.
    App {
        decl: SmolStr,
        error: comment_parser::AppError,
    },
    /// `type Nest(a) = { next: Nest([a]) }`: each unfolding has new
    /// arguments, so there is no finite type.
    NonRegular { alias: SmolStr, usage: String },
}

impl std::fmt::Display for AliasError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AliasError::Cycle(alias) => write!(f, "`{alias}`: unguarded cyclic type alias"),
            AliasError::App { decl, error } => write!(f, "`{decl}`: {error}"),
            AliasError::NonRegular { alias, usage } => write!(
                f,
                "`{alias}`: recursive use `{usage}` must pass the params unchanged"
            ),
        }
    }
}

/// A use of parameterized alias `alias` in its own `body` whose arguments
/// are not its params in order, rendered as written.
fn non_regular_use(alias: &SmolStr, body: &ParsedTy) -> Option<String> {
    use comment_parser::TypeVarValue;

    let params = body.alias_params();
    if params.is_empty() {
        return None;
    }

    let is_param = |arg: &ParsedTyRef, param: &SmolStr| matches!(&*arg.0, ParsedTy::TyVar(TypeVarValue::Generic(name)) if name == param);
    let mut found = None;
    let mut visit = |ty: &ParsedTy| {
        let ParsedTy::App { head, args } = ty else {
            return;
        };
        let is_self = matches!(&*head.0, ParsedTy::TyVar(TypeVarValue::Reference(n)) if n == alias);
        let regular =
            args.len() == params.len() && args.iter().zip(params).all(|(a, p)| is_param(a, p));
        if is_self && !regular && found.is_none() {
            found = Some(render_app(alias, args, &TypeAliasRegistry::default()));
        }
    };
    walk_parsed(body, &mut visit);
    found
}

/// Visit every node of `ty`.
fn walk_parsed(ty: &ParsedTy, visit: &mut impl FnMut(&ParsedTy)) {
    visit(ty);
    ty.for_each_child(&mut |child| walk_parsed(child, visit));
}

/// The display name of alias `name` applied to `args`: `Name(arg, ...)`.
/// `None` unless every argument is ground: an output type renames
/// variables, so a name spelling one would lie.
pub fn applied_alias_name(
    name: &str,
    args: &[ParsedTyRef],
    registry: &TypeAliasRegistry,
) -> Option<SmolStr> {
    args.iter()
        .all(|arg| arg.0.is_ground())
        .then(|| render_app(name, args, registry).into())
}

/// `Name(arg, ...)` with each argument shown as an output type.
fn render_app(name: &str, args: &[ParsedTyRef], registry: &TypeAliasRegistry) -> String {
    let mut arena = SArena::default();
    let args: Vec<String> = args
        .iter()
        .map(|arg| {
            let ty = parsed_ty_to_snode(&arg.0, registry, &mut arena, 0);
            let ty = arena.intern(ty);
            lang_ty::render(&arena, ty).to_string()
        })
        .collect();
    format!("{name}({})", args.join(", "))
}

#[derive(Debug, Clone, Copy)]
enum VisitState {
    InProgress { guard_depth_at_entry: usize },
    Done,
}

/// Capitalize the first character of a string (e.g. "lib" -> "Lib").
pub fn capitalize(s: &str) -> SmolStr {
    let mut chars = s.chars();
    match chars.next() {
        None => SmolStr::default(),
        Some(first) => {
            let capitalized: String = first.to_uppercase().chain(chars).collect();
            SmolStr::from(capitalized)
        }
    }
}

/// Convert a module's declarations into an open attrset ParsedTy.
/// Val declarations become named fields; nested modules become nested attrset fields.
///
/// Each `val` declaration gets its own scope for generic type variables via
/// `rename_generics`. Without this, `a` in `val id :: a -> a` and `a` in
/// `val warn :: string -> a -> a` would share the same type variable when
/// the module is interned, causing constraints from one field to leak into
/// another.
fn module_to_attrset(declarations: &[TixDeclaration]) -> ParsedTy {
    let mut counter = 0usize;
    module_to_attrset_inner(declarations, &mut counter)
}

fn module_to_attrset_inner(declarations: &[TixDeclaration], counter: &mut usize) -> ParsedTy {
    let mut fields = lang_ty::FieldMap::new();

    for decl in declarations {
        match decl {
            TixDeclaration::ValDecl { name, ty, .. } => {
                // Each val declaration has its own scope for generic type
                // variables. Rename generics with a unique suffix so that
                // e.g. `a` in `val id :: a -> a` is independent from `a`
                // in `val warn :: string -> a -> a`.
                let scoped_ty = ty.rename_generics(&counter.to_string());
                *counter += 1;
                fields.insert(name.clone(), ParsedTyRef::from(scoped_ty));
            }
            TixDeclaration::Module {
                name,
                declarations: nested,
                ..
            } => {
                // Pass counter through so nested module vals also get unique
                // suffixes (avoids collisions between parent and child vals).
                let nested_attrset = module_to_attrset_inner(nested, counter);
                fields.insert(name.clone(), ParsedTyRef::from(nested_attrset));
            }
            // Type aliases inside modules define types but don't add attrset fields.
            TixDeclaration::TypeAlias { .. } => {}
        }
    }

    ParsedTy::AttrSet(AttrSetTy {
        fields,
        dyn_ty: None,
        open: true,
        extras: Default::default(),
    })
}

/// Recursively merge two parsed attrsets. For each field in `new`:
/// - If both old and new have a field and both are `AttrSet`, recurse (nested module merge).
/// - Otherwise, the new field overwrites (last-wins).
///
/// The result is open if either input is open. `dyn_ty` takes new if present, else keeps old.
fn merge_parsed_attrsets(
    old: &AttrSetTy<ParsedTyRef>,
    new: &AttrSetTy<ParsedTyRef>,
) -> AttrSetTy<ParsedTyRef> {
    let mut merged_fields = old.fields.clone();

    for (name, new_ref) in &new.fields {
        let merged_val = match merged_fields.get(name) {
            // Both sides are attrsets — recurse to merge nested modules.
            Some(existing_ref)
                if matches!(existing_ref.0.as_ref(), ParsedTy::AttrSet(_))
                    && matches!(new_ref.0.as_ref(), ParsedTy::AttrSet(_)) =>
            {
                let ParsedTy::AttrSet(existing_inner) = existing_ref.0.as_ref() else {
                    unreachable!()
                };
                let ParsedTy::AttrSet(new_inner) = new_ref.0.as_ref() else {
                    unreachable!()
                };
                ParsedTyRef::from(ParsedTy::AttrSet(merge_parsed_attrsets(
                    existing_inner,
                    new_inner,
                )))
            }
            // Otherwise, new overwrites old.
            _ => new_ref.clone(),
        };
        merged_fields.insert(name.clone(), merged_val);
    }

    AttrSetTy {
        fields: merged_fields,
        dyn_ty: new.dyn_ty.clone().or_else(|| old.dyn_ty.clone()),
        open: old.open || new.open,
        // Annotations can't spell defaults.
        extras: lang_ty::Extras::new(
            old.optional_fields()
                .union(new.optional_fields())
                .cloned()
                .collect(),
            Default::default(),
        ),
    }
}

/// Collect reference names paired with the number of List/Lambda/AttrSet
/// constructors above each occurrence.
fn collect_references_with_depth(ty: &ParsedTy) -> Vec<(SmolStr, usize)> {
    let mut refs = Vec::new();
    collect_references_inner(ty, 0, &mut refs);
    refs
}

fn collect_references_inner(ty: &ParsedTy, depth: usize, refs: &mut Vec<(SmolStr, usize)>) {
    match ty {
        ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(name)) => {
            refs.push((name.clone(), depth));
        }
        ParsedTy::TyVar(comment_parser::TypeVarValue::Generic(_)) => {}
        ParsedTy::Primitive(_) | ParsedTy::StrLit(_) | ParsedTy::Top | ParsedTy::Bottom => {}
        ParsedTy::List(inner) => collect_references_inner(&inner.0, depth + 1, refs),
        ParsedTy::Lambda { param, body } => {
            collect_references_inner(&param.0, depth + 1, refs);
            collect_references_inner(&body.0, depth + 1, refs);
        }
        ParsedTy::AttrSet(attr) => {
            for v in attr.fields.values() {
                collect_references_inner(&v.0, depth + 1, refs);
            }
            if let Some(dyn_ty) = &attr.dyn_ty {
                collect_references_inner(&dyn_ty.0, depth + 1, refs);
            }
        }
        ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
            for m in members {
                collect_references_inner(&m.0, depth, refs);
            }
        }
        // Type-level operators: opaque references have no type alias refs,
        // but Param/Return/FieldAccess may contain them in their inner types.
        ParsedTy::TypeOf(_) | ParsedTy::TypeOfImport(_) | ParsedTy::ImportType(_, _) => {}
        ParsedTy::Param(inner)
        | ParsedTy::Return(inner)
        | ParsedTy::Pred(inner)
        | ParsedTy::Neg(inner) => {
            collect_references_inner(&inner.0, depth, refs);
        }
        ParsedTy::FieldAccess(inner, _) => {
            collect_references_inner(&inner.0, depth, refs);
        }
        ParsedTy::Map { src, mapper, .. } => {
            collect_references_inner(&src.0, depth, refs);
            collect_references_inner(&mapper.0, depth, refs);
        }
        ParsedTy::Op(op) => {
            for arg in &op.args {
                collect_references_inner(&arg.0, depth, refs);
            }
        }
        ParsedTy::Abs { body, .. } => collect_references_inner(&body.0, depth, refs),
        ParsedTy::App { head, args } => {
            collect_references_inner(&head.0, depth, refs);
            for arg in args {
                collect_references_inner(&arg.0, depth, refs);
            }
        }
        ParsedTy::KeyOp(op) => {
            for arg in op.args().chain(op.key_set()) {
                collect_references_inner(&arg.0, depth, refs);
            }
        }
    }
}

// ==============================================================================
// ParsedTy → SNode conversion
// ==============================================================================

/// Convert a `ParsedTy` to `SNode`, resolving type alias references through
/// a `TypeAliasRegistry`. Shared by CLI and LSP code paths.
///
/// `arena` is used to intern child `SRef` nodes. All `SRef` values in the
/// returned `SNode` are valid indices into the same arena.
///
/// A recursive alias is unfolded once: re-entering an alias yields `Named(name, <var>)`, which
/// displays as the alias name. `depth` is a safety net against deep
/// alias chains. Each generic name gets one var per scope (the type, or an
/// alias body); unresolved references become fresh vars.
pub fn parsed_ty_to_snode(
    ty: &ParsedTy,
    registry: &TypeAliasRegistry,
    arena: &mut SArena,
    depth: usize,
) -> lang_ty::SNode {
    let mut st = LowerState::default();
    parsed_ty_to_snode_inner(ty, registry, arena, depth, &mut st)
}

/// Threaded through one `parsed_ty_to_snode` call.
#[derive(Default)]
struct LowerState {
    /// Aliases being unfolded, to stop at back-references.
    in_progress: Vec<SmolStr>,
    /// Var ids of the generics in the current scope.
    generics: HashMap<SmolStr, u32>,
    next_var: u32,
}

impl LowerState {
    fn fresh(&mut self) -> lang_ty::SNode {
        let id = self.next_var;
        self.next_var += 1;
        lang_ty::SNode::TyVar(id)
    }

    fn generic(&mut self, name: &SmolStr) -> lang_ty::SNode {
        if let Some(&id) = self.generics.get(name) {
            return lang_ty::SNode::TyVar(id);
        }
        let id = self.next_var;
        self.next_var += 1;
        self.generics.insert(name.clone(), id);
        lang_ty::SNode::TyVar(id)
    }
}

fn parsed_ty_to_snode_inner(
    ty: &ParsedTy,
    registry: &TypeAliasRegistry,
    arena: &mut SArena,
    depth: usize,
    st: &mut LowerState,
) -> lang_ty::SNode {
    use comment_parser::TypeVarValue;
    use lang_ty::SNode;

    if depth > 20 {
        return st.fresh();
    }

    macro_rules! recurse {
        ($ty:expr) => {
            parsed_ty_to_snode_inner($ty, registry, arena, depth + 1, st)
        };
    }

    match ty {
        ParsedTy::Primitive(p) => SNode::Primitive(*p),
        ParsedTy::StrLit(text) => SNode::StrLit(text.clone(), LitOrigin::Declared),
        ParsedTy::TyVar(TypeVarValue::Reference(name)) => {
            if st.in_progress.contains(name) {
                let hole = {
                    let hole = st.fresh();
                    arena.intern(hole)
                };
                return SNode::Named(name.clone(), hole);
            }
            let Some(alias_body) = registry.get(name) else {
                return st.fresh();
            };
            // A parameterized alias needs arguments.
            if !alias_body.alias_params().is_empty() {
                return st.fresh();
            }

            // The body's generics are its own.
            st.in_progress.push(name.clone());
            let outer = std::mem::take(&mut st.generics);
            let inner = recurse!(alias_body);
            st.generics = outer;
            st.in_progress.pop();

            let inner_ref = arena.intern(inner);
            SNode::Named(name.clone(), inner_ref)
        }
        ParsedTy::TyVar(TypeVarValue::Generic(name)) => st.generic(name),
        ParsedTy::List(inner) => {
            let inner_ty = recurse!(&inner.0);
            SNode::List(arena.intern(inner_ty))
        }
        ParsedTy::Lambda { param, body } => {
            let param_ty = recurse!(&param.0);
            let body_ty = recurse!(&body.0);
            SNode::Lambda {
                param: arena.intern(param_ty),
                body: arena.intern(body_ty),
            }
        }
        ParsedTy::AttrSet(attr) => {
            let fields = attr
                .fields
                .iter()
                .map(|(k, v)| {
                    let field_ty = recurse!(&v.0);
                    (k.clone(), arena.intern(field_ty))
                })
                .collect();
            let dyn_ty = attr.dyn_ty.as_ref().map(|d| {
                let d_ty = recurse!(&d.0);
                arena.intern(d_ty)
            });
            // Annotations can't spell defaults.
            SNode::AttrSet(AttrSetTy {
                fields,
                dyn_ty,
                open: attr.open,
                extras: lang_ty::Extras::new(attr.optional_fields().clone(), Default::default()),
            })
        }
        ParsedTy::Union(members) => SNode::Union(
            members
                .iter()
                .map(|m| {
                    let m_ty = recurse!(&m.0);
                    arena.intern(m_ty)
                })
                .collect(),
        ),
        ParsedTy::Intersection(members) => SNode::Intersection(
            members
                .iter()
                .map(|m| {
                    let m_ty = recurse!(&m.0);
                    arena.intern(m_ty)
                })
                .collect(),
        ),
        ParsedTy::Pred(asserted) => {
            let asserted = recurse!(&asserted.0);
            SNode::Pred(arena.intern(asserted))
        }
        ParsedTy::Neg(inner) => {
            let inner = recurse!(&inner.0);
            SNode::Neg(arena.intern(inner))
        }
        ParsedTy::Map { src, mapper, mods } => {
            let src = recurse!(&src.0);
            let mapper = recurse!(&mapper.0);
            SNode::Map {
                src: arena.intern(src),
                mapper: arena.intern(mapper),
                mods: *mods,
            }
        }
        ParsedTy::App { head, args } => {
            let ParsedTy::TyVar(TypeVarValue::Reference(name)) = &*head.0 else {
                return st.fresh();
            };
            let Some(expanded) = ty.expand_app(&|name| registry.get(name)) else {
                return st.fresh();
            };
            let display = applied_alias_name(name, args, registry);

            // Re-entering the alias: regular recursion shows its name, and
            // non-regular recursion (no finite unfolding) stops.
            if st.in_progress.contains(name) {
                return match display {
                    Some(display) => SNode::Named(display, {
                        let hole = st.fresh();
                        arena.intern(hole)
                    }),
                    None => st.fresh(),
                };
            }

            st.in_progress.push(name.clone());
            let inner = recurse!(&expanded);
            st.in_progress.pop();

            match display {
                Some(display) => SNode::Named(display, arena.intern(inner)),
                None => inner,
            }
        }
        // A parameterized alias's body, its params unknown.
        ParsedTy::Abs { body, .. } => recurse!(&body.0),
        ParsedTy::KeyOp(op) => {
            let lookup = |name: &str| registry.get(name);
            let Some(op) = crate::key_ops::parsed_key_sets(op, &lookup) else {
                return st.fresh();
            };
            SNode::KeyOp(op.map(|arg| {
                let arg = recurse!(&arg.0);
                arena.intern(arg)
            }))
        }
        ParsedTy::Op(op) => SNode::Op(op.map(|arg| {
            let arg = recurse!(&arg.0);
            arena.intern(arg)
        })),
        ParsedTy::Top => SNode::Top,
        ParsedTy::Bottom => SNode::Bottom,
        // Type-level operators are not resolvable at the ParsedTy→SNode level
        // (they require inference context). Degrade to a fresh type variable.
        ParsedTy::TypeOf(_)
        | ParsedTy::TypeOfImport(_)
        | ParsedTy::ImportType(_, _)
        | ParsedTy::Param(_)
        | ParsedTy::Return(_)
        | ParsedTy::FieldAccess(_, _) => st.fresh(),
    }
}

#[cfg(test)]
mod tests {
    // -- compiled-in stubs ----------------------------------------------------

    /// Each compiled-in stub decodes from its build-time encoding; a key
    /// mismatch would fall back to parsing, hundreds of ms per run.
    #[test]
    fn compiled_in_stubs_decode() {
        let stubs = [
            (BUILTIN_STUBS, BUILTIN_STUBS_TIXB),
            (NIXOS_CONTEXT_STUBS, NIXOS_CONTEXT_TIXB),
            (HM_CONTEXT_STUBS, HM_CONTEXT_TIXB),
        ];
        for (source, tixb) in stubs {
            assert!(comment_parser::compiled::decode(tixb, source).is_some());
        }
    }

    // -- frozen context cache -------------------------------------------------

    /// Files checked in parallel share one build of a context type: building
    /// a big one (the NixOS `config`) per thread multiplied `tix check`'s CPU.
    #[test]
    fn frozen_context_built_once_across_threads() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        use std::sync::{Arc, Barrier};

        const THREADS: usize = 8;
        let reg = TypeAliasRegistry::default();
        let ty = ParsedTy::Primitive(lang_ty::PrimitiveTy::Int);
        let builds = AtomicUsize::new(0);
        let barrier = Barrier::new(THREADS);

        std::thread::scope(|s| {
            for _ in 0..THREADS {
                s.spawn(|| {
                    barrier.wait();
                    reg.frozen_context(&ty, || {
                        builds.fetch_add(1, Ordering::SeqCst);
                        std::thread::sleep(std::time::Duration::from_millis(50));
                        let mut arena = lang_ty::scheme::SArena::new();
                        let root = arena
                            .intern(lang_ty::scheme::SNode::Primitive(lang_ty::PrimitiveTy::Int));
                        lang_ty::Owned::new(Arc::new(arena), root).into()
                    });
                });
            }
        });

        assert_eq!(builds.load(Ordering::SeqCst), 1);
    }

    // -- source-roots.txt loading ---------------------------------------------

    /// A pre-baked stubs dir (TIX_BUILTIN_STUBS) must carry its own
    /// source-root mapping: goto-definition on @source annotations needs
    /// `nixpkgs -> store path`, which was previously only registered by the
    /// runtime-generation path (skipped when the env var is set).
    #[test]
    fn builtin_stubs_dir_loads_source_roots_file() {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(
            dir.path().join("source-roots.txt"),
            "# generated by tix stubs generate\nnixpkgs=/nix/store/abc-source\nhome-manager=/nix/store/def-hm\n",
        )
        .unwrap();

        let mut reg = TypeAliasRegistry::default();
        reg.set_builtin_stubs_dir(dir.path().to_path_buf());

        assert_eq!(
            reg.source_roots().get("nixpkgs").map(|p| p.as_path()),
            Some(std::path::Path::new("/nix/store/abc-source"))
        );
        assert_eq!(
            reg.source_roots().get("home-manager").map(|p| p.as_path()),
            Some(std::path::Path::new("/nix/store/def-hm"))
        );
    }

    use super::*;
    use comment_parser::{parse_tix_file, TypeVarValue};
    use lang_ty::SNode;

    #[test]
    fn load_type_alias() {
        let file = parse_tix_file("type Derivation = { name: string };").expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.get("Derivation").is_some());
        assert!(registry.validate().is_ok());
    }

    #[test]
    fn load_val_decl() {
        let file = parse_tix_file("val mkDerivation :: { name: string, ... } -> { name: string };")
            .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.global_vals().get("mkDerivation").is_some());
    }

    #[test]
    fn module_becomes_alias() {
        let file = parse_tix_file(
            r#"
            module lib {
                val id :: a -> a;
                module strings {
                    val concatStringsSep :: string -> [string] -> string;
                }
            }
            "#,
        )
        .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        // "Lib" alias should exist (capitalized from "lib")
        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        match lib_ty {
            ParsedTy::AttrSet(attr) => {
                assert!(attr.fields.contains_key("id"));
                assert!(attr.fields.contains_key("strings"));
                assert!(attr.open);
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn cycle_detection() {
        let file = parse_tix_file(
            r#"
            type A = B;
            type B = A;
            "#,
        )
        .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.validate().is_err());
    }

    /// Recursion under a list/lambda/attrset constructor is a valid
    /// recursive type, not a cycle error.
    #[test]
    fn guarded_cycle_is_valid() {
        let file = parse_tix_file(
            r#"
            type A = [ A | int ];
            type Node = { next: Node | null };
            type X = { y: Y };
            type Y = { x: X | null };
            "#,
        )
        .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.validate().is_ok());
    }

    #[test]
    fn unguarded_union_cycle_is_rejected() {
        let file = parse_tix_file("type A = A | int;").expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.validate().is_err());
    }

    /// A context type is shared across files only if no alias it reaches
    /// resolves against the file being checked.
    #[test]
    fn file_independence_follows_aliases() {
        let stubs = "type Rec = { next: Rec, n: int }; \
                     type Local = { x: typeof foo }; \
                     type Wraps = { inner: Local };";
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&parse_tix_file(stubs).expect("parse error"));
        let reference = |name: &str| ParsedTy::TyVar(TypeVarValue::Reference(name.into()));

        assert!(registry.is_file_independent(&reference("Rec")));
        assert!(!registry.is_file_independent(&reference("Local")));
        assert!(!registry.is_file_independent(&reference("Wraps")));
    }

    /// Each generic name gets its own var; repeats share it.
    #[test]
    fn parsed_ty_to_snode_distinct_generics() {
        let file = parse_tix_file("val f :: a -> b -> a;").expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);
        let mut arena = SArena::new();

        let out = parsed_ty_to_snode(&registry.global_vals()["f"], &registry, &mut arena, 0);
        let root = arena.intern(out);
        assert_eq!(format!("{}", arena.display(root)), "a -> b -> a");
    }

    /// Re-entering a recursive alias stops at the first back-reference,
    /// emitting `Named("A", <hole>)` instead of unfolding 20 levels deep.
    #[test]
    fn parsed_ty_to_snode_recursive_alias_terminates() {
        let file = parse_tix_file("type A = [ A | int ];").expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);
        let mut arena = SArena::new();

        let reference = ParsedTy::TyVar(TypeVarValue::Reference("A".into()));
        let out = parsed_ty_to_snode(&reference, &registry, &mut arena, 0);

        // Named(A, [ A | int ]) where the inner A is Named("A", TyVar) — one
        // level of unfolding only.
        let SNode::Named(_, body) = out else {
            panic!("expected Named, got {out:?}");
        };
        let SNode::List(elem) = &arena[body] else {
            panic!("expected List, got {:?}", arena[body]);
        };
        let elem = *elem;
        let SNode::Union(members) = &arena[elem] else {
            panic!("expected Union, got {:?}", arena[elem]);
        };
        let named = members
            .iter()
            .find_map(|m| match &arena[*m] {
                SNode::Named(name, inner) if name == "A" => Some(*inner),
                _ => None,
            })
            .expect("union should contain Named(A)");
        assert!(
            matches!(arena[named], SNode::TyVar(_)),
            "back-reference should be a hole, got {:?}",
            arena[named]
        );
    }

    #[test]
    fn no_false_cycle() {
        let file = parse_tix_file(
            r#"
            type Derivation = { name: string };
            type Nullable = a | null;
            "#,
        )
        .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(registry.validate().is_ok());
    }

    #[test]
    fn builtin_context_source_known() {
        assert!(TypeAliasRegistry::builtin_context_source("nixos").is_some());
        assert!(TypeAliasRegistry::builtin_context_source("home-manager").is_some());
    }

    #[test]
    fn builtin_context_source_unknown() {
        assert!(TypeAliasRegistry::builtin_context_source("unknown-context").is_none());
    }

    #[test]
    fn load_context_stubs_returns_vals() {
        let mut registry = TypeAliasRegistry::with_builtins();
        let context_args = registry
            .load_context_stubs("val config :: { ... };\nval lib :: Lib;")
            .expect("parse error");

        // Val declarations should be in the returned map, NOT in global_vals.
        assert!(context_args.contains_key("config"));
        assert!(context_args.contains_key("lib"));
        assert!(!registry.global_vals().contains_key("config"));
        assert!(!registry.global_vals().contains_key("lib"));
    }

    #[test]
    fn load_context_stubs_returns_module_fields() {
        // Regression test for issue #6: a top-level `module foo { ... }` in a
        // custom context stub file should contribute its fields as context
        // args, matching the `load_context_by_name` fallback behaviour.
        let mut registry = TypeAliasRegistry::with_builtins();
        let ctx = registry
            .load_context_stubs("module foo { val config :: { bar: string }; val helper :: Lib; }")
            .expect("parse error");

        // Module fields become context args.
        assert!(
            ctx.contains_key("config"),
            "keys: {:?}",
            ctx.keys().collect::<Vec<_>>()
        );
        assert!(ctx.contains_key("helper"));

        // No lowercase self-reference — users who want one write an explicit
        // `val foo :: Foo;`. See `load_context_stubs` docs for rationale.
        assert!(!ctx.contains_key("foo"));

        // Module fields must NOT leak into global_vals.
        assert!(!registry.global_vals().contains_key("config"));
        assert!(!registry.global_vals().contains_key("helper"));

        // The capitalized alias is still registered (existing behaviour).
        assert!(registry.get("Foo").is_some(), "Foo alias should exist");
    }

    #[test]
    fn load_context_stubs_val_overrides_module_field() {
        // Explicit top-level `val`s must win over a module field of the same
        // name — they're more explicit so the user's intent is clearer.
        let mut registry = TypeAliasRegistry::new();
        let ctx = registry
            .load_context_stubs("val config :: int; module extras { val config :: string; }")
            .expect("parse error");
        let got = ctx.get("config").expect("config present");
        // The top-level `val config :: int;` should win over the module field.
        assert!(
            format!("{got:?}").to_lowercase().contains("int"),
            "expected int-typed config, got: {got:?}",
        );
    }

    #[test]
    fn load_context_stubs_explicit_self_reference() {
        // Users who want a self-reference (e.g. `{ pkgs, ... }: pkgs.pkgs` in
        // nixpkgs) opt in by writing a top-level `val`. Here a `module foo`
        // registers the `Foo` alias, and an explicit `val foo :: Foo;` makes
        // `foo` a context arg pointing at that alias.
        let mut registry = TypeAliasRegistry::new();
        let ctx = registry
            .load_context_stubs("module foo { val bar :: int; } val foo :: Foo;")
            .expect("parse error");

        // Module field and explicit self-ref both present.
        assert!(ctx.contains_key("bar"));
        assert!(ctx.contains_key("foo"));

        // The self-reference carries a `TyVar(Reference("Foo"))` so lookups
        // resolve through the alias registry.
        let foo = ctx.get("foo").expect("foo present");
        assert!(
            format!("{foo:?}").contains("Foo"),
            "foo should reference the Foo alias, got: {foo:?}",
        );
    }

    #[test]
    fn load_context_by_name_nixos() {
        let mut registry = TypeAliasRegistry::with_builtins();
        let result = registry.load_context_by_name("nixos");
        assert!(result.is_some(), "nixos context should be known");
        let context_args = result.unwrap().expect("should parse");
        assert!(context_args.contains_key("config"));
        assert!(context_args.contains_key("lib"));
        assert!(context_args.contains_key("pkgs"));
    }

    #[test]
    fn load_context_by_name_unknown() {
        let mut registry = TypeAliasRegistry::new();
        assert!(registry.load_context_by_name("nonexistent").is_none());
    }

    // =========================================================================
    // DocIndex tests
    // =========================================================================

    #[test]
    fn doc_index_decl_doc() {
        let src = "## A configuration type.\ntype Config = { ... };";
        let file = parse_tix_file(src).expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert_eq!(
            registry.docs.decl_doc("Config").map(|s| s.as_str()),
            Some("A configuration type.")
        );
    }

    #[test]
    fn doc_index_val_doc() {
        let src = "## Build a derivation.\nval mkDrv :: { ... } -> { ... };";
        let file = parse_tix_file(src).expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert_eq!(
            registry.docs.decl_doc("mkDrv").map(|s| s.as_str()),
            Some("Build a derivation.")
        );
    }

    #[test]
    fn doc_index_field_doc() {
        let src = r#"
            type Config = {
                ## Whether to enable.
                enable: bool,
                ...
            };
        "#;
        let file = parse_tix_file(src).expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let path = vec![SmolStr::from("enable")];
        assert_eq!(
            registry.docs.field_doc("Config", &path).map(|s| s.as_str()),
            Some("Whether to enable.")
        );
    }

    #[test]
    fn doc_index_nested_field_doc() {
        let src = r#"
            type Config = {
                ## Services section.
                services: {
                    ## Enable SSH.
                    enable: bool,
                    ...
                },
                ...
            };
        "#;
        let file = parse_tix_file(src).expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let path = vec![SmolStr::from("services")];
        assert_eq!(
            registry.docs.field_doc("Config", &path).map(|s| s.as_str()),
            Some("Services section.")
        );

        let path = vec![SmolStr::from("services"), SmolStr::from("enable")];
        assert_eq!(
            registry.docs.field_doc("Config", &path).map(|s| s.as_str()),
            Some("Enable SSH.")
        );
    }

    #[test]
    fn doc_index_module_val_becomes_field_doc() {
        let src = r#"
            module lib {
                ## Identity function.
                val id :: a -> a;
            }
        "#;
        let file = parse_tix_file(src).expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let path = vec![SmolStr::from("id")];
        assert_eq!(
            registry.docs.field_doc("Lib", &path).map(|s| s.as_str()),
            Some("Identity function.")
        );
    }

    // =========================================================================
    // Module merging tests
    // =========================================================================

    #[test]
    fn module_merge_across_files() {
        let file1 = parse_tix_file(
            r#"
            module lib {
                val id :: a -> a;
            }
            "#,
        )
        .expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                val const :: a -> b -> a;
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        match lib_ty {
            ParsedTy::AttrSet(attr) => {
                assert!(
                    attr.fields.contains_key("id"),
                    "should keep field from first file"
                );
                assert!(
                    attr.fields.contains_key("const"),
                    "should have field from second file"
                );
                assert!(attr.open);
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn module_merge_nested() {
        let file1 = parse_tix_file(
            r#"
            module lib {
                module strings {
                    val concatStringsSep :: string -> [string] -> string;
                }
            }
            "#,
        )
        .expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                module strings {
                    val splitString :: string -> string -> [string];
                }
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        let ParsedTy::AttrSet(lib_attr) = lib_ty else {
            panic!("expected AttrSet, got: {lib_ty:?}")
        };

        let strings_ref = lib_attr
            .fields
            .get("strings")
            .expect("strings field should exist");
        let ParsedTy::AttrSet(strings_attr) = strings_ref.0.as_ref() else {
            panic!("expected nested AttrSet for strings")
        };

        assert!(
            strings_attr.fields.contains_key("concatStringsSep"),
            "should keep field from first file"
        );
        assert!(
            strings_attr.fields.contains_key("splitString"),
            "should have field from second file"
        );
    }

    #[test]
    fn module_merge_field_override() {
        let file1 = parse_tix_file(
            r#"
            module lib {
                val id :: a -> a;
            }
            "#,
        )
        .expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                val id :: int -> int;
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        let ParsedTy::AttrSet(attr) = lib_ty else {
            panic!("expected AttrSet")
        };

        // The second file's type should win (last-wins for non-attrset fields).
        let id_ref = attr.fields.get("id").expect("id field should exist");
        match id_ref.0.as_ref() {
            ParsedTy::Lambda { param, .. } => {
                assert!(
                    matches!(param.0.as_ref(), ParsedTy::Primitive(_)),
                    "second file's `int -> int` should overwrite first file's `a -> a`"
                );
            }
            other => panic!("expected Lambda for id, got: {other:?}"),
        }
    }

    #[test]
    fn module_merge_over_type_alias() {
        let file1 = parse_tix_file("type Lib = int;").expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                val id :: a -> a;
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        // Module should overwrite the non-attrset alias entirely.
        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        assert!(
            matches!(lib_ty, ParsedTy::AttrSet(_)),
            "module should overwrite non-attrset alias, got: {lib_ty:?}"
        );
    }

    #[test]
    fn module_merge_preserves_docs_from_both_files() {
        let file1 = parse_tix_file(
            r#"
            ## The standard library.
            module lib {
                ## Identity function.
                val id :: a -> a;
            }
            "#,
        )
        .expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                ## Constant function.
                val const :: a -> b -> a;
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        // Types from both files should be present.
        let lib_ty = registry.get("Lib").expect("Lib alias should exist");
        let ParsedTy::AttrSet(attr) = lib_ty else {
            panic!("expected AttrSet, got: {lib_ty:?}")
        };
        assert!(attr.fields.contains_key("id"));
        assert!(attr.fields.contains_key("const"));

        // Docs from file1 should survive the merge.
        let id_path = vec![SmolStr::from("id")];
        assert_eq!(
            registry.docs.field_doc("Lib", &id_path).map(|s| s.as_str()),
            Some("Identity function."),
            "doc from first file should survive module merge"
        );

        // Docs from file2 should also be present.
        let const_path = vec![SmolStr::from("const")];
        assert_eq!(
            registry
                .docs
                .field_doc("Lib", &const_path)
                .map(|s| s.as_str()),
            Some("Constant function."),
            "doc from second file should be added"
        );

        // The decl doc for the module itself — file2 has no module-level doc,
        // so file1's doc should still be there.
        assert_eq!(
            registry.docs.decl_doc("Lib").map(|s| s.as_str()),
            Some("The standard library."),
            "module-level decl doc from first file should survive"
        );
    }

    #[test]
    fn module_merge_nested_preserves_docs() {
        let file1 = parse_tix_file(
            r#"
            module lib {
                module strings {
                    ## Join strings with a separator.
                    val concatStringsSep :: string -> [string] -> string;
                }
            }
            "#,
        )
        .expect("parse file1");
        let file2 = parse_tix_file(
            r#"
            module lib {
                module strings {
                    ## Split a string by delimiter.
                    val splitString :: string -> string -> [string];
                }
            }
            "#,
        )
        .expect("parse file2");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file1);
        registry.load_tix_file(&file2);

        let concat_path = vec![SmolStr::from("strings"), SmolStr::from("concatStringsSep")];
        assert_eq!(
            registry
                .docs
                .field_doc("Lib", &concat_path)
                .map(|s| s.as_str()),
            Some("Join strings with a separator."),
            "nested doc from first file should survive merge"
        );

        let split_path = vec![SmolStr::from("strings"), SmolStr::from("splitString")];
        assert_eq!(
            registry
                .docs
                .field_doc("Lib", &split_path)
                .map(|s| s.as_str()),
            Some("Split a string by delimiter."),
            "nested doc from second file should be added"
        );
    }

    // =========================================================================
    // Context derivation from module aliases
    // =========================================================================

    #[test]
    fn load_context_by_name_callpackage() {
        // The built-in stubs define `module pkgs { ... }` which creates a `Pkgs` alias.
        // `@callpackage` should derive context args from that alias's fields.
        let mut registry = TypeAliasRegistry::with_builtins();
        let result = registry.load_context_by_name("callpackage");
        assert!(result.is_some(), "@callpackage context should be resolved");
        let context_args = result.unwrap().expect("should parse");
        assert!(
            context_args.contains_key("lib"),
            "Pkgs module should have a `lib` field"
        );
        assert!(
            context_args.contains_key("stdenv"),
            "Pkgs module should have a `stdenv` field"
        );
        assert!(
            context_args.contains_key("fetchurl"),
            "Pkgs module should have a `fetchurl` field"
        );
        assert!(
            context_args.contains_key("mkDerivation"),
            "Pkgs module should have a `mkDerivation` field"
        );
    }

    #[test]
    fn load_context_by_name_derives_from_module() {
        // Any module alias can be used as a context source: @foo -> Foo.
        let file = parse_tix_file(
            r#"
            module mycontext {
                val config :: { ... };
                val helper :: string -> int;
            }
            "#,
        )
        .expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let result = registry.load_context_by_name("mycontext");
        assert!(
            result.is_some(),
            "@mycontext should resolve to Mycontext alias"
        );
        let context_args = result.unwrap().expect("should parse");
        assert!(context_args.contains_key("config"));
        assert!(context_args.contains_key("helper"));
    }

    #[test]
    fn load_context_by_name_non_attrset_alias_ignored() {
        // If the capitalized name exists but is NOT an attrset, don't use it.
        let file = parse_tix_file("type Foo = int;").expect("parse error");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(
            registry.load_context_by_name("foo").is_none(),
            "non-attrset alias should not be used as context"
        );
    }

    #[test]
    fn custom_system_context_resolves_via_stubs_dir() {
        // A `tix stubs generate module`-style output landing in
        // builtin_stubs_dir should be picked up by `@flake-parts`
        // automatically, with no changes to the resolution logic.
        let tmp =
            std::env::temp_dir().join(format!("tix_test_custom_system_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);

        // Mirror what `tix stubs generate module --name flake-parts ...`
        // would emit: a type alias plus a handful of context vals.
        std::fs::write(
            tmp.join("flake-parts.tix"),
            r#"
            type FlakePartsConfig = {
                deploy: { hosts: { _: string } },
                ...
            };
            val config :: FlakePartsConfig;
            val inputs :: { ... };
            val self :: { ... };
            "#,
        )
        .expect("write flake-parts.tix");

        let mut registry = TypeAliasRegistry::with_builtins();
        registry.set_builtin_stubs_dir(tmp.clone());

        let result = registry.load_context_by_name("flake-parts");
        assert!(
            result.is_some(),
            "@flake-parts should resolve via flake-parts.tix in stubs dir"
        );
        let context_args = result.unwrap().expect("should parse");

        assert!(
            context_args.contains_key("config"),
            "custom system should contribute `config` context arg"
        );
        assert!(context_args.contains_key("inputs"));
        assert!(context_args.contains_key("self"));

        // `config` should reference FlakePartsConfig alias.
        match &context_args["config"] {
            ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(name)) => {
                assert_eq!(name.as_str(), "FlakePartsConfig");
            }
            other => panic!("expected FlakePartsConfig reference, got: {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn callpackage_context_loads_module_stub_from_builtin_stubs_dir() {
        // When builtin_stubs_dir contains pkgs.tix, @callpackage should
        // pick up packages defined there (not just the hand-curated builtins).
        let tmp =
            std::env::temp_dir().join(format!("tix_test_callpackage_stubs_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);
        std::fs::write(
            tmp.join("pkgs.tix"),
            r#"
            type Derivation = { name: string, system: string, ... };
            module pkgs {
                val emilua :: Derivation;
                val gperf :: Derivation;
            }
            "#,
        )
        .expect("write pkgs.tix");

        let mut registry = TypeAliasRegistry::with_builtins();
        registry.set_builtin_stubs_dir(tmp.clone());

        let result = registry.load_context_by_name("callpackage");
        assert!(result.is_some(), "@callpackage should resolve via pkgs.tix");
        let context_args = result.unwrap().expect("should parse");

        assert!(
            context_args.contains_key("emilua"),
            "emilua should be in callpackage context"
        );
        assert!(
            context_args.contains_key("gperf"),
            "gperf should be in callpackage context"
        );

        // Verify the types are Derivation references, not bare type vars.
        match &context_args["emilua"] {
            ParsedTy::TyVar(comment_parser::TypeVarValue::Reference(name)) => {
                assert_eq!(name.as_str(), "Derivation");
            }
            other => panic!("expected Derivation reference, got: {other:?}"),
        }

        // Clean up.
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn context_file_preloads_referenced_module_stubs() {
        // When a context file (e.g. nixos.tix) declares `val pkgs :: Pkgs;`,
        // the module stub pkgs.tix should be loaded so that Pkgs has all fields.
        let tmp =
            std::env::temp_dir().join(format!("tix_test_context_preload_{}", std::process::id()));
        let _ = std::fs::create_dir_all(&tmp);

        // Write a context file that references Pkgs.
        std::fs::write(
            tmp.join("myctx.tix"),
            r#"
            val pkgs :: Pkgs;
            val lib :: Lib;
            "#,
        )
        .expect("write myctx.tix");

        // Write a pkgs module stub with extra packages.
        std::fs::write(
            tmp.join("pkgs.tix"),
            r#"
            module pkgs {
                val gh :: { name: string, ... };
                val ripgrep :: { name: string, ... };
            }
            "#,
        )
        .expect("write pkgs.tix");

        let mut registry = TypeAliasRegistry::with_builtins();
        registry.set_builtin_stubs_dir(tmp.clone());

        let result = registry.load_context_by_name("myctx");
        assert!(result.is_some(), "@myctx should resolve from file");
        let context_args = result.unwrap().expect("should parse");

        // pkgs should be typed as Pkgs.
        assert!(
            context_args.contains_key("pkgs"),
            "pkgs should be in context"
        );

        // Verify that the Pkgs alias now contains fields from pkgs.tix.
        match registry.aliases.get(&SmolStr::from("Pkgs")) {
            Some(ParsedTy::AttrSet(attr)) => {
                assert!(
                    attr.fields.contains_key("gh"),
                    "Pkgs alias should contain 'gh' from pkgs.tix, fields: {:?}",
                    attr.fields.keys().collect::<Vec<_>>()
                );
                assert!(
                    attr.fields.contains_key("ripgrep"),
                    "Pkgs alias should contain 'ripgrep' from pkgs.tix"
                );
            }
            other => panic!("expected Pkgs to be an AttrSet, got: {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }

    // =========================================================================
    // DeclLocation tracking tests
    // =========================================================================

    #[test]
    fn alias_location_tracked() {
        let stub = "type Derivation = { name: string };";
        let file = parse_tix_file(stub).expect("parse error");
        let path = std::path::PathBuf::from("/tmp/test_alias_loc.tix");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file_with_path(&file, &path);

        let locs = registry.decl_locations("Derivation");
        assert_eq!(locs.len(), 1, "should have exactly one location");
        assert_eq!(locs[0].file_path, path);
        assert_eq!(locs[0].span, (0, stub.len()));
    }

    #[test]
    fn module_alias_location_tracked() {
        let stub = "module lib { val id :: a -> a; }";
        let file = parse_tix_file(stub).expect("parse error");
        let path = std::path::PathBuf::from("/tmp/test_module_loc.tix");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file_with_path(&file, &path);

        // Module "lib" generates alias "Lib".
        let locs = registry.decl_locations("Lib");
        assert_eq!(locs.len(), 1, "module alias should have one location");
        assert_eq!(locs[0].file_path, path);
        assert_eq!(locs[0].span, (0, stub.len()));
    }

    /// Regression: context stubs from the override dir recorded no
    /// locations, so go-to-type-definition on `config` found nothing.
    #[test]
    fn context_stub_location_tracked() {
        let tmp = std::env::temp_dir().join("tix_test_context_stub_location");
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();
        let path = tmp.join("nixos.tix");
        std::fs::write(
            &path,
            "type NixosConfig = { ... };\nval config :: NixosConfig;\n",
        )
        .unwrap();

        let mut registry = TypeAliasRegistry::new();
        registry.set_builtin_stubs_dir(tmp.clone());
        registry.load_context_by_name("nixos").unwrap().unwrap();

        let locs = registry.decl_locations("NixosConfig");
        assert_eq!(locs.len(), 1, "NixosConfig should have one location");
        assert_eq!(locs[0].file_path, path);

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn builtin_stubs_have_no_location() {
        let registry = TypeAliasRegistry::with_builtins();
        // "Lib" is defined in the compiled-in stubs — no file path.
        assert!(
            registry.decl_locations("Lib").is_empty(),
            "compiled-in stubs should not have locations"
        );
    }

    #[test]
    fn load_tix_file_without_path_has_no_location() {
        let stub = "type Foo = int;";
        let file = parse_tix_file(stub).expect("parse error");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        assert!(
            registry.decl_locations("Foo").is_empty(),
            "load_tix_file should not record locations"
        );
    }

    #[test]
    fn multiple_stubs_accumulate_locations() {
        let stub_a = "module pkgs { val hello :: string; }";
        let stub_b = "module pkgs { val gcc :: string; }";
        let file_a = parse_tix_file(stub_a).expect("parse a");
        let file_b = parse_tix_file(stub_b).expect("parse b");
        let path_a = std::path::PathBuf::from("/tmp/a.tix");
        let path_b = std::path::PathBuf::from("/tmp/b.tix");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file_with_path(&file_a, &path_a);
        registry.load_tix_file_with_path(&file_b, &path_b);

        let locs = registry.decl_locations("Pkgs");
        assert_eq!(locs.len(), 2, "should accumulate locations from both stubs");
        assert_eq!(locs[0].file_path, path_a);
        assert_eq!(locs[1].file_path, path_b);
    }

    #[test]
    fn val_location_tracked() {
        let stub = "val mkDerivation :: { name: string } -> int;";
        let file = parse_tix_file(stub).expect("parse error");
        let path = std::path::PathBuf::from("/tmp/test_val_loc.tix");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file_with_path(&file, &path);

        let locs = registry.decl_locations("mkDerivation");
        assert_eq!(locs.len(), 1, "val declaration should have one location");
        assert_eq!(locs[0].file_path, path);
        assert_eq!(locs[0].span, (0, stub.len()));
    }

    #[test]
    fn module_nested_val_location_tracked() {
        let stub = "module lib { val id :: a -> a; }";
        let file = parse_tix_file(stub).expect("parse error");
        let path = std::path::PathBuf::from("/tmp/test_nested_val_loc.tix");

        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file_with_path(&file, &path);

        // The nested val "id" should be tracked.
        let locs = registry.decl_locations("id");
        assert_eq!(locs.len(), 1, "nested val should have one location");
        assert_eq!(locs[0].file_path, path);
    }

    #[test]
    fn builtin_stubs_dir_loads_lib() {
        // When builtin_stubs_dir contains lib.tix, set_builtin_stubs_dir
        // should reload it with path tracking so go-to-def works.
        let tmp = std::env::temp_dir().join("tix_test_builtin_stubs_dir_loads_lib");
        let _ = std::fs::create_dir_all(&tmp);

        // Write a minimal lib.tix that mirrors the compiled-in stubs' structure.
        let lib_stub = "module lib { val id :: a -> a; }";
        std::fs::write(tmp.join("lib.tix"), lib_stub).expect("write lib.tix");

        let mut registry = TypeAliasRegistry::with_builtins();

        // Before setting the dir, compiled-in stubs have no locations.
        assert!(
            registry.decl_locations("Lib").is_empty(),
            "compiled-in stubs should not have locations before set_builtin_stubs_dir"
        );

        registry.set_builtin_stubs_dir(tmp.clone());

        // After setting the dir, lib.tix should be reloaded with path tracking.
        let lib_path = tmp.join("lib.tix");
        let locs = registry.decl_locations("Lib");
        assert!(
            !locs.is_empty(),
            "Lib should have locations after set_builtin_stubs_dir"
        );
        assert_eq!(locs[0].file_path, lib_path);

        // Val declarations inside the module should also be tracked.
        let id_locs = registry.decl_locations("id");
        assert!(
            !id_locs.is_empty(),
            "nested val 'id' should have locations after set_builtin_stubs_dir"
        );
        assert_eq!(id_locs[0].file_path, lib_path);

        // Clean up.
        let _ = std::fs::remove_dir_all(&tmp);
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use comment_parser::{parse_tix_file, TixDeclaration};
    use lang_ty::hegel_gen::raw_tys;
    use lang_ty::raw_ty::{intern_raw, RawTy};
    use lang_ty::{OutputTy, TyRef, TypeArena};

    const DEPTH: u32 = 4;

    /// Types the printer can express in `.tix` syntax: no negation (`~` has
    /// no grammar rule), no `Named` (prints only the alias name), no `Uri`
    /// (no keyword), and no type variables (var ids are not preserved).
    fn printable(raw: &RawTy) -> bool {
        !raw.contains_neg() && !raw.contains_named() && raw.free_type_vars().is_empty()
    }

    /// `parsed` lowered, rendered into `arena`.
    fn lower_display(
        parsed: &ParsedTy,
        registry: &TypeAliasRegistry,
        arena: &mut TypeArena,
    ) -> TyRef {
        let mut nodes = SArena::new();
        let node = parsed_ty_to_snode(parsed, registry, &mut nodes, 0);
        let node = nodes.intern(node);
        let shown = lang_ty::render(&nodes, node);
        lang_ty::import_from_arena(arena, &shown.arena, shown.root, &mut Default::default())
    }

    fn parse_val(src: &str) -> Option<ParsedTy> {
        let file = parse_tix_file(src).ok()?;
        file.declarations.into_iter().find_map(|d| match d {
            TixDeclaration::ValDecl { ty, .. } => Some(ty),
            _ => None,
        })
    }

    #[hegel::test]
    fn printed_type_parses(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&raw));
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, &raw);
        let printed = arena.display(root).to_string();
        let src = format!("val x :: {printed};");
        assert!(parse_val(&src).is_some(), "failed to parse: {src}");
    }

    /// Splice a self-reference into a printed type. Guarded: under a list
    /// constructor, so the alias is a valid recursive type. Unguarded: at
    /// the top level of a union, which `validate()` must reject.
    #[derive(Clone, Copy, Debug)]
    enum SelfRef {
        Guarded,
        Unguarded,
    }

    fn recursive_alias_src(printed: &str, self_ref: SelfRef) -> String {
        match self_ref {
            SelfRef::Guarded => format!("type Rec = [ Rec | ({printed}) ];"),
            SelfRef::Unguarded => format!("type Rec = Rec | ({printed});"),
        }
    }

    /// Any printable type spliced into a recursive alias: `validate()`
    /// classifies it by guardedness, output conversion terminates, and
    /// inference through an annotation never panics or loops.
    #[hegel::test]
    fn recursive_alias_never_panics(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&raw));
        let self_ref = tc.draw(hegel::generators::sampled_from(vec![
            SelfRef::Guarded,
            SelfRef::Unguarded,
        ]));

        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, &raw);
        let printed = arena.display(root).to_string();
        let src = recursive_alias_src(&printed, self_ref);
        let file = parse_tix_file(&src).unwrap_or_else(|e| panic!("failed to parse {src}: {e}"));
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let valid = registry.validate().is_ok();
        assert_eq!(valid, matches!(self_ref, SelfRef::Guarded), "src: {src}");

        let reference = ParsedTy::TyVar(comment_parser::TypeVarValue::Reference("Rec".into()));
        let _ = parsed_ty_to_snode(&reference, &registry, &mut SArena::new(), 0);

        let nix = "let /** type: x :: Rec */ x = null; in x";
        let _ = crate::check_source_with_aliases(nix, &registry);
    }

    /// `param -> _ is asserted` survives print → parse → lower. Params are
    /// variable-free here (see `printable`), so the subject is always `_`.
    #[hegel::test]
    fn predicate_print_parse_roundtrip(tc: hegel::TestCase) {
        let param = tc.draw(raw_tys(DEPTH));
        let asserted = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&param) && printable(&asserted));

        let mut arena = TypeArena::new();
        let param = intern_raw(&mut arena, &param);
        let asserted = intern_raw(&mut arena, &asserted);
        let body = arena.intern(OutputTy::Pred(asserted));
        let root = arena.intern(OutputTy::Lambda { param, body });
        let root = arena.normalize_set_ops(root);
        let printed = arena.display(root).to_string();

        let src = format!("val p :: {printed};");
        let parsed = parse_val(&src).unwrap_or_else(|| panic!("failed to parse: {src}"));
        let registry = TypeAliasRegistry::new();
        let back = lower_display(&parsed, &registry, &mut arena);
        let back = arena.normalize_set_ops(back);

        assert_eq!(
            root,
            back,
            "printed: {printed}\nreparsed: {}",
            arena.display(back)
        );
    }

    /// Uses of a stubbed `p` that involve no narrowing and no lambda, so a
    /// predicate return type must check exactly like `bool`.
    const BOOL_USES: &[&str] = &[
        "p 1",
        "if p null then 1 else 2",
        "p 1 && true",
        "[ (p 1) true ]",
        "!(p 1)",
        // Errors whose message names no type variable: their numbering
        // differs between the two stubs.
        "p 1 + 1",
        "builtins.length (p 1)",
    ];

    /// Root type, or the diagnostic, of `nix` checked against `tix` stubs.
    fn outcome(tix: &str, nix: &str) -> String {
        let file = parse_tix_file(tix).unwrap_or_else(|e| panic!("failed to parse {tix}: {e}"));
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let (module, result) = crate::tests::check_str_with_aliases(nix, &registry);
        match result {
            Ok(inference) => {
                let root = inference.expr_ty(module.entry_expr).expect("root type");
                root.arena.display(root.root).to_string()
            }
            Err(diagnostic) => format!("error: {}", diagnostic.kind),
        }
    }

    /// For subtyping, `a -> a is T` is `a -> bool` whatever `T` is.
    #[hegel::test]
    fn predicate_checks_like_bool(tc: hegel::TestCase) {
        let asserted = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&asserted));
        let nix = tc.draw(hegel::generators::sampled_from(BOOL_USES.to_vec()));

        let mut arena = TypeArena::new();
        let asserted = intern_raw(&mut arena, &asserted);
        let asserted = arena.display(asserted).to_string();

        let as_pred = outcome(&format!("val p :: a -> a is ({asserted});"), nix);
        let as_bool = outcome("val p :: a -> bool;", nix);

        assert_eq!(as_pred, as_bool, "asserted: {asserted}, nix: {nix}");
    }

    /// Applications of `f :: T -> T` to assorted values.
    const ENDO_USES: &[&str] = &[
        "f 1",
        "f null",
        "f \"s\"",
        "f [ 1 ]",
        "f { a = 1; }",
        "f (x: x)",
    ];

    /// A parameterized alias checks like its expansion.
    #[hegel::test]
    fn alias_application_checks_like_expansion(tc: hegel::TestCase) {
        let arg = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&arg));
        let nix = tc.draw(hegel::generators::sampled_from(ENDO_USES.to_vec()));

        let mut arena = TypeArena::new();
        let arg = intern_raw(&mut arena, &arg);
        let arg = arena.display(arg).to_string();

        let applied = outcome(
            &format!("type Endo(t) = t -> t; val f :: Endo({arg});"),
            nix,
        );
        let expanded = outcome(&format!("val f :: ({arg}) -> ({arg});"), nix);

        assert_eq!(applied, expanded, "arg: {arg}, nix: {nix}");
    }

    #[hegel::test]
    fn print_parse_roundtrip(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        tc.assume(printable(&raw));
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, &raw);
        let root = arena.normalize_set_ops(root);
        let printed = arena.display(root).to_string();

        let src = format!("val x :: {printed};");
        let parsed = parse_val(&src).unwrap_or_else(|| panic!("failed to parse: {src}"));
        let registry = TypeAliasRegistry::new();
        // Lower into the same arena: it is hash-consed, so equal structure
        // means equal TyRef. (Set-op order after normalization depends on
        // TyRef indices, so a cross-arena comparison would be order-sensitive.)
        let back = lower_display(&parsed, &registry, &mut arena);
        let back = arena.normalize_set_ops(back);

        assert_eq!(
            root,
            back,
            "printed: {printed}\nreparsed: {}",
            arena.display(back)
        );
    }
}
