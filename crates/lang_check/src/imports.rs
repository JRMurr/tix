// ==============================================================================
// Import Resolution
// ==============================================================================
//
// Lowering records every import site (`import`, `builtins.import`,
// `callPackage`, annotation `import("..").T` / `typeof import(..)`) with its
// path as written. `import_table` resolves them once per file against the
// file's directory, to one canonical path key; `tix check`, `tix inspect`
// and the LSP all consume that table. Types come from a caller-provided
// lookup: targets without one default to ⊤ (the generic `import :: a -> b`).
//
// For `callPackage`, the target file's root type is a function (the package
// derivation). Since callPackage applies the dependency-injection argument, we
// peel one Lambda layer to get the return type.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap as HashMap;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use comment_parser::{ParsedTy, ParsedTyRef, TypeVarValue};
use lang_ast::imports::{AnnotationAnchor, ImportCallee, ImportKind};
use lang_ast::nameres::ResolveResult;
use lang_ast::{ExprId, Module, NameId, NameResolution};
use lang_ty::{AttrSetTy, OutputTy, OwnedTy, TypeArena};
use smol_str::SmolStr;

use crate::aliases::{parsed_ty_to_output_ty, TypeAliasRegistry};

// ==============================================================================
// Import Table
// ==============================================================================

/// A module's import sites resolved against its directory.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct ImportTable {
    /// `import` (of the builtin) and `callPackage` sites.
    pub values: Vec<ValueImport>,
    /// `import <...>` sites: the application and the path as written.
    pub angle_bracket: Vec<(ExprId, SmolStr)>,
    /// Annotation imports, one per path as written.
    pub types: Vec<TypeImport>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueImport {
    /// `ImportKind::Import` or `ImportKind::CallPackage`.
    pub kind: ImportKind,
    pub target: PathBuf,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeImport {
    /// The path as written; annotations look their imports up by it.
    pub written: SmolStr,
    pub target: PathBuf,
    /// Written as `typeof import(...)`: needs the target's signature, not
    /// just its type exports.
    pub needs_signature: bool,
    /// Where the first annotation naming the path is written.
    pub anchor: AnnotationAnchor,
}

impl TypeImport {
    /// The expression diagnostics about this import attach to: the
    /// annotated binding's value, the annotated expression, or the module's
    /// entry for inline aliases.
    pub fn at_expr(&self, module: &Module, binding_exprs: &HashMap<NameId, ExprId>) -> ExprId {
        match self.anchor {
            AnnotationAnchor::Expr(expr) => expr,
            AnnotationAnchor::Name(name) => binding_exprs
                .get(&name)
                .copied()
                .unwrap_or(module.entry_expr),
            AnnotationAnchor::File => module.entry_expr,
        }
    }
}

impl ImportTable {
    /// Every distinct target file, values first.
    pub fn targets(&self) -> Vec<PathBuf> {
        let mut seen = rustc_hash::FxHashSet::default();
        let values = self.values.iter().map(|v| &v.target);
        let types = self.types.iter().map(|t| &t.target);
        values
            .chain(types)
            .filter(|p| seen.insert(*p))
            .cloned()
            .collect()
    }

    /// Import sub-expressions (application, callee, path literal) → target,
    /// for go-to-definition.
    pub fn nav_targets(&self) -> HashMap<ExprId, PathBuf> {
        let mut targets = HashMap::default();
        for value in &self.values {
            let exprs = match value.kind {
                ImportKind::Import { apply, callee, arg } => [apply, callee, arg],
                ImportKind::CallPackage { outer, inner, arg } => [outer, inner, arg],
                ImportKind::Type(_) | ImportKind::TypeOf(_) => continue,
            };
            for expr in exprs {
                targets.insert(expr, value.target.clone());
            }
        }
        targets
    }
}

/// Resolve `module`'s import sites against `base_dir`. An `import` whose
/// callee is shadowed is skipped, as is a directory without `default.nix`.
pub fn import_table(module: &Module, name_res: &NameResolution, base_dir: &Path) -> ImportTable {
    let mut table = ImportTable::default();
    let mut type_index: HashMap<&str, usize> = HashMap::default();

    for site in &module.imports {
        if let ImportKind::Import { apply, .. } = site.kind {
            if !is_builtin_import(module, name_res, &site.kind) {
                continue;
            }
            // TODO: resolve via NIX_PATH
            if site.path.starts_with('<') {
                table.angle_bracket.push((apply, site.path.clone()));
                continue;
            }
        }
        if site.path.starts_with('<') {
            continue;
        }

        let (anchor, needs_signature) = match site.kind {
            ImportKind::Type(anchor) => (anchor, false),
            ImportKind::TypeOf(anchor) => (anchor, true),
            kind => {
                if let Some(target) = canonical_path(base_dir, &site.path) {
                    table.values.push(ValueImport { kind, target });
                }
                continue;
            }
        };

        if let Some(&i) = type_index.get(site.path.as_str()) {
            table.types[i].needs_signature |= needs_signature;
            continue;
        }
        let Some(target) = canonical_path(base_dir, &site.path) else {
            continue;
        };
        type_index.insert(&site.path, table.types.len());
        table.types.push(TypeImport {
            written: site.path.clone(),
            target,
            needs_signature,
            anchor,
        });
    }

    table
}

/// Whether an `import` site's callee is the builtin (not shadowed).
fn is_builtin_import(module: &Module, name_res: &NameResolution, kind: &ImportKind) -> bool {
    let (expr, builtin) = match kind.import_callee(module) {
        Some(ImportCallee::Bare(expr)) => (expr, "import"),
        Some(ImportCallee::Qualified(expr)) => (expr, "builtins"),
        None => return false,
    };
    matches!(
        name_res.get(expr),
        Some(ResolveResult::Builtin(name)) if *name == builtin
    ) || name_res.get(expr).is_none()
}

/// The canonical file `written` names from `base_dir`: symlinks resolved
/// when it exists, `.`/`..` folded textually when not, and a directory
/// replaced by its `default.nix`. `None` for a directory without one.
pub fn canonical_path(base_dir: &Path, written: &str) -> Option<PathBuf> {
    let joined = base_dir.join(written);
    let path = joined
        .canonicalize()
        .unwrap_or_else(|_| normalize_path(&joined));

    if !path.is_dir() {
        return Some(path);
    }
    let default = path.join("default.nix");
    default.is_file().then_some(default)
}

/// Peel one Lambda layer from a type to get the return type.
///
/// `callPackage` applies the dependency-injection argument (the first parameter
/// of the package function), so we extract the body type. For non-function files
/// (e.g. a plain attrset), the type is returned as-is.
pub(crate) fn extract_return_type(owned: &OwnedTy) -> OwnedTy {
    match owned.arena.get(owned.root) {
        OutputTy::Lambda { body, .. } => OwnedTy::new(owned.arena.clone(), *body),
        OutputTy::Named(_, inner) => {
            let inner_owned = OwnedTy::new(owned.arena.clone(), *inner);
            extract_return_type(&inner_owned)
        }
        _ => owned.clone(),
    }
}

/// Fold `.` and `..` components without syscalls.
fn normalize_path(path: &Path) -> PathBuf {
    let mut out = Vec::new();
    for component in path.components() {
        match component {
            Component::ParentDir => {
                out.pop();
            }
            Component::CurDir => {}
            c => out.push(c),
        }
    }
    out.iter().collect()
}

// ==============================================================================
// Import Errors
// ==============================================================================

#[derive(Debug, Clone)]
pub enum ImportErrorKind {
    FileNotFound(PathBuf),
    /// An angle bracket import like `<nixpkgs>` that can't be resolved.
    AngleBracketImport(String),
    /// File exists but has no ephemeral stub (hasn't been analyzed).
    NoStubAvailable(PathBuf),
    /// A type-level import whose resolution led back to the importing file.
    CyclicTypeImport(PathBuf),
}

#[derive(Debug, Clone)]
pub struct ImportError {
    pub kind: ImportErrorKind,
    /// The Apply expression in the importing file where this error occurred.
    pub at_expr: ExprId,
}

// ==============================================================================
// Import Resolution
// ==============================================================================

/// Result of resolving all imports in a file.
pub struct ImportResolution {
    /// Successfully resolved import types, keyed by the Apply ExprId in the
    /// importing file.
    pub types: HashMap<ExprId, OwnedTy>,
    /// Errors encountered during import resolution.
    pub errors: Vec<ImportError>,
}

// ==============================================================================
// Angle Bracket Import Resolution
// ==============================================================================

/// Resolve a recognized angle bracket import path to a type using the stubs
/// registry. Returns `None` for unrecognized paths.
///
/// Known mappings:
/// - `<nixpkgs>` → `{ ... } -> Pkgs` (the nixpkgs top-level function)
/// - `<nixpkgs/lib>` → `Lib` (the lib attrset)
fn resolve_angle_bracket_type(path: &str, registry: &TypeAliasRegistry) -> Option<OwnedTy> {
    let inner = path.strip_prefix('<')?.strip_suffix('>')?;

    let parsed_ty = match inner {
        "nixpkgs" => {
            // `import <nixpkgs>` evaluates default.nix which is a function:
            //   { config ? {}, overlays ? [], system ? builtins.currentSystem, ... } -> Pkgs
            // We model this as `{ ... } -> Pkgs` (open attrset → Pkgs).
            registry.get("Pkgs")?; // Only resolve if Pkgs alias is loaded
            ParsedTy::Lambda {
                param: ParsedTyRef::from(ParsedTy::AttrSet(AttrSetTy {
                    fields: BTreeMap::new(),
                    dyn_ty: None,
                    open: true,
                    extras: Default::default(),
                })),
                body: ParsedTyRef::from(ParsedTy::TyVar(TypeVarValue::Reference(SmolStr::from(
                    "Pkgs",
                )))),
            }
        }
        "nixpkgs/lib" => {
            registry.get("Lib")?;
            ParsedTy::TyVar(TypeVarValue::Reference(SmolStr::from("Lib")))
        }
        _ => return None,
    };

    let mut arena = TypeArena::new();
    let output_ty = parsed_ty_to_output_ty(&parsed_ty, registry, &mut arena, 0);
    let root = arena.intern(output_ty);
    Some(OwnedTy::new(Arc::new(arena), root))
}

/// Resolve import types through `lookup`, which maps a canonical target to
/// its root type. A target without one is reported as missing or
/// unanalyzed, by whether it exists on disk.
pub fn resolve_import_types<F>(
    table: &ImportTable,
    lookup: F,
    registry: Option<&TypeAliasRegistry>,
) -> ImportResolution
where
    F: Fn(&Path) -> Option<OwnedTy>,
{
    resolve_import_types_with(
        table,
        |path| match lookup(path) {
            Some(ty) => ImportLookup::Found(ty),
            None if path.exists() => ImportLookup::Unanalyzed,
            None => ImportLookup::Missing,
        },
        registry,
    )
}

/// What a lookup knows about an import target.
pub enum ImportLookup {
    Found(OwnedTy),
    /// Not on disk: reported as `ImportNotFound`.
    Missing,
    /// On disk but not analyzed: reported as `ImportUnresolved`.
    Unanalyzed,
    /// No usable type (e.g. the target is part of an import cycle). Not
    /// reported; the import stays ⊤.
    Untyped,
}

impl ImportLookup {
    fn into_error(self, path: PathBuf, at_expr: ExprId) -> Option<ImportError> {
        let kind = match self {
            ImportLookup::Found(_) | ImportLookup::Untyped => return None,
            ImportLookup::Missing => ImportErrorKind::FileNotFound(path),
            ImportLookup::Unanalyzed => ImportErrorKind::NoStubAvailable(path),
        };
        Some(ImportError { kind, at_expr })
    }
}

/// Like [`resolve_import_types`], but the lookup decides how a target
/// without a type is reported instead of probing the filesystem.
pub fn resolve_import_types_with<F>(
    table: &ImportTable,
    lookup: F,
    registry: Option<&TypeAliasRegistry>,
) -> ImportResolution
where
    F: Fn(&Path) -> ImportLookup,
{
    let mut types = HashMap::default();
    let mut errors: Vec<ImportError> = Vec::new();

    // Recognized angle bracket imports (e.g. <nixpkgs>) resolve to known
    // type aliases. Unresolved ones become E012 warnings.
    for (apply, path) in &table.angle_bracket {
        let resolved = registry.and_then(|registry| resolve_angle_bracket_type(path, registry));
        match resolved {
            Some(ty) => {
                types.insert(*apply, ty);
            }
            None => errors.push(ImportError {
                kind: ImportErrorKind::AngleBracketImport(path.to_string()),
                at_expr: *apply,
            }),
        }
    }

    for value in &table.values {
        let (at_expr, inner) = match value.kind {
            ImportKind::Import { apply, .. } => (apply, None),
            ImportKind::CallPackage { outer, inner, .. } => (outer, Some(inner)),
            ImportKind::Type(_) | ImportKind::TypeOf(_) => continue,
        };

        let ty = match lookup(&value.target) {
            ImportLookup::Found(ty) => ty,
            other => {
                errors.extend(other.into_error(value.target.clone(), at_expr));
                continue;
            }
        };
        match inner {
            Some(inner) => {
                types.insert(at_expr, extract_return_type(&ty));
                types.insert(inner, ty);
            }
            None => {
                types.insert(at_expr, ty);
            }
        }
    }

    ImportResolution { types, errors }
}

/// Resolve `module`'s imports from a map of root types by canonical path.
pub fn resolve_import_types_from_stubs(
    module: &Module,
    name_res: &NameResolution,
    base_dir: &Path,
    ephemeral_stubs: &HashMap<PathBuf, OwnedTy>,
    registry: Option<&TypeAliasRegistry>,
) -> ImportResolution {
    resolve_import_types(
        &import_table(module, name_res, base_dir),
        |p| ephemeral_stubs.get(p).cloned(),
        registry,
    )
}

/// Convert import resolution errors into `TixDiagnostic`s for rendering in
/// CLI or LSP. Each `ImportError` becomes a warning-level diagnostic attached
/// to the expression where the import occurs.
pub fn import_errors_to_diagnostics(
    errors: &[ImportError],
) -> Vec<crate::diagnostic::TixDiagnostic> {
    errors
        .iter()
        .map(|err| {
            let kind = match &err.kind {
                ImportErrorKind::FileNotFound(path) => {
                    crate::diagnostic::TixDiagnosticKind::ImportNotFound {
                        path: path.display().to_string(),
                    }
                }
                ImportErrorKind::AngleBracketImport(path) => {
                    crate::diagnostic::TixDiagnosticKind::AngleBracketImport { path: path.clone() }
                }
                ImportErrorKind::NoStubAvailable(path) => {
                    crate::diagnostic::TixDiagnosticKind::ImportUnresolved {
                        path: path.display().to_string(),
                    }
                }
                ImportErrorKind::CyclicTypeImport(path) => {
                    crate::diagnostic::TixDiagnosticKind::CyclicTypeImport {
                        path: path.display().to_string(),
                    }
                }
            };
            crate::diagnostic::TixDiagnostic {
                at_expr: err.at_expr,
                kind,
            }
        })
        .collect()
}
