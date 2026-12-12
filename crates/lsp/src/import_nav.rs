// ==============================================================================
// Cross-file import navigation primitives
// ==============================================================================
//
// Shared logic for following import chains transitively (goto-def) and
// finding field references across importing files (find-all-references).
// Other files are read through a `SyntaxSource`: the server's reads go
// through database queries, so open buffers win over the disk and a pending
// edit cancels the search.

use rustc_hash::FxHashSet as HashSet;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lang_ast::nameres::ResolveResult;
use lang_ast::{Expr, ExprId, Literal, Module, NameId};
use lsp_types::{Location, Position, Range, Url};
use rowan::ast::AstNode;

use crate::state::SyntaxData;

/// Maximum depth for transitive import resolution to prevent infinite loops.
const MAX_DEPTH: usize = 8;

/// Other files' syntax and the reverse import index.
pub trait SyntaxSource {
    /// Syntax of the file at `path`; `None` if it doesn't exist.
    fn syntax(&self, path: &Path) -> Option<Arc<SyntaxData>>;

    /// Workspace files (project includes + open files) that directly
    /// import `path`.
    fn importers(&self, path: &Path) -> Vec<PathBuf>;
}

/// Reads straight from disk through a throwaway database, with no
/// workspace (no importers). For unit tests.
#[cfg(test)]
pub struct Disk;

#[cfg(test)]
impl SyntaxSource for Disk {
    fn syntax(&self, path: &Path) -> Option<Arc<SyntaxData>> {
        let db = crate::db::TixDatabase::new(lang_check::aliases::TypeAliasRegistry::new());
        crate::snapshot::DbSources(&db).syntax(path)
    }

    fn importers(&self, _path: &Path) -> Vec<PathBuf> {
        Vec::new()
    }
}

/// `dir/default.nix` for a directory import, else `path`.
fn import_file(path: PathBuf) -> PathBuf {
    if path.is_dir() {
        path.join("default.nix")
    } else {
        path
    }
}

// ==============================================================================
// Transitive field resolution (for goto-def)
// ==============================================================================

/// Resolve a field name through barrel re-exports transitively.
///
/// Starting from `target_path`, finds the name matching `field_name` and checks
/// if it's bound to an import. If so, follows through to the import target and
/// repeats until either:
/// - The name is not an import (actual definition) → returns its Location
/// - The target file has no matching name → returns Location at file start
/// - Depth limit reached → returns Location of last found name
pub fn resolve_field_transitively(
    sources: &dyn SyntaxSource,
    target_path: &Path,
    field_name: &str,
) -> Option<Location> {
    let mut current_path = import_file(target_path.to_path_buf());

    for depth in 0..MAX_DEPTH {
        log::debug!(
            "resolve_field_transitively: depth={depth}, path={}, field={field_name}",
            current_path.display()
        );
        let syntax = sources.syntax(&current_path)?;

        // Find a name in the target module matching the field name.
        let found = syntax
            .module
            .names()
            .find(|(_, name)| name.text == field_name);

        let Some((target_name_id, _)) = found else {
            // No matching name in this file. Check if the file's return value
            // is a pass-through reference to an import (e.g. `let res = import ./x.nix; in res`).
            // If so, follow through to the imported file and look for the field there.
            if let Some(next_path) = resolve_return_value_import(
                &syntax.module,
                &syntax.name_res,
                &syntax.module_indices,
                &syntax.import_targets,
            ) {
                log::debug!(
                    "resolve_field_transitively: file returns import pass-through -> {}",
                    next_path.display()
                );
                current_path = import_file(next_path);
                continue;
            }

            // Truly no match — jump to file start.
            return file_start(&current_path);
        };

        // Check if the binding expression for this name is an import.
        if let Some(&binding_expr) = syntax.module_indices.binding_expr.get(&target_name_id) {
            if let Some(next_path) =
                chase_import_target(&syntax.module, &syntax.import_targets, binding_expr)
            {
                log::debug!(
                    "resolve_field_transitively: field {field_name} is re-export -> {}",
                    next_path.display()
                );
                // This name is a re-export — follow through to the import target.
                current_path = import_file(next_path);
                continue;
            }
        }

        // Not an import — this is the actual definition. Return its location.
        let target_ptr = syntax.source_map.nodes_for_name(target_name_id).next()?;
        let target_root = syntax.parsed.tree();
        let target_node = target_ptr.to_node(target_root.syntax());
        let target_range = syntax.line_index.range(target_node.text_range());
        let target_uri = Url::from_file_path(&current_path).ok()?;
        return Some(Location::new(target_uri, target_range));
    }

    // Depth limit reached — jump to last file.
    file_start(&current_path)
}

fn file_start(path: &Path) -> Option<Location> {
    let uri = Url::from_file_path(path).ok()?;
    Some(Location::new(
        uri,
        Range::new(Position::new(0, 0), Position::new(0, 0)),
    ))
}

// ==============================================================================
// Cross-file field references (for find-all-references)
// ==============================================================================

/// Find references to `field_name` across files that import `origin_path`.
///
/// Scans the workspace files that import `origin_path` (project includes and
/// open files, open or not) for Select expressions like `lib.field_name`
/// where `lib` is bound to the import.
///
/// When an importer is a pass-through barrel (imports origin_path and returns
/// the result directly without accessing the field), recursively searches
/// the barrel's own importers.
pub fn find_cross_file_field_references(
    sources: &dyn SyntaxSource,
    origin_path: &Path,
    field_name: &str,
) -> Vec<Location> {
    let mut locations = Vec::new();
    let mut visited = HashSet::default();
    find_cross_file_field_references_inner(
        sources,
        origin_path,
        field_name,
        &mut locations,
        &mut visited,
    );
    locations
}

fn find_cross_file_field_references_inner(
    sources: &dyn SyntaxSource,
    origin_path: &Path,
    field_name: &str,
    locations: &mut Vec<Location>,
    visited: &mut HashSet<PathBuf>,
) {
    if !visited.insert(origin_path.to_path_buf()) {
        return;
    }

    for importer_path in sources.importers(origin_path) {
        let Some(syntax) = sources.syntax(&importer_path) else {
            continue;
        };
        let refs = scan_file_for_field_references(&syntax, origin_path, field_name, &importer_path);
        if !refs.is_empty() {
            locations.extend(refs);
            continue;
        }

        // No direct field references in this file. If it's a pass-through
        // barrel that re-exports origin_path's value, files importing it
        // might access the field.
        if is_passthrough_of(&syntax, origin_path) {
            find_cross_file_field_references_inner(
                sources,
                &importer_path,
                field_name,
                locations,
                visited,
            );
        }
    }
}

/// Check if a file is a pass-through barrel for the given origin path.
/// A pass-through file imports origin_path and returns the result directly.
fn is_passthrough_of(syntax: &SyntaxData, origin_path: &Path) -> bool {
    // Check if any name in this file is bound to an import of origin_path.
    // name_to_import paths are canonicalized at build time, so canonicalize
    // the origin once and compare directly.
    let origin_canon = origin_path.canonicalize();
    let origin: &Path = origin_canon.as_deref().unwrap_or(origin_path);
    let import_names: Vec<_> = syntax
        .name_to_import
        .iter()
        .filter(|(_, path)| path.as_path() == origin)
        .map(|(&name_id, _)| name_id)
        .collect();

    if import_names.is_empty() {
        return false;
    }

    // Check if the file's return value is a reference to one of those import names.
    let mut expr_id = syntax.module.entry_expr;
    for _ in 0..20 {
        match &syntax.module[expr_id] {
            Expr::Lambda { body, .. } => expr_id = *body,
            Expr::LetIn { body, .. } => expr_id = *body,
            _ => break,
        }
    }

    if let Expr::Reference(_) = &syntax.module[expr_id] {
        if let Some(ResolveResult::Definition(name_id)) = syntax.name_res.get(expr_id) {
            return import_names.contains(name_id);
        }
    }

    false
}

/// Scan a single file's syntax data for Select expressions accessing `field_name`
/// on a binding that imports `origin_path`.
fn scan_file_for_field_references(
    syntax: &SyntaxData,
    origin_path: &Path,
    field_name: &str,
    file_path: &Path,
) -> Vec<Location> {
    let uri = match Url::from_file_path(file_path) {
        Ok(u) => u,
        Err(_) => return vec![],
    };

    // Find all NameIds that are bound to imports of origin_path.
    // name_to_import paths are canonicalized at build time — see above.
    let origin_canon = origin_path.canonicalize();
    let origin: &Path = origin_canon.as_deref().unwrap_or(origin_path);
    let import_names: HashSet<NameId> = syntax
        .name_to_import
        .iter()
        .filter(|(_, path)| path.as_path() == origin)
        .map(|(&name_id, _)| name_id)
        .collect();

    if import_names.is_empty() {
        return vec![];
    }

    let root = syntax.parsed.tree();
    let mut locations = Vec::new();

    for (_, expr) in syntax.module.exprs() {
        if let Expr::Select { set, attrpath, .. } = expr {
            // Check if the base (`set`) resolves to one of the import names.
            if let Expr::Reference(_) = &syntax.module[*set] {
                if let Some(ResolveResult::Definition(name_id)) = syntax.name_res.get(*set) {
                    if import_names.contains(name_id) {
                        // Check the first attrpath element matches field_name.
                        if let Some(&attr_expr_id) = attrpath.first() {
                            if let Expr::Literal(Literal::String(s)) = &syntax.module[attr_expr_id]
                            {
                                if s == field_name {
                                    if let Some(ptr) = syntax.source_map.node_for_expr(attr_expr_id)
                                    {
                                        let node = ptr.to_node(root.syntax());
                                        let range = syntax.line_index.range(node.text_range());
                                        locations.push(Location::new(uri.clone(), range));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    locations
}

/// Check if a file's return value is a reference to an import (pass-through pattern).
///
/// Unwraps through Lambda and LetIn to find the innermost body expression.
/// If it's a Reference that resolves to a name bound to an import, returns the
/// import target path. This handles the pattern:
/// ```nix
/// { pkgs }: let res = import ./real.nix { inherit pkgs; }; in res
/// ```
fn resolve_return_value_import(
    module: &Module,
    name_res: &lang_ast::NameResolution,
    indices: &lang_ast::ModuleIndices,
    import_targets: &rustc_hash::FxHashMap<ExprId, PathBuf>,
) -> Option<PathBuf> {
    // Unwrap through Lambda/LetIn to find the innermost return expression.
    let mut expr_id = module.entry_expr;
    for _ in 0..20 {
        match &module[expr_id] {
            Expr::Lambda { body, .. } => expr_id = *body,
            Expr::LetIn { body, .. } => expr_id = *body,
            _ => break,
        }
    }

    // Check if the return expression is a reference.
    if let Expr::Reference(_) = &module[expr_id] {
        if let Some(ResolveResult::Definition(name_id)) = name_res.get(expr_id) {
            // Check if the referenced name is bound to an import.
            if let Some(&binding_expr) = indices.binding_expr.get(name_id) {
                return chase_import_target(module, import_targets, binding_expr);
            }
        }
    }

    // Also handle direct import as return value: `import ./foo.nix`
    chase_import_target(module, import_targets, expr_id)
}

/// Chase through Apply chains to find an import target path.
///
/// `import ./foo.nix { args }` desugars to `Apply(Apply(import, ./foo.nix), { args })`.
/// The inner Apply is in `import_targets`, but the outer one isn't. This walks the
/// `fun` chain until it finds a match.
fn chase_import_target(
    module: &Module,
    import_targets: &rustc_hash::FxHashMap<ExprId, PathBuf>,
    expr_id: ExprId,
) -> Option<PathBuf> {
    if let Some(path) = import_targets.get(&expr_id) {
        return Some(path.clone());
    }
    if let Expr::Apply { fun, .. } = &module[expr_id] {
        return chase_import_target(module, import_targets, *fun);
    }
    None
}
