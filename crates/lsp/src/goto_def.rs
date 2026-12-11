// ==============================================================================
// textDocument/definition — jump to where a name is defined
// ==============================================================================
//
// For a Reference expression under the cursor, looks up name resolution to
// find the definition NameId, then maps that back to a source location via
// the source map.
//
// Cross-file support:
// - `import ./foo.nix` → jumps to the target file
// - `x.child` where `x = import ./foo.nix` → jumps to `child` in foo.nix
// - Unresolved names that match a `val` in .tix stubs → jumps to the stub
// - `lib.field` where `field` matches a stub val → jumps to the stub

use rustc_hash::FxHashMap as HashMap;
use std::path::PathBuf;

use lang_ast::nameres::ResolveResult;
use lang_ast::{AstPtr, Expr, ExprId, Literal};
use lang_check::aliases::DeclLocation;
use lsp_types::{Location, Position, Range, Url};
use rowan::ast::AstNode;
use smol_str::SmolStr;

use crate::import_nav::SyntaxSource;
use crate::state::FileSnapshot;

/// Try to find the definition location for the symbol at the given cursor position.
pub fn goto_definition(
    sources: &dyn SyntaxSource,
    registry: &lang_check::aliases::TypeAliasRegistry,
    analysis: &FileSnapshot,
    pos: Position,
    uri: &Url,
    root: &rnix::Root,
) -> Option<Location> {
    let token = crate::convert::token_at_pos(
        &analysis.syntax.line_index,
        root,
        pos,
        crate::convert::Bias::Right,
    )?;

    log::debug!(
        "goto_definition: pos={pos:?}, token={:?} {:?}",
        token.kind(),
        token.text()
    );

    // Attrpath keys (e.g. `timeZone` in `{ time.timeZone = "..."; }`) may
    // not map to expression nodes in the source map — check them first using
    // the raw token before the expression walk loop.
    if let Some(location) = try_resolve_attrpath_field_source(registry, analysis, &token) {
        return Some(location);
    }

    // Walk up from the token to find a node that maps to an expression.
    let mut node = token.parent()?;
    loop {
        let ptr = AstPtr::new(&node);

        if let Some(expr_id) = analysis.syntax.source_map.expr_for_node(ptr) {
            log::debug!(
                "goto_definition: matched expr_id={expr_id:?}, expr={:?}",
                analysis.syntax.module[expr_id]
            );

            // Cross-file: if this expression is part of `import <path>`, jump to the file.
            if let Some(target_path) = analysis.syntax.import_targets.get(&expr_id) {
                let target_uri = Url::from_file_path(target_path).ok()?;
                return Some(Location::new(
                    target_uri,
                    Range::new(Position::new(0, 0), Position::new(0, 0)),
                ));
            }

            // Cross-file: if this is a Select field name (Literal(String)), and the
            // Select's base expression is bound to an import, jump to the field's
            // definition in the target file. Falls back to stub val declarations
            // for fields like `lib.someFunction` where `lib` comes from a stub module.
            if let Expr::Literal(Literal::String(field_name)) = &analysis.syntax.module[expr_id] {
                if let Some(location) =
                    try_resolve_select_field(sources, analysis, &node, field_name)
                {
                    return Some(location);
                }
                if let Some(location) = decl_location_to_lsp(
                    registry.decl_locations(field_name).first(),
                    registry.source_roots(),
                ) {
                    return Some(location);
                }
            }

            // Any path literal not already handled by import_targets: resolve
            // the path on disk (including directory→default.nix) and jump to it.
            // This makes bare path literals like `./lib.nix` or `./pkg` clickable
            // regardless of whether they appear in an import, callPackage, or other context.
            if let Expr::Literal(Literal::Path(path_str)) = &analysis.syntax.module[expr_id] {
                let base_dir = uri.to_file_path().ok()?.parent()?.to_path_buf();
                if let Some(resolved) = crate::state::resolve_nix_path(&base_dir, path_str) {
                    let target_uri = Url::from_file_path(&resolved).ok()?;
                    return Some(Location::new(
                        target_uri,
                        Range::new(Position::new(0, 0), Position::new(0, 0)),
                    ));
                }
            }

            // Same-file: Reference expressions resolve via name resolution.
            // When name resolution has no result (unresolved name), fall back
            // to stub val declarations — e.g. `mkDerivation` provided by a
            // .tix stub file.
            if let Expr::Reference(ref_name) = &analysis.syntax.module[expr_id] {
                if let Some(res) = analysis.syntax.name_res.get(expr_id) {
                    match res {
                        ResolveResult::Definition(name_id) => {
                            if let Some(def_ptr) =
                                analysis.syntax.source_map.nodes_for_name(*name_id).next()
                            {
                                let def_node = def_ptr.to_node(root.syntax());
                                let range = analysis.syntax.line_index.range(def_node.text_range());
                                return Some(Location::new(uri.clone(), range));
                            }
                        }
                        ResolveResult::Builtin(_) => {}
                        ResolveResult::WithExprs(innermost, rest) => {
                            if let Some(def_ptr) =
                                find_with_field(&analysis.syntax, ref_name, *innermost, rest)
                            {
                                let def_node = def_ptr.to_node(root.syntax());
                                let range = analysis.syntax.line_index.range(def_node.text_range());
                                return Some(Location::new(uri.clone(), range));
                            }
                        }
                    }
                }
                // No same-file definition found — fall back to stub val
                // declarations (e.g. `mkDerivation` or `vim` from .tix stubs).
                if let Some(location) = decl_location_to_lsp(
                    registry.decl_locations(ref_name.as_str()).first(),
                    registry.source_roots(),
                ) {
                    return Some(location);
                }
            }
            // Found an expression node but can't resolve it — stop walking.
            return None;
        }

        node = node.parent()?;
    }
}

// ==============================================================================
// Stub declaration → LSP Location conversion
// ==============================================================================

/// Convert a `DeclLocation` from the registry into an LSP `Location`.
///
/// When the declaration has an `@source` annotation and the corresponding source
/// root is configured, returns a location in the original source (e.g. nixpkgs)
/// instead of the `.tix` stub file. Falls back to the stub location if the source
/// can't be resolved.
pub(crate) fn decl_location_to_lsp(
    loc: Option<&DeclLocation>,
    source_roots: &HashMap<SmolStr, PathBuf>,
) -> Option<Location> {
    let loc = loc?;

    // Prefer the original source location when available and resolvable.
    if let Some(ref src) = loc.source {
        if let Some(resolved) = resolve_source_location(src, source_roots) {
            return Some(resolved);
        }
    }

    // Fall back to the .tix stub file location.
    let source = std::fs::read_to_string(&loc.file_path).ok()?;
    let line_index = crate::convert::LineIndex::new(source.as_str());
    let start = line_index.position(loc.span.0 as u32);
    let end = line_index.position(loc.span.1 as u32);
    let uri = Url::from_file_path(&loc.file_path).ok()?;
    Some(Location::new(uri, lsp_types::Range::new(start, end)))
}

/// Resolve a `SourceLocation` (from `@source` annotation) to an LSP `Location`
/// by looking up the source root and constructing an absolute path.
pub(crate) fn resolve_source_location(
    src: &comment_parser::SourceLocation,
    source_roots: &HashMap<SmolStr, PathBuf>,
) -> Option<Location> {
    let root = source_roots.get(src.source_id.as_str())?;
    let abs_path = root.join(src.relative_path.as_str());
    // Source roots point into the Nix store (immutable), so the existence
    // check is reliable. Falling back to the stub is better UX than jumping
    // to a nonexistent file.
    if !abs_path.exists() {
        return None;
    }
    let uri = Url::from_file_path(&abs_path).ok()?;
    // Nix positions are 1-based; LSP positions are 0-based.
    let pos = Position::new(src.line.saturating_sub(1), src.column.saturating_sub(1));
    Some(Location::new(uri, Range::new(pos, pos)))
}

// ==============================================================================
// Select-through-imports: `x.child` where `x = import ./foo.nix`
// ==============================================================================

/// Given a field-name expression inside a Select, try to resolve it across files.
///
/// Walks up the syntax tree from `field_node` to find the enclosing Select,
/// resolves the Select's base to an import target, then finds the field
/// definition in the target file.
///
/// Limitations:
/// - Only handles single-level Select through a direct import binding.
///   `x.a.b` where `a` is a nested attrset won't cross-file resolve `b`.
/// - Alias chaining (`y = x; y.child` where `x = import ...`) doesn't follow.
///   Only direct `let x = import ...; x.child` works.
/// - Field name matching finds the first name with matching text in the target
///   module's top-level names. Nested scopes with the same name may cause
///   incorrect jumps.
fn try_resolve_select_field(
    sources: &dyn SyntaxSource,
    analysis: &FileSnapshot,
    field_node: &rowan::SyntaxNode<rnix::NixLanguage>,
    field_name: &str,
) -> Option<Location> {
    log::debug!("try_resolve_select_field: field_name={field_name:?}");

    // Walk up from the field node to find the enclosing Select syntax node.
    let select_node = field_node.ancestors().find_map(rnix::ast::Select::cast)?;

    // Get the Select's base expression (`x` in `x.child`).
    let base_syntax = select_node.expr()?;
    let base_ptr = AstPtr::new(base_syntax.syntax());
    let base_expr_id = analysis.syntax.source_map.expr_for_node(base_ptr)?;

    log::debug!(
        "try_resolve_select_field: base_expr={:?}",
        analysis.syntax.module[base_expr_id]
    );

    // Resolve the base to an import target path. Two cases:
    // 1. Base is directly an import Apply: check import_targets.
    // 2. Base is a Reference resolving to a name bound to an import: check name_to_import.
    let target_path = if let Some(path) = analysis.syntax.import_targets.get(&base_expr_id) {
        log::debug!(
            "try_resolve_select_field: direct import target -> {}",
            path.display()
        );
        path
    } else if let Expr::Reference(ref_name) = &analysis.syntax.module[base_expr_id] {
        let res = analysis.syntax.name_res.get(base_expr_id)?;
        log::debug!(
            "try_resolve_select_field: base is Reference({ref_name:?}), resolves to {res:?}"
        );
        if let ResolveResult::Definition(name_id) = res {
            let result = analysis.syntax.name_to_import.get(name_id);
            log::debug!(
                "try_resolve_select_field: name_to_import lookup for {:?} -> {:?}",
                analysis.syntax.module[*name_id].text,
                result
            );
            result?
        } else {
            return None;
        }
    } else {
        log::debug!("try_resolve_select_field: base is not a reference or import target");
        return None;
    };

    // Resolve the field transitively through barrel re-exports.
    crate::import_nav::resolve_field_transitively(sources, target_path, field_name)
}

// ==============================================================================
// Attrpath key → field @source: `timeZone` in `{ time.timeZone = "..."; }`
// ==============================================================================

/// Given a token inside an attrpath key (in an attrset definition, not a Select),
/// resolve it to a field-level `@source` location from the stubs.
///
/// This enables go-to-definition for NixOS config fields like `time.timeZone`:
/// the generated `nixos.tix` stubs carry `@source` annotations that point to
/// the NixOS module source files where options are declared.
fn try_resolve_attrpath_field_source(
    registry: &lang_check::aliases::TypeAliasRegistry,
    analysis: &FileSnapshot,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<Location> {
    let res = crate::hover::resolve_attrpath_key(analysis, token)?;
    let alias = res.alias_name.as_ref()?;
    let source = registry.field_source_location(alias, &res.full_path)?;
    resolve_source_location(source, registry.source_roots())
}

// ==============================================================================
// with-resolved names: field lookup in `with` environments
// ==============================================================================

/// Walk the `with` chain (innermost first) and return the `AstPtr` for the
/// first environment that statically contains `field_name` as a binding key.
fn find_with_field(
    syntax: &crate::state::SyntaxData,
    field_name: &str,
    innermost: ExprId,
    rest: &[ExprId],
) -> Option<AstPtr> {
    for &with_expr_id in std::iter::once(&innermost).chain(rest.iter()) {
        let env_id = match &syntax.module[with_expr_id] {
            Expr::With { env, .. } => *env,
            _ => continue,
        };
        if let Some(ptr) = find_field_in_expr(syntax, env_id, field_name) {
            return Some(ptr);
        }
    }
    None
}

/// Try to find a static binding named `field_name` in the expression `expr_id`.
///
/// Handles two cases:
/// - Direct attrset literal: `{ field_name = ...; }`
/// - One level of reference indirection: `ref` where `ref` is bound to an attrset
fn find_field_in_expr(
    syntax: &crate::state::SyntaxData,
    expr_id: ExprId,
    field_name: &str,
) -> Option<AstPtr> {
    match &syntax.module[expr_id] {
        Expr::AttrSet { bindings, .. } => find_field_in_bindings(syntax, bindings, field_name),
        Expr::Reference(_) => {
            // Follow one level of let-binding indirection.
            let res = syntax.name_res.get(expr_id)?;
            let name_id = match res {
                ResolveResult::Definition(nid) => *nid,
                _ => return None,
            };
            let &bound_expr = syntax.module_indices.binding_expr.get(&name_id)?;
            match &syntax.module[bound_expr] {
                Expr::AttrSet { bindings, .. } => {
                    find_field_in_bindings(syntax, bindings, field_name)
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Scan static bindings for a field matching `field_name` and return its source
/// location as an `AstPtr`.
fn find_field_in_bindings(
    syntax: &crate::state::SyntaxData,
    bindings: &lang_ast::Bindings,
    field_name: &str,
) -> Option<AstPtr> {
    for &(name_id, _) in bindings.statics.iter() {
        if syntax.module[name_id].text == field_name {
            return syntax.source_map.nodes_for_name(name_id).next();
        }
    }
    None
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::state::AnalysisState;
    use crate::test_util::{find_offset, parse_markers, TempProject, TestAnalysis};
    use indoc::indoc;
    use lang_check::aliases::TypeAliasRegistry;
    use std::path::PathBuf;

    /// Build an AnalysisState and analyze a file, returning everything needed
    /// to call goto_definition.
    fn analyze(state: &mut AnalysisState, path: &PathBuf) -> (Url, String) {
        let contents = std::fs::read_to_string(path).expect("read file");
        state.update_file(path.clone(), contents.clone());
        let uri = Url::from_file_path(path).expect("path to uri");
        (uri, contents)
    }

    // ------------------------------------------------------------------
    // Same-file: let x = 1; in x  →  jumps to `x` definition
    // ------------------------------------------------------------------
    #[test]
    fn same_file_reference() {
        let src = indoc! {"
            let x = 1; in x
            #   ^1        ^2
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("ref.nix", src)]);
        let path = project.path("ref.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &path);
        let analysis = state.get_file(&path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on the trailing `x` (the reference).
        let pos = analysis.syntax.line_index.position(markers[&2]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve same-file reference");

        // Should jump to the definition `x` in `let x = 1`.
        assert_eq!(loc.uri, uri);
        let expected_pos = analysis.syntax.line_index.position(markers[&1]);
        assert_eq!(loc.range.start, expected_pos);
    }

    // ------------------------------------------------------------------
    // Import path: import ./lib.nix  →  jumps to lib.nix
    // ------------------------------------------------------------------
    #[test]
    fn import_path_jumps_to_file() {
        let project = TempProject::new(&[("main.nix", "import ./lib.nix"), ("lib.nix", "42")]);
        let main_path = project.path("main.nix");
        let lib_path = project.path("lib.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `import` keyword.
        let pos = Position::new(0, 0);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve import to target file");

        let lib_uri = Url::from_file_path(&lib_path).unwrap();
        assert_eq!(loc.uri, lib_uri);
        assert_eq!(loc.range.start, Position::new(0, 0));
    }

    #[test]
    fn import_path_literal_jumps_to_file() {
        let src = indoc! {"
            import ./lib.nix
            #      ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src), ("lib.nix", "42")]);
        let main_path = project.path("main.nix");
        let lib_path = project.path("lib.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on the path literal `./lib.nix`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve path literal to target file");

        let lib_uri = Url::from_file_path(&lib_path).unwrap();
        assert_eq!(loc.uri, lib_uri);
    }

    // ------------------------------------------------------------------
    // Select through import: lib.x where lib = import ./lib.nix
    // ------------------------------------------------------------------
    #[test]
    fn select_through_import_jumps_to_field() {
        let src = indoc! {"
            let lib = import ./lib.nix; in lib.x
            #                                  ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src), ("lib.nix", "{ x = 1; y = 2; }")]);
        let main_path = project.path("main.nix");
        let lib_path = project.path("lib.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `x` in `lib.x` (the field name after the dot).
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field to target file");

        let lib_uri = Url::from_file_path(&lib_path).unwrap();
        assert_eq!(loc.uri, lib_uri, "should jump to lib.nix");

        // Verify the target position points to the `x` definition in lib.nix.
        let lib_contents = std::fs::read_to_string(&lib_path).unwrap();
        let lib_line_index = crate::convert::LineIndex::new(lib_contents.as_str());
        let expected_offset = find_offset(&lib_contents, "x = 1");
        let expected_pos = lib_line_index.position(expected_offset);
        assert_eq!(loc.range.start, expected_pos);
    }

    // ------------------------------------------------------------------
    // Select through applied import: rustAttrs.rust-shell
    // where rustAttrs = import ./rust.nix { inherit pkgs; }
    // ------------------------------------------------------------------
    #[test]
    fn select_through_applied_import() {
        let src = indoc! {"
            let attrs = import ./lib.nix { x = 1; }; in attrs.name
            #                                                 ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[
            ("main.nix", src),
            ("lib.nix", "{ x }: { name = x; value = 2; }"),
        ]);
        let main_path = project.path("main.nix");
        let lib_path = project.path("lib.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `name` in `attrs.name`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field through applied import");

        let lib_uri = Url::from_file_path(&lib_path).unwrap();
        assert_eq!(loc.uri, lib_uri, "should jump to lib.nix");

        // Verify the target position points to the `name` definition in lib.nix.
        let lib_contents = std::fs::read_to_string(&lib_path).unwrap();
        let lib_line_index = crate::convert::LineIndex::new(lib_contents.as_str());
        let expected_offset = find_offset(&lib_contents, "name = x");
        let expected_pos = lib_line_index.position(expected_offset);
        assert_eq!(loc.range.start, expected_pos);
    }

    // ------------------------------------------------------------------
    // Select through path-literal heuristic: x.field where
    // x = pkgs.callPackage ./pkg.nix { }
    // ------------------------------------------------------------------
    #[test]
    fn select_through_callpackage_path_literal() {
        let src = indoc! {"
            let x = someFn ./pkg.nix { a = 1; }; in x.name
            #                                          ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[
            ("main.nix", src),
            ("pkg.nix", "{ a }: { name = a; value = 2; }"),
        ]);
        let main_path = project.path("main.nix");
        let pkg_path = project.path("pkg.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `name` in `x.name`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field via path literal heuristic");

        let pkg_uri = Url::from_file_path(&pkg_path).unwrap();
        assert_eq!(loc.uri, pkg_uri, "should jump to pkg.nix");

        let pkg_contents = std::fs::read_to_string(&pkg_path).unwrap();
        let pkg_line_index = crate::convert::LineIndex::new(pkg_contents.as_str());
        let expected_offset = find_offset(&pkg_contents, "name = a");
        let expected_pos = pkg_line_index.position(expected_offset);
        assert_eq!(loc.range.start, expected_pos);
    }

    // ------------------------------------------------------------------
    // Select through path-literal with directory → default.nix
    // ------------------------------------------------------------------
    #[test]
    fn select_through_callpackage_directory() {
        let src = indoc! {"
            let x = someFn ./pkg { a = 1; }; in x.name
            #                                      ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[
            ("main.nix", src),
            ("pkg/default.nix", "{ a }: { name = a; value = 2; }"),
        ]);
        let main_path = project.path("main.nix");
        let pkg_path = project.path("pkg/default.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `name` in `x.name`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field via directory path literal");

        let pkg_uri = Url::from_file_path(&pkg_path).unwrap();
        assert_eq!(loc.uri, pkg_uri, "should jump to pkg/default.nix");

        let pkg_contents = std::fs::read_to_string(&pkg_path).unwrap();
        let pkg_line_index = crate::convert::LineIndex::new(pkg_contents.as_str());
        let expected_offset = find_offset(&pkg_contents, "name = a");
        let expected_pos = pkg_line_index.position(expected_offset);
        assert_eq!(loc.range.start, expected_pos);
    }

    // ------------------------------------------------------------------
    // Select through barrel: lib.val where barrel has val = import ./real.nix
    // ------------------------------------------------------------------
    #[test]
    fn select_through_barrel_reexport() {
        let src = indoc! {"
            let lib = import ./barrel.nix; in lib.val
            #                                     ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[
            ("main.nix", src),
            ("barrel.nix", "{ val = import ./real.nix; }"),
            ("real.nix", "42"),
        ]);
        let main_path = project.path("main.nix");
        let real_path = project.path("real.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve through barrel reexport");

        let real_uri = Url::from_file_path(&real_path).unwrap();
        assert_eq!(
            loc.uri, real_uri,
            "should follow through barrel to real.nix"
        );
    }

    // ------------------------------------------------------------------
    // Select through pass-through barrel: res.hello where barrel returns
    // an import (barrel doesn't define `hello` itself)
    // ------------------------------------------------------------------
    #[test]
    fn select_through_passthrough_barrel() {
        let src = indoc! {"
            let res = import ./barrel.nix; in res.hello
            #                                     ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[
            ("main.nix", src),
            // barrel.nix is a pass-through: imports default.nix and returns it
            ("barrel.nix", "let res = import ./real.nix; in res"),
            ("real.nix", "{ hello = 42; }"),
        ]);
        let main_path = project.path("main.nix");
        let real_path = project.path("real.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve through passthrough barrel");

        let real_uri = Url::from_file_path(&real_path).unwrap();
        assert_eq!(
            loc.uri, real_uri,
            "should follow through passthrough barrel to real.nix"
        );
    }

    // ------------------------------------------------------------------
    // No result for non-navigable expressions
    // ------------------------------------------------------------------
    #[test]
    fn literal_returns_none() {
        let project = TempProject::new(&[("lit.nix", "42")]);
        let path = project.path("lit.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &path);
        let analysis = state.get_file(&path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = Position::new(0, 0);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        assert!(loc.is_none(), "literal should not resolve to a definition");
    }

    // ------------------------------------------------------------------
    // Bare path literal: ./lib.nix  →  jumps to lib.nix
    // ------------------------------------------------------------------
    #[test]
    fn bare_path_literal_jumps_to_file() {
        let src = indoc! {"
            let x = ./lib.nix; in x
            #       ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src), ("lib.nix", "42")]);
        let main_path = project.path("main.nix");
        let lib_path = project.path("lib.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on the path literal `./lib.nix`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("bare path literal should resolve to target file");

        let lib_uri = Url::from_file_path(&lib_path).unwrap();
        assert_eq!(loc.uri, lib_uri);
        assert_eq!(loc.range.start, Position::new(0, 0));
    }

    // ------------------------------------------------------------------
    // Directory path literal: ./pkg  →  jumps to pkg/default.nix
    // ------------------------------------------------------------------
    #[test]
    fn bare_path_literal_directory_jumps_to_default_nix() {
        let src = indoc! {"
            let x = ./pkg; in x
            #       ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src), ("pkg/default.nix", "{ name = 1; }")]);
        let main_path = project.path("main.nix");
        let pkg_default = project.path("pkg/default.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on the path literal `./pkg`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("directory path literal should resolve to default.nix");

        let pkg_uri = Url::from_file_path(&pkg_default).unwrap();
        assert_eq!(loc.uri, pkg_uri, "should jump to pkg/default.nix");
        assert_eq!(loc.range.start, Position::new(0, 0));
    }

    // ------------------------------------------------------------------
    // Helper: create a registry with a stub file on disk
    // ------------------------------------------------------------------
    fn registry_with_stub(stub_content: &str) -> (TypeAliasRegistry, PathBuf) {
        let stub_path = crate::test_util::temp_path("test.tix");
        std::fs::write(&stub_path, stub_content).expect("write stub");
        let mut registry = TypeAliasRegistry::default();
        let file = comment_parser::parse_tix_file(stub_content).expect("parse stub");
        registry.load_tix_file_with_path(&file, &stub_path);
        (registry, stub_path)
    }

    // ------------------------------------------------------------------
    // Unresolved reference → stub val declaration
    // ------------------------------------------------------------------
    #[test]
    fn unresolved_ref_jumps_to_stub_val() {
        let stub = "val mkDerivation :: { name: string } -> int;";
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            mkDerivation { name = \"hello\"; }
            # ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `mkDerivation` — an unresolved name backed by a stub val.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve unresolved ref to stub val");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Select field → stub val declaration (e.g. lib.id)
    // ------------------------------------------------------------------
    #[test]
    fn select_field_jumps_to_stub_val() {
        let stub = indoc! {"
            module lib {
                val id :: a -> a;
            }
        "};
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            let
                /** type: lib :: Lib */
                lib = { id = x: x; };
            in lib.id 42
            #      ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        // Cursor on `id` in `lib.id`.
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field to stub val");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Nested select: lib.strings.toLower → stub val
    // ------------------------------------------------------------------
    #[test]
    fn nested_select_field_jumps_to_stub_val() {
        let stub = indoc! {"
            module lib {
                module strings {
                    val toLower :: string -> string;
                }
            }
        "};
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            let
                /** type: lib :: Lib */
                lib = { strings = { toLower = x: x; }; };
            in lib.strings.toLower \"hi\"
            #              ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve nested select field to stub val");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Select on module name: lib.strings → stub module
    // ------------------------------------------------------------------
    #[test]
    fn select_module_name_jumps_to_stub() {
        let stub = indoc! {"
            module lib {
                module strings {
                    val toLower :: string -> string;
                }
            }
        "};
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            let
                /** type: lib :: Lib */
                lib = { strings = { toLower = x: x; }; };
            in lib.strings.toLower \"hi\"
            #      ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve module name to stub module");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Lambda pattern annotation: goto-def on select field
    // ------------------------------------------------------------------
    #[test]
    fn lambda_pattern_select_field_jumps_to_stub_val() {
        let stub = indoc! {"
            module lib {
                val id :: a -> a;
            }
        "};
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            {
              # type: lib :: Lib
              lib,
              ...
            }:
            lib.id 42
            #   ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        let loc = loc.expect("should resolve select field with lambda annotation");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Unresolved ref with no stub → still returns None
    // ------------------------------------------------------------------
    #[test]
    fn unresolved_ref_no_stub_returns_none() {
        let src = indoc! {"
            unknownFunction 42
            # ^1
        "};
        let markers = parse_markers(src);

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(TypeAliasRegistry::default());
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );
        assert!(
            loc.is_none(),
            "unresolved ref with no stub should return None"
        );
    }

    // ------------------------------------------------------------------
    // @source annotation → jumps to original nixpkgs source
    // ------------------------------------------------------------------
    #[test]
    fn unresolved_ref_jumps_to_source_location() {
        let stub = indoc! {"
            @source nixpkgs:lib/trivial.nix:61:8
            val myFunc :: a -> a;
        "};

        let src = indoc! {"
            myFunc 42
            # ^1
        "};
        let markers = parse_markers(src);

        // Create a fake nixpkgs directory with a trivial.nix file.
        let nixpkgs_tmp = tempfile::tempdir().unwrap();
        let nixpkgs_dir = nixpkgs_tmp.path().to_path_buf();
        let lib_dir = nixpkgs_dir.join("lib");
        std::fs::create_dir_all(&lib_dir).unwrap();
        std::fs::write(lib_dir.join("trivial.nix"), "{ myFunc = x: x; }").unwrap();

        let (mut registry, _stub_path) = registry_with_stub(stub);
        registry.set_source_root("nixpkgs", nixpkgs_dir.clone());

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        )
        .expect("should resolve to nixpkgs source");

        // Should jump to the nixpkgs file, not the stub file.
        let expected_path = lib_dir.join("trivial.nix");
        let expected_uri = Url::from_file_path(&expected_path).unwrap();
        assert_eq!(loc.uri, expected_uri, "should jump to nixpkgs source");
        // Nix positions are 1-based, LSP is 0-based.
        assert_eq!(loc.range.start, Position::new(60, 7));
    }

    #[test]
    fn source_location_falls_back_to_stub_when_file_missing() {
        let stub = indoc! {"
            @source nixpkgs:lib/nonexistent.nix:10:3
            val myFunc :: a -> a;
        "};

        let src = indoc! {"
            myFunc 42
            # ^1
        "};
        let markers = parse_markers(src);

        let (mut registry, stub_path) = registry_with_stub(stub);
        // Set a source root but the file doesn't exist.
        registry.set_source_root("nixpkgs", PathBuf::from("/nonexistent/path"));

        let project = TempProject::new(&[("main.nix", src)]);
        let main_path = project.path("main.nix");

        let mut state = AnalysisState::new(registry);
        let (uri, contents) = analyze(&mut state, &main_path);
        let analysis = state.get_file(&main_path).unwrap().to_snapshot();
        let root = rnix::Root::parse(&contents).tree();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        )
        .expect("should fall back to stub location");

        // Should fall back to the stub file.
        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(
            loc.uri, stub_uri,
            "should fall back to stub when source missing"
        );

        let _ = std::fs::remove_file(&stub_path);
    }

    // ------------------------------------------------------------------
    // Attrpath key → field @source: { time.timeZone = "..."; }
    // ------------------------------------------------------------------
    #[test]
    fn attrpath_key_jumps_to_field_source() {
        use crate::test_util::ContextTestSetup;
        use std::sync::Arc;

        // Create a fake source file at the target path.
        let source_dir = crate::test_util::temp_path("nixpkgs_src");
        std::fs::create_dir_all(source_dir.join("nixos/modules/config")).unwrap();
        let source_file = source_dir.join("nixos/modules/config/time.nix");
        // Write enough lines so line 50 exists.
        let source_content = "# placeholder\n".repeat(60);
        std::fs::write(&source_file, &source_content).unwrap();

        let stubs = indoc! {"
            type TestConfig = {
                @source nixpkgs:nixos/modules/config/time.nix:42:5
                time: {
                    @source nixpkgs:nixos/modules/config/time.nix:50:10
                    timeZone: string,
                    ...
                },
                ...
            };
            val config :: TestConfig;
        "};
        let src = indoc! {"
            { config, ... }: {
              time.timeZone = \"America/New_York\";
            #      ^1
            }
        "};
        let markers = parse_markers(src);
        let mut ctx = ContextTestSetup::new(src, stubs);

        // Configure source root so @source annotations resolve.
        Arc::make_mut(&mut ctx.state.registry).set_source_root("nixpkgs", source_dir.clone());

        // Re-analyze to pick up the source root.
        ctx.state.update_file(ctx.nix_path.clone(), src.to_string());

        let analysis = ctx.snapshot();
        let root = ctx.root();
        let uri = Url::from_file_path(&ctx.nix_path).unwrap();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let result = goto_definition(
            &crate::import_nav::Disk,
            &ctx.state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );

        let loc = result.expect("should resolve attrpath key to source");
        let expected_uri = Url::from_file_path(&source_file).unwrap();
        assert_eq!(loc.uri, expected_uri, "should jump to the source file");
        // @source line 50 → LSP line 49 (0-based)
        assert_eq!(loc.range.start.line, 49);

        let _ = std::fs::remove_dir_all(&source_dir);
    }

    /// Same as above, but the module body is wrapped in `lib.mkIf cond { … }`
    /// — the common conditional-module shape (e.g. the nixos_fixture's
    /// audio.nix). The attrset is an Apply argument, not the module's direct
    /// return value.
    #[test]
    fn attrpath_key_jumps_to_field_source_in_mkif_body() {
        use crate::test_util::ContextTestSetup;
        use std::sync::Arc;

        let source_dir = crate::test_util::temp_path("nixpkgs_src_mkif");
        std::fs::create_dir_all(source_dir.join("nixos/modules/config")).unwrap();
        let source_file = source_dir.join("nixos/modules/config/time.nix");
        let source_content = "# placeholder\n".repeat(60);
        std::fs::write(&source_file, &source_content).unwrap();

        let stubs = indoc! {"
            type TestConfig = {
                @source nixpkgs:nixos/modules/config/time.nix:42:5
                time: {
                    @source nixpkgs:nixos/modules/config/time.nix:50:10
                    timeZone: string,
                    ...
                },
                ...
            };
            val config :: TestConfig;
        "};
        let src = indoc! {"
            { config, lib, ... }:
            lib.mkIf config.time.enable {
              time.timeZone = \"America/New_York\";
            #      ^1
            }
        "};
        let markers = parse_markers(src);
        let mut ctx = ContextTestSetup::new(src, stubs);

        Arc::make_mut(&mut ctx.state.registry).set_source_root("nixpkgs", source_dir.clone());
        ctx.state.update_file(ctx.nix_path.clone(), src.to_string());

        let analysis = ctx.snapshot();
        let root = ctx.root();
        let uri = Url::from_file_path(&ctx.nix_path).unwrap();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let result = goto_definition(
            &crate::import_nav::Disk,
            &ctx.state.registry,
            &analysis,
            pos,
            &uri,
            &root,
        );

        let loc = result.expect("should resolve attrpath key inside mkIf body to source");
        let expected_uri = Url::from_file_path(&source_file).unwrap();
        assert_eq!(loc.uri, expected_uri);
        assert_eq!(loc.range.start.line, 49);

        let _ = std::fs::remove_dir_all(&source_dir);
    }

    // ------------------------------------------------------------------
    // with-resolved names: go-to-definition
    // ------------------------------------------------------------------

    #[test]
    fn with_literal_goto_def() {
        let src = indoc! {"
            with { x = 1; }; x
            #      ^1        ^2
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let uri = t.uri();

        let pos = analysis.syntax.line_index.position(markers[&2]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &uri,
            &t.root,
        );
        let loc = loc.expect("should resolve with-field to attrset key");

        assert_eq!(loc.uri, uri);
        let expected_pos = analysis.syntax.line_index.position(markers[&1]);
        assert_eq!(loc.range.start, expected_pos);
    }

    #[test]
    fn with_let_binding_goto_def() {
        let src = indoc! {"
            let
              s = { x = 1; };
            #       ^1
            in with s; x
            #          ^2
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let uri = t.uri();

        let pos = analysis.syntax.line_index.position(markers[&2]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &uri,
            &t.root,
        );
        let loc = loc.expect("should follow let binding to attrset field");

        assert_eq!(loc.uri, uri);
        let expected_pos = analysis.syntax.line_index.position(markers[&1]);
        assert_eq!(loc.range.start, expected_pos);
    }

    #[test]
    fn nested_with_inner_wins_goto_def() {
        // `b` resolves from the inner `with` (which defines `b`), not the outer.
        let src = indoc! {"
            with { a = 1; };
            with { b = 2; };
            #      ^1
              b
            # ^2
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let uri = t.uri();

        let pos = analysis.syntax.line_index.position(markers[&2]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &uri,
            &t.root,
        );
        let loc = loc.expect("should resolve to inner with's field");

        assert_eq!(loc.uri, uri);
        let expected_pos = analysis.syntax.line_index.position(markers[&1]);
        assert_eq!(loc.range.start, expected_pos);
    }

    #[test]
    fn nested_with_fallback_to_outer_goto_def() {
        // `a` is not in the inner `with`, falls through to the outer `with`.
        let src = indoc! {"
            with { a = 1; };
            #      ^1
            with { b = 2; };
              a
            # ^2
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let uri = t.uri();

        let pos = analysis.syntax.line_index.position(markers[&2]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &uri,
            &t.root,
        );
        let loc = loc.expect("should fall through inner and resolve from outer with");

        assert_eq!(loc.uri, uri);
        let expected_pos = analysis.syntax.line_index.position(markers[&1]);
        assert_eq!(loc.range.start, expected_pos);
    }

    #[test]
    fn with_unresolvable_env_goto_def() {
        let src = indoc! {"
            let f = x: x; in
            with (f 1); x
            #           ^1
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &t.uri(),
            &t.root,
        );
        assert!(loc.is_none(), "unresolvable with env should return None");
    }

    #[test]
    fn with_unresolvable_env_falls_back_to_stub() {
        // When `with` env can't be statically resolved but the field name
        // matches a stub val declaration, go-to-def should fall back to the
        // stub location — same as it does for fully unresolved names.
        let stub = "val vim :: string;";
        let (registry, stub_path) = registry_with_stub(stub);

        let src = indoc! {"
            pkgs: with pkgs; vim
            #                ^1
        "};
        let markers = parse_markers(src);
        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();

        let pos = analysis.syntax.line_index.position(markers[&1]);
        let loc = goto_definition(
            &crate::import_nav::Disk,
            &t.state.registry,
            &analysis,
            pos,
            &t.uri(),
            &t.root,
        );
        let loc = loc.expect("with-resolved name should fall back to stub val");

        let stub_uri = Url::from_file_path(&stub_path).unwrap();
        assert_eq!(loc.uri, stub_uri, "should jump to stub file");

        let _ = std::fs::remove_file(&stub_path);
    }
}
