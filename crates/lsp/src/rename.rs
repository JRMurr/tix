// ==============================================================================
// textDocument/rename + textDocument/prepareRename
// ==============================================================================
//
// Renames a name across all its definition and reference sites within a single
// file. When the renamed binding is a top-level export (attrset field),
// cross-file rename also edits `x.oldName` / `x ? oldName` in every workspace
// file (project includes + open files) that imports the current file, open in
// the editor or not.

use std::collections::HashMap;
use std::path::Path;

use lang_ast::{Expr, ExprId, Literal, NameId};
use lsp_types::*;
use rowan::ast::AstNode;

use crate::import_nav::SyntaxSource;
use crate::state::{FileSnapshot, SyntaxData};

/// Verify that the cursor is on a renameable name and return its range.
pub fn prepare_rename(
    analysis: &FileSnapshot,
    pos: Position,
    root: &rnix::Root,
) -> Option<PrepareRenameResponse> {
    let target = match crate::references::name_at_position(analysis, pos, root) {
        Some(t) => t,
        None => {
            log::debug!(
                "prepare_rename: no name at position {:?} (offset {})",
                pos,
                analysis.syntax.line_index.offset(pos)
            );
            return None;
        }
    };

    // Get the name's source range.
    let ptr = analysis.syntax.source_map.nodes_for_name(target).next()?;
    let node = ptr.to_node(root.syntax());
    let range = analysis.syntax.line_index.range(node.text_range());
    let name_text = analysis.syntax.module[target].text.to_string();

    Some(PrepareRenameResponse::RangeWithPlaceholder {
        range,
        placeholder: name_text,
    })
}

/// Where cross-file rename looks for importers of the renamed file.
pub struct CrossFile<'a> {
    pub sources: &'a dyn SyntaxSource,
    /// Canonical path of the file being renamed in.
    pub path: &'a Path,
}

/// Rename a name at the given position to `new_name`, producing a workspace edit.
///
/// With `cross_file`, a top-level export is also renamed at its import sites
/// (`lib.oldName`) in the files importing this one.
pub fn rename(
    analysis: &FileSnapshot,
    pos: Position,
    new_name: &str,
    uri: &Url,
    root: &rnix::Root,
    cross_file: Option<CrossFile>,
) -> Option<WorkspaceEdit> {
    let target = crate::references::name_at_position(analysis, pos, root)?;

    let mut edits = Vec::new();

    // Definition site.
    if let Some(ptr) = analysis.syntax.source_map.nodes_for_name(target).next() {
        let node = ptr.to_node(root.syntax());
        let range = analysis.syntax.line_index.range(node.text_range());
        edits.push(TextEdit {
            range,
            new_text: new_name.to_string(),
        });
    }

    // Reference sites.
    for &expr_id in analysis.syntax.name_res.refs_to(target) {
        if let Some(ptr) = analysis.syntax.source_map.node_for_expr(expr_id) {
            let node = ptr.to_node(root.syntax());
            let range = analysis.syntax.line_index.range(node.text_range());
            edits.push(TextEdit {
                range,
                new_text: new_name.to_string(),
            });
        }
    }

    if edits.is_empty() {
        return None;
    }

    let mut changes: HashMap<Url, Vec<TextEdit>> = HashMap::new();
    changes.insert(uri.clone(), edits);

    if let Some(cross_file) = cross_file {
        if is_top_level_export(analysis, target) {
            let old_name = analysis.syntax.module[target].text.as_str();
            collect_cross_file_edits(&cross_file, old_name, new_name, &mut changes);
        }
    }

    Some(WorkspaceEdit {
        changes: Some(changes),
        ..Default::default()
    })
}

// ==============================================================================
// Cross-file helpers
// ==============================================================================

/// Determine whether `target` is a top-level export of this file.
///
/// A name is considered a top-level export when it appears as a field in
/// the file's root expression (which is typically an attrset or a let-in
/// whose body is an attrset). This covers the common Nix pattern:
///
///   { foo = 1; bar = 2; }         # AttrSet at root
///   let helper = ...; in { ... }  # LetIn whose body is AttrSet
fn is_top_level_export(analysis: &FileSnapshot, target: NameId) -> bool {
    let entry = analysis.syntax.module.entry_expr;
    fields_of_root_attrset(&analysis.syntax.module, entry)
        .is_some_and(|fields| fields.contains(&target))
}

/// Collect NameIds of fields in the root-level attrset, chasing through
/// LetIn bodies (Nix files commonly have `let ... in { fields }` at the top).
fn fields_of_root_attrset(module: &lang_ast::Module, expr_id: ExprId) -> Option<Vec<NameId>> {
    match &module[expr_id] {
        Expr::AttrSet { bindings, .. } => {
            Some(bindings.statics.iter().map(|(name, _)| *name).collect())
        }
        Expr::LetIn { body, .. } => fields_of_root_attrset(module, *body),
        _ => None,
    }
}

/// Edits renaming `old_name` to `new_name` in Select/HasAttr expressions
/// (`lib.oldName`, `lib ? oldName`) whose base is bound to an import of
/// the renamed file, in every file importing it.
fn collect_cross_file_edits(
    cross_file: &CrossFile,
    old_name: &str,
    new_name: &str,
    changes: &mut HashMap<Url, Vec<TextEdit>>,
) {
    for importer in cross_file.sources.importers(cross_file.path) {
        // Its own edits are already collected.
        if importer == cross_file.path {
            continue;
        }
        let Some(syntax) = cross_file.sources.syntax(&importer) else {
            continue;
        };
        let file_edits = import_site_edits(&syntax, cross_file.path, old_name, new_name);
        if file_edits.is_empty() {
            continue;
        }
        if let Ok(uri) = Url::from_file_path(&importer) {
            changes.entry(uri).or_default().extend(file_edits);
        }
    }
}

/// Renames of `old_name` accessed on names bound to imports of `target` in
/// one importing file.
fn import_site_edits(
    syntax: &SyntaxData,
    target: &Path,
    old_name: &str,
    new_name: &str,
) -> Vec<TextEdit> {
    let importing_names: Vec<NameId> = syntax
        .name_to_import
        .iter()
        .filter(|(_, path)| path.as_path() == target)
        .map(|(name_id, _)| *name_id)
        .collect();
    if importing_names.is_empty() {
        return Vec::new();
    }

    let root = syntax.parsed.tree();
    let mut edits = Vec::new();
    for (_, expr) in syntax.module.exprs() {
        let (Expr::Select { set, attrpath, .. } | Expr::HasAttr { set, attrpath }) = expr else {
            continue;
        };
        let Some(base_name) = resolve_to_name(&syntax.module, &syntax.name_res, *set) else {
            continue;
        };
        if !importing_names.contains(&base_name) {
            continue;
        }
        let Some(&first_attr) = attrpath.first() else {
            continue;
        };
        if !matches!(
            &syntax.module[first_attr],
            Expr::Literal(Literal::String(s)) if s.as_str() == old_name
        ) {
            continue;
        }
        let Some(ptr) = syntax.source_map.node_for_expr(first_attr) else {
            continue;
        };
        let node = ptr.to_node(root.syntax());
        edits.push(TextEdit {
            range: syntax.line_index.range(node.text_range()),
            new_text: new_name.to_string(),
        });
    }
    edits
}

/// Chase a set expression to the NameId it ultimately references.
///
/// Handles the common patterns:
///   - `lib.field`  where `lib` is a Reference -> resolves to lib's NameId
///   - `(import ./foo.nix).field` -> no NameId (returns None)
fn resolve_to_name(
    module: &lang_ast::Module,
    name_res: &lang_ast::NameResolution,
    expr_id: ExprId,
) -> Option<NameId> {
    if let Expr::Reference(_) = &module[expr_id] {
        if let Some(lang_ast::nameres::ResolveResult::Definition(name_id)) = name_res.get(expr_id) {
            return Some(*name_id);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_util::{parse_markers, TempProject, TestAnalysis};
    use indoc::indoc;
    use lang_check::aliases::TypeAliasRegistry;

    // Helper for single-file rename tests (no cross-file context).
    fn rename_at_marker(src: &str, marker: u32, new_name: &str) -> Option<WorkspaceEdit> {
        let markers = parse_markers(src);
        let offset = markers[&marker];
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let uri = t.uri();
        let pos = analysis.syntax.line_index.position(offset);
        rename(&analysis, pos, new_name, &uri, &t.root, None)
    }

    fn edit_count(edit: &WorkspaceEdit) -> usize {
        edit.changes
            .as_ref()
            .map(|c| c.values().map(|v| v.len()).sum())
            .unwrap_or(0)
    }

    #[test]
    fn rename_let_binding() {
        let src = indoc! {"
            let foo = 1; in foo
            #   ^1
        "};

        let edit = rename_at_marker(src, 1, "bar").expect("should produce edit");
        assert_eq!(
            edit_count(&edit),
            2,
            "should rename definition + 1 reference"
        );
        let all_bar = edit
            .changes
            .unwrap()
            .values()
            .all(|edits| edits.iter().all(|e| e.new_text == "bar"));
        assert!(all_bar);
    }

    #[test]
    fn prepare_rename_on_literal_returns_none() {
        let src = indoc! {"
            let x = 1; in x
            #       ^1
        "};

        let markers = parse_markers(src);
        let offset = markers[&1];
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let pos = analysis.syntax.line_index.position(offset);

        assert!(prepare_rename(&analysis, pos, &t.root).is_none());
    }

    #[test]
    fn rename_with_multiple_references() {
        let src = indoc! {"
            let x = 1; y = x; in y + x
            #   ^1
        "};

        let edit = rename_at_marker(src, 1, "z").unwrap();
        assert_eq!(
            edit_count(&edit),
            3,
            "should rename definition + 2 references"
        );
    }

    #[test]
    fn rename_pattern_field() {
        let src = indoc! {"
            { x, ... }: x
            # ^1
        "};

        let edit = rename_at_marker(src, 1, "y").unwrap();
        assert_eq!(
            edit_count(&edit),
            2,
            "should rename pattern field + body reference"
        );
    }

    // ==========================================================================
    // Cross-file rename tests
    // ==========================================================================

    /// Helper: set up a multi-file project with every file open, then
    /// rename at a marker in `rename_file`.
    fn cross_file_rename(
        files: &[(&str, &str)],
        rename_file: &str,
        marker: u32,
        new_name: &str,
    ) -> Option<WorkspaceEdit> {
        let project = TempProject::new(files);
        let mut db = crate::db::TixDatabase::new(TypeAliasRegistry::default());
        for (name, contents) in files {
            db.open(&project.path(name), (*contents).into());
        }

        let rename_path = project.path(rename_file);
        let analysis =
            crate::snapshot::file_snapshot(&db, &rename_path, crate::snapshot::Need::Syntax);
        let root = analysis.syntax.parsed.tree();

        // Parse markers from the rename file's source.
        let rename_src = files
            .iter()
            .find(|(name, _)| *name == rename_file)
            .unwrap()
            .1;
        let markers = parse_markers(rename_src);
        let offset = markers[&marker];
        let pos = analysis.syntax.line_index.position(offset);
        let uri = Url::from_file_path(&rename_path).unwrap();

        let sources = crate::snapshot::DbSources(&db);
        let cross_file = CrossFile {
            sources: &sources,
            path: &rename_path,
        };
        rename(&analysis, pos, new_name, &uri, &root, Some(cross_file))
    }

    #[test]
    fn cross_file_rename_updates_select_in_importer() {
        // lib.nix exports { foo, bar }; main.nix does `lib.foo`.
        // Renaming `foo` in lib.nix should also produce an edit in main.nix.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        { foo = 1; bar = 2; }
                        # ^1
                    "},
                ),
                (
                    "main.nix",
                    "let lib = import ./lib.nix; in lib.foo + lib.bar",
                ),
            ],
            "lib.nix",
            1,
            "qux",
        );

        let edit = &result.expect("should produce rename result");

        // lib.nix: 1 edit (the definition of `foo`)
        // main.nix: 1 edit (the `foo` in `lib.foo`)
        let total = edit_count(edit);
        assert_eq!(
            total, 2,
            "should have 1 definition edit + 1 cross-file select edit, got {total}"
        );

        // Verify we got edits in two different files.
        let file_count = edit.changes.as_ref().unwrap().len();
        assert_eq!(
            file_count, 2,
            "should have edits in 2 files, got {file_count}"
        );
    }

    #[test]
    fn cross_file_rename_multiple_references() {
        // main.nix uses `lib.foo` twice.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        { foo = 1; bar = 2; }
                        # ^1
                    "},
                ),
                (
                    "main.nix",
                    "let lib = import ./lib.nix; in lib.foo + lib.foo",
                ),
            ],
            "lib.nix",
            1,
            "qux",
        );

        let result = result.expect("should produce rename result");
        let total = edit_count(&result);
        assert_eq!(
            total, 3,
            "1 def + 2 cross-file references = 3 edits, got {total}"
        );
    }

    #[test]
    fn cross_file_rename_no_effect_for_non_export() {
        // Renaming a let-local binding that's not a top-level export should
        // not produce cross-file edits even if the file is imported.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        let helper = 1; in { foo = helper; }
                        #   ^1
                    "},
                ),
                ("main.nix", "let lib = import ./lib.nix; in lib.foo"),
            ],
            "lib.nix",
            1,
            "renamed_helper",
        );

        let result = result.expect("should produce rename result");
        let total = edit_count(&result);
        // Only local edits: definition of `helper` + reference in `{ foo = helper; }`
        assert_eq!(total, 2, "should only rename locally, got {total}");
    }

    #[test]
    fn cross_file_rename_let_in_attrset() {
        // The common `let ... in { exports }` pattern: renaming a field in
        // the body attrset should still count as a top-level export.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        let x = 1; in { foo = x; bar = 2; }
                        #               ^1
                    "},
                ),
                ("main.nix", "let lib = import ./lib.nix; in lib.foo"),
            ],
            "lib.nix",
            1,
            "baz",
        );

        let result = result.expect("should produce rename result");
        let total = edit_count(&result);
        // lib.nix: definition of `foo` + reference to `foo` (there's no local ref, just def)
        // main.nix: `foo` in `lib.foo`
        assert_eq!(total, 2, "1 def + 1 cross-file = 2 edits, got {total}");
    }

    #[test]
    fn cross_file_rename_bar_not_touched() {
        // Renaming `foo` should not affect `bar` references in importers.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        { foo = 1; bar = 2; }
                        # ^1
                    "},
                ),
                ("main.nix", "let lib = import ./lib.nix; in lib.bar"),
            ],
            "lib.nix",
            1,
            "qux",
        );

        let result = result.expect("should produce rename result");
        let total = edit_count(&result);
        // Only the definition of `foo` in lib.nix — no cross-file edits.
        assert_eq!(total, 1, "should only rename definition, got {total}");
    }

    #[test]
    fn cross_file_rename_with_has_attr() {
        // `lib ? foo` should also be renamed when `foo` is renamed.
        let result = cross_file_rename(
            &[
                (
                    "lib.nix",
                    indoc! {"
                        { foo = 1; }
                        # ^1
                    "},
                ),
                (
                    "main.nix",
                    "let lib = import ./lib.nix; in if lib ? foo then lib.foo else null",
                ),
            ],
            "lib.nix",
            1,
            "qux",
        );

        let result = result.expect("should produce rename result");
        let total = edit_count(&result);
        // 1 def in lib.nix + 2 cross-file (lib ? foo + lib.foo) = 3
        assert_eq!(
            total, 3,
            "1 def + 1 HasAttr + 1 Select = 3 edits, got {total}"
        );
    }

    #[test]
    fn is_top_level_export_basic_attrset() {
        let src = "{ foo = 1; bar = 2; }";
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();

        // All fields of a top-level attrset should be top-level exports.
        for (name_id, name) in analysis.syntax.module.names() {
            assert!(
                is_top_level_export(&analysis, name_id),
                "{} should be a top-level export",
                name.text
            );
        }
    }

    #[test]
    fn is_top_level_export_let_in_attrset() {
        let src = "let helper = 1; in { foo = helper; }";
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();

        for (name_id, name) in analysis.syntax.module.names() {
            let expected = name.text == "foo";
            assert_eq!(
                is_top_level_export(&analysis, name_id),
                expected,
                "{} export status should be {expected}",
                name.text
            );
        }
    }

    /// Regression test: prepare_rename must work on every let-binding in a
    /// file shaped like nix/rust.nix (pattern with doc annotation, many
    /// let-bindings using dotted selects, inherit in result attrset).
    #[test]
    fn prepare_rename_works_on_rust_nix_shaped_file() {
        let src = indoc! {r#"
            {
              /**
                type: pkgs :: { lib: a, makeRustPlatform: a -> a, rustc: a, ... }
              */
              pkgs,
              crane,
            }:

            let
              lib = pkgs.lib;
              rustVersion = pkgs.rustc;
              rustPlatform = pkgs.makeRustPlatform {
                cargo = rustVersion;
                rustc = rustVersion;
              };
              craneLib = crane;
              fs = lib;
              src = fs;
              commonArgs = {
                inherit src;
                pname = "tix";
                version = "0.1.0";
              };
              cargoArtifacts = craneLib;
              rustBin = craneLib;
              rustFmt = craneLib;
            in
            {
              inherit rustPlatform;
              binary = rustBin;
              checks = {
                fmt = rustFmt;
              };
            }
        "#};

        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let root = t.root;

        // Every LetIn name should be renameable.
        let mut tested = 0;
        for (name_id, name) in analysis.syntax.module.names() {
            if name.kind != lang_ast::NameKind::LetIn {
                continue;
            }

            let ptr = match analysis.syntax.source_map.nodes_for_name(name_id).next() {
                Some(p) => p,
                None => continue,
            };
            let node = ptr.to_node(root.syntax());
            let pos = analysis.syntax.line_index.range(node.text_range()).start;

            let result = prepare_rename(&analysis, pos, &root);
            assert!(
                result.is_some(),
                "prepare_rename failed for let-binding `{}` at {:?}",
                name.text,
                pos,
            );
            tested += 1;
        }

        assert!(
            tested >= 5,
            "should have tested at least 5 let-bindings, got {tested}"
        );
    }

    /// Test prepare_rename on every name in the actual nix/rust.nix file.
    /// This catches issues specific to the real file content (path literals,
    /// doc comments, multiline patterns) that simplified test cases miss.
    #[test]
    fn prepare_rename_on_actual_rust_nix() {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../nix/rust.nix");
        let src = match std::fs::read_to_string(&path) {
            Ok(s) => s,
            Err(_) => {
                println!("skipping: nix/rust.nix not found at {}", path.display());
                return;
            }
        };

        let t = TestAnalysis::new(&src);
        let analysis = t.snapshot();
        let root = t.root;

        let mut failed = Vec::new();
        let mut tested = 0;

        for (name_id, name) in analysis.syntax.module.names() {
            let ptr = match analysis.syntax.source_map.nodes_for_name(name_id).next() {
                Some(p) => p,
                None => continue,
            };
            let node = ptr.to_node(root.syntax());
            let pos = analysis.syntax.line_index.range(node.text_range()).start;

            let result = prepare_rename(&analysis, pos, &root);
            if result.is_none() {
                failed.push(format!(
                    "`{}` ({:?}) at line {} col {}",
                    name.text, name.kind, pos.line, pos.character
                ));
            }
            tested += 1;
        }

        assert!(
            failed.is_empty(),
            "prepare_rename failed for {} of {} names:\n  {}",
            failed.len(),
            tested,
            failed.join("\n  ")
        );
    }

    #[test]
    fn is_top_level_export_lambda_not_export() {
        // A file whose top-level expression is a lambda — its param is not
        // an "export" in the attrset sense.
        let src = "x: x + 1";
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();

        for (name_id, name) in analysis.syntax.module.names() {
            assert!(
                !is_top_level_export(&analysis, name_id),
                "{} should NOT be a top-level export",
                name.text
            );
        }
    }
}
