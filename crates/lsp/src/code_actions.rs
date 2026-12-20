// ==============================================================================
// textDocument/codeAction — quick fixes and refactors
// ==============================================================================
//
// Provides code actions triggered by diagnostics or cursor position:
//
// 1. "Add missing field" — when a MissingField diagnostic exists on a Select
//    expression, offers to add the field with a placeholder value to the attrset
//    definition being selected from.
//
// 2. "Add type annotation" — when the cursor is on a let-binding or attrset field with an
//    inferred type, offers to insert a doc comment annotation above the binding.
//
// 3. "Remove unused binding" — when a let-binding has no references, offers to
//    remove the entire binding (name = value;).

use lang_ast::{Expr, NameKind};
use lang_check::diagnostic::TixDiagnosticKind;
use lang_ty::OutputTy;
use lsp_types::*;
use rowan::ast::AstNode;

use crate::state::FileSnapshot;

/// Build a quickfix-style CodeAction. `diagnostic` attaches the triggering
/// diagnostic; `is_preferred` marks the action the editor should apply on
/// auto-fix.
fn quickfix(
    title: String,
    kind: CodeActionKind,
    diagnostic: Option<Diagnostic>,
    changes: std::collections::HashMap<Url, Vec<TextEdit>>,
    is_preferred: Option<bool>,
) -> CodeActionOrCommand {
    CodeActionOrCommand::CodeAction(CodeAction {
        title,
        kind: Some(kind),
        diagnostics: diagnostic.map(|d| vec![d]),
        edit: Some(WorkspaceEdit {
            changes: Some(changes),
            ..Default::default()
        }),
        is_preferred,
        ..Default::default()
    })
}

/// Compute code actions for the given range in the document.
///
/// The LSP client sends the cursor range and any diagnostics the editor shows
/// at that range. We match diagnostics to produce quick-fix actions and also
/// offer refactoring actions based on the cursor position.
pub fn code_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
) -> Vec<CodeActionOrCommand> {
    let mut actions = Vec::new();
    let uri = &params.text_document.uri;

    // -- Diagnostic-driven actions --
    add_missing_field_actions(analysis, params, root, uri, &mut actions);
    add_path_concatenation_actions(analysis, params, root, uri, &mut actions);
    add_string_coercion_actions(analysis, params, root, uri, &mut actions);
    add_invalid_interpolation_actions(analysis, params, root, uri, &mut actions);

    // -- Position-driven actions --
    add_type_annotation_actions(analysis, params, root, uri, &mut actions);
    remove_unused_binding_actions(analysis, params, root, uri, &mut actions);

    actions
}

// ==============================================================================
// "Add missing field" quick fix
// ==============================================================================
//
// When a MissingField diagnostic is present, the `at_expr` points to the
// attrpath literal (e.g. `bar` in `x.bar`) -- the expression that was being
// inferred when the field-presence constraint was created. We find the
// enclosing Select expression to locate the attrset definition being accessed,
// then offer to insert `field = <placeholder>;` at the end of that attrset.
//
// This only works when:
//   - We can find a Select expression whose attrpath contains `at_expr`
//   - The Select's `set` is a Reference that resolves to a name
//   - That name's binding expression is an AttrSet
//   - We can find the closing `}` of the attrset in the source

fn add_missing_field_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let request_range = params.range;

    let empty_diags = Vec::new();
    let diagnostics = analysis
        .any_inference()
        .map(|inf| &inf.check_result.diagnostics)
        .unwrap_or(&empty_diags);
    for diag in diagnostics {
        let field_name = match &diag.kind {
            TixDiagnosticKind::MissingField { field, .. } => field.clone(),
            _ => continue,
        };

        // Find the source range of the diagnostic expression.
        let diag_range = match analysis.syntax.source_map.node_for_expr(diag.at_expr) {
            Some(ptr) => {
                let node = ptr.to_node(root.syntax());
                analysis.syntax.line_index.range(node.text_range())
            }
            None => continue,
        };

        // Only offer actions for diagnostics that overlap with the requested range.
        if !ranges_overlap(diag_range, request_range) {
            continue;
        }

        // The `at_expr` typically points to the attrpath literal (e.g. `bar`
        // in `x.bar`), not the Select itself. Find the enclosing Select to
        // get the `set` expression that we need to modify.
        let insert_info = find_enclosing_select_set(analysis, diag.at_expr)
            .and_then(|set_expr| find_attrset_insert_point(analysis, set_expr, root));

        let edit = if let Some((insert_pos, indent)) = insert_info {
            // Insert `field = <placeholder>;` before the closing `}` of the attrset.
            let new_text = format!("{indent}{field_name} = throw \"TODO\";\n");
            let insert_range = Range::new(insert_pos, insert_pos);
            TextEdit {
                range: insert_range,
                new_text,
            }
        } else {
            // Cannot find the attrset definition — skip this action.
            continue;
        };

        let mut changes = std::collections::HashMap::new();
        changes.insert(uri.clone(), vec![edit]);

        // Build an LSP Diagnostic to associate this action with, so editors show
        // it as a quick fix for the specific diagnostic.
        let lsp_diag = Diagnostic {
            range: diag_range,
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("tix".to_string()),
            message: diag.kind.to_string(),
            ..Default::default()
        };

        actions.push(quickfix(
            format!("Add missing field `{field_name}`"),
            CodeActionKind::QUICKFIX,
            Some(lsp_diag),
            changes,
            None,
        ));
    }
}

/// Find the `set` ExprId of the Select expression that contains `attr_expr`
/// in its attrpath.
///
/// The MissingField diagnostic's `at_expr` points to the attrpath literal
/// (e.g. the `bar` in `x.bar`). We need the Select's `set` to find the
/// attrset definition. This scans all expressions for a Select whose
/// attrpath includes `attr_expr`.
fn find_enclosing_select_set(
    analysis: &FileSnapshot,
    attr_expr: lang_ast::ExprId,
) -> Option<lang_ast::ExprId> {
    for (expr_id, expr) in analysis.syntax.module.exprs() {
        if let Expr::Select { set, attrpath, .. } = expr {
            if attrpath.contains(&attr_expr) {
                return Some(*set);
            }
        }
        // Also check if at_expr IS the Select expression directly (defensive).
        if expr_id == attr_expr {
            if let Expr::Select { set, .. } = expr {
                return Some(*set);
            }
        }
    }
    None
}

/// Find the insertion point for a new field in an attrset definition.
///
/// Given the `set` ExprId of a Select (the thing being accessed), chase through
/// name resolution to find the attrset literal, then locate the closing `}` in
/// the source. Returns the position just before `}` and the indentation string
/// for the new field.
fn find_attrset_insert_point(
    analysis: &FileSnapshot,
    set_expr: lang_ast::ExprId,
    root: &rnix::Root,
) -> Option<(Position, String)> {
    // If the set is a Reference, resolve it to the name's binding expression.
    let attrset_expr = match &analysis.syntax.module[set_expr] {
        Expr::Reference(_) => {
            let name_id = analysis
                .syntax
                .name_res
                .get(set_expr)
                .and_then(|r| match r {
                    lang_ast::nameres::ResolveResult::Definition(n) => Some(*n),
                    _ => None,
                })?;
            *analysis.syntax.module_indices.binding_expr.get(&name_id)?
        }
        // If it's already an AttrSet literal, use it directly.
        Expr::AttrSet { .. } => set_expr,
        _ => return None,
    };

    // Verify this is an AttrSet expression.
    if !matches!(&analysis.syntax.module[attrset_expr], Expr::AttrSet { .. }) {
        return None;
    }

    // Find the syntax node for the attrset expression.
    let ptr = analysis.syntax.source_map.node_for_expr(attrset_expr)?;
    let node = ptr.to_node(root.syntax());

    // Find the closing `}` token in the attrset node.
    let close_brace = node
        .children_with_tokens()
        .filter_map(|c| c.into_token())
        .find(|t| t.text() == "}")?;

    let close_pos = analysis
        .syntax
        .line_index
        .position(close_brace.text_range().start().into());

    // Determine the indentation of existing fields. Look at the first
    // AttrpathValue child to match the indentation of existing entries.
    let indent = node
        .children()
        .find_map(|child| {
            if rnix::ast::AttrpathValue::can_cast(child.kind())
                || rnix::ast::Inherit::can_cast(child.kind())
            {
                let start = child.text_range().start();
                let start_pos = analysis.syntax.line_index.position(start.into());
                Some(" ".repeat(start_pos.character as usize))
            } else {
                None
            }
        })
        // Fallback: use 2-space indent relative to the open brace.
        .unwrap_or_else(|| {
            let open_pos = analysis
                .syntax
                .line_index
                .position(node.text_range().start().into());
            " ".repeat(open_pos.character as usize + 2)
        });

    Some((close_pos, indent))
}

// ==============================================================================
// "Use path concatenation" quick fix
// ==============================================================================
//
// When a StringInterpolation is used where a path is expected (E001 with the
// path-coercion hint), offer to rewrite `"${expr}/suffix"` to `(expr + "/suffix")`.
// This handles the common case where the interpolation starts with a single
// expression followed by a literal suffix.

fn add_path_concatenation_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let request_range = params.range;

    let empty_diags = Vec::new();
    let diagnostics = analysis
        .any_inference()
        .map(|inf| &inf.check_result.diagnostics)
        .unwrap_or(&empty_diags);

    for diag in diagnostics {
        // Only handle TypeMismatch with the path-coercion hint.
        let hint = match &diag.kind {
            TixDiagnosticKind::TypeMismatch { hint: Some(h), .. }
                if h.contains("string interpolation") =>
            {
                h
            }
            _ => continue,
        };

        // Find the source range of the diagnostic expression.
        let ptr = match analysis.syntax.source_map.node_for_expr(diag.at_expr) {
            Some(ptr) => ptr,
            None => continue,
        };
        let node = ptr.to_node(root.syntax());
        let diag_range = analysis.syntax.line_index.range(node.text_range());

        if !ranges_overlap(diag_range, request_range) {
            continue;
        }

        // The node should be a Str (rnix string node). Parse its interpolation
        // parts to find the pattern: ${expr} followed by a literal suffix.
        let str_node = match rnix::ast::Str::cast(node.clone()) {
            Some(s) => s,
            None => continue,
        };

        let parts: Vec<_> = str_node.parts().collect();

        // We handle the simple case: one interpolation part at the start,
        // followed by one literal part. E.g. "${expr}/suffix".
        if parts.len() != 2 {
            continue;
        }

        let expr_text = match &parts[0] {
            rnix::ast::InterpolPart::Interpolation(interp) => {
                let expr_node = match interp.expr() {
                    Some(e) => e,
                    None => continue,
                };
                expr_node.syntax().text().to_string()
            }
            _ => continue,
        };

        let suffix = match &parts[1] {
            rnix::ast::InterpolPart::Literal(lit) => lit.clone(),
            _ => continue,
        };

        // Build the replacement: (expr + "/suffix")
        let replacement = format!("({expr_text} + \"{suffix}\")");

        let edit = TextEdit {
            range: diag_range,
            new_text: replacement.clone(),
        };

        let mut changes = std::collections::HashMap::new();
        changes.insert(uri.clone(), vec![edit]);

        let lsp_diag = Diagnostic {
            range: diag_range,
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("tix".to_string()),
            message: format!("{}\nhint: {hint}", diag.kind),
            ..Default::default()
        };

        actions.push(quickfix(
            "Use path concatenation instead of string interpolation".to_string(),
            CodeActionKind::QUICKFIX,
            Some(lsp_diag),
            changes,
            Some(true),
        ));
    }
}

// ==============================================================================
// "Wrap in toString / string interpolation" quick fix
// ==============================================================================
//
// When a non-string type is passed where string is expected (E001 with the
// string-coercion hint), offer to wrap the expression in `toString` or
// `"${...}"`. The interpolation option is only offered when the hint mentions
// it (i.e. for types that support Nix string interpolation: paths, attrsets).

fn add_string_coercion_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let request_range = params.range;

    let empty_diags = Vec::new();
    let diagnostics = analysis
        .any_inference()
        .map(|inf| &inf.check_result.diagnostics)
        .unwrap_or(&empty_diags);

    for diag in diagnostics {
        let hint = match &diag.kind {
            TixDiagnosticKind::TypeMismatch { hint: Some(h), .. } if h.contains("toString") => {
                h.clone()
            }
            _ => continue,
        };

        let ptr = match analysis.syntax.source_map.node_for_expr(diag.at_expr) {
            Some(ptr) => ptr,
            None => continue,
        };
        let node = ptr.to_node(root.syntax());
        let diag_range = analysis.syntax.line_index.range(node.text_range());

        if !ranges_overlap(diag_range, request_range) {
            continue;
        }

        let expr_text = node.text().to_string();

        let lsp_diag = Diagnostic {
            range: diag_range,
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("tix".to_string()),
            message: format!("{}\nhint: {hint}", diag.kind),
            ..Default::default()
        };

        // Always offer toString wrapping.
        {
            let new_text = format!("(toString {expr_text})");
            let edit = TextEdit {
                range: diag_range,
                new_text,
            };
            let mut changes = std::collections::HashMap::new();
            changes.insert(uri.clone(), vec![edit]);

            actions.push(quickfix(
                "Wrap in `toString`".to_string(),
                CodeActionKind::QUICKFIX,
                Some(lsp_diag.clone()),
                changes,
                Some(true),
            ));
        }

        // Offer string interpolation wrapping only for types that support it.
        if hint.contains("${...}") {
            let new_text = format!("\"${{{expr_text}}}\"");
            let edit = TextEdit {
                range: diag_range,
                new_text,
            };
            let mut changes = std::collections::HashMap::new();
            changes.insert(uri.clone(), vec![edit]);

            actions.push(quickfix(
                "Wrap in string interpolation".to_string(),
                CodeActionKind::QUICKFIX,
                Some(lsp_diag),
                changes,
                None,
            ));
        }
    }
}

// ==============================================================================
// "Wrap in toString" for invalid interpolation (E015)
// ==============================================================================
//
// When a non-interpolable type (int, bool, etc.) is used in `"${expr}"`,
// offer to wrap it in `toString`.

fn add_invalid_interpolation_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let request_range = params.range;

    let empty_diags = Vec::new();
    let diagnostics = analysis
        .any_inference()
        .map(|inf| &inf.check_result.diagnostics)
        .unwrap_or(&empty_diags);

    for diag in diagnostics {
        if !matches!(&diag.kind, TixDiagnosticKind::InvalidInterpolation { .. }) {
            continue;
        }

        let ptr = match analysis.syntax.source_map.node_for_expr(diag.at_expr) {
            Some(ptr) => ptr,
            None => continue,
        };
        let node = ptr.to_node(root.syntax());
        let diag_range = analysis.syntax.line_index.range(node.text_range());

        if !ranges_overlap(diag_range, request_range) {
            continue;
        }

        let expr_text = node.text().to_string();
        let new_text = format!("toString {expr_text}");

        let edit = TextEdit {
            range: diag_range,
            new_text,
        };
        let mut changes = std::collections::HashMap::new();
        changes.insert(uri.clone(), vec![edit]);

        let lsp_diag = Diagnostic {
            range: diag_range,
            severity: Some(DiagnosticSeverity::ERROR),
            source: Some("tix".to_string()),
            message: diag.kind.to_string(),
            ..Default::default()
        };

        actions.push(quickfix(
            "Wrap in `toString`".to_string(),
            CodeActionKind::QUICKFIX,
            Some(lsp_diag),
            changes,
            Some(true),
        ));
    }
}

// ==============================================================================
// "Add type annotation" refactoring
// ==============================================================================
//
// When the cursor is on a let-binding or attrset-field name that has an
// inferred non-primitive type, offers to insert a `/** type: name :: <type> */`
// doc comment above the binding.

fn add_type_annotation_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let inference = match analysis.inference_result() {
        Some(inf) => inf,
        None => return,
    };

    let request_range = params.range;

    for (name_id, name) in analysis.syntax.module.names() {
        // Only offer annotations for let-bindings and attrset fields.
        if !matches!(
            name.kind,
            NameKind::LetIn | NameKind::RecAttrset | NameKind::PlainAttrset
        ) {
            continue;
        }

        // Get the name's source position.
        let ptr = match analysis.syntax.source_map.nodes_for_name(name_id).next() {
            Some(p) => p,
            None => continue,
        };
        let node = ptr.to_node(root.syntax());
        let name_range = analysis.syntax.line_index.range(node.text_range());

        // Only offer when the cursor overlaps the name.
        if !ranges_overlap(name_range, request_range) {
            continue;
        }

        // Doc comments attach to the binding's AttrpathValue, which lowering
        // only hands to single-segment names. `inherit` names and dotted
        // attrpath segments would get a dead annotation.
        let Some(binding) = annotatable_binding(&node) else {
            continue;
        };

        // Lowering already collected any `/** */` or `#` annotation on it.
        if has_type_annotation(analysis, name_id) {
            continue;
        }

        // Look up the inferred type.
        let ty = match inference.name_ty_map.get(name_id) {
            Some(t) => t,
            None => continue,
        };

        // A primitive comes from a literal; annotating it adds nothing.
        if matches!(inference.arena[*ty], OutputTy::Primitive(_)) {
            continue;
        }

        let ty_str = crate::ty_nav::ty_at(&inference.arena, *ty)
            .normalized()
            .to_string();
        let name_text = &name.text;
        let comment = format!("/** type: {name_text} :: {ty_str} */");
        let edit = annotation_edit(analysis, &binding, &comment);

        let mut changes = std::collections::HashMap::new();
        changes.insert(uri.clone(), vec![edit]);

        actions.push(quickfix(
            format!("Add type annotation for `{name_text}`"),
            CodeActionKind::REFACTOR,
            None,
            changes,
            None,
        ));
    }
}

/// The `AttrpathValue` a doc comment must precede to annotate `name_node`,
/// or `None` if the name isn't the sole segment of a binding's attrpath or
/// isn't a bare identifier (annotations can't name `"foo bar"`).
fn annotatable_binding(name_node: &rnix::SyntaxNode) -> Option<rnix::ast::AttrpathValue> {
    let attrpath = name_node.ancestors().find_map(rnix::ast::Attrpath::cast)?;
    let mut attrs = attrpath.attrs();
    let (Some(rnix::ast::Attr::Ident(_)), None) = (attrs.next(), attrs.next()) else {
        return None;
    };

    rnix::ast::AttrpathValue::cast(attrpath.syntax().parent()?)
}

fn has_type_annotation(analysis: &FileSnapshot, name_id: lang_ast::NameId) -> bool {
    let module = &analysis.syntax.module;
    let Some(docs) = module.type_dec_map.docs_for_name(name_id) else {
        return false;
    };

    docs.iter().any(|doc| doc.contains("type:"))
}

/// The indentation before `node` if only whitespace precedes it on its line.
fn line_indent(node: &rnix::SyntaxNode) -> Option<String> {
    let Some(prev) = node.first_token().and_then(|t| t.prev_token()) else {
        return Some(String::new()); // start of file
    };
    if prev.kind() != rnix::SyntaxKind::TOKEN_WHITESPACE {
        return None;
    }

    let text = prev.text();
    let newline = text.rfind('\n')?;
    Some(text[newline + 1..].to_string())
}

/// Insert `comment` directly before `binding`: on its own line when the
/// binding starts its line, otherwise inline (e.g. `{ port = 8080; }`).
fn annotation_edit(
    analysis: &FileSnapshot,
    binding: &rnix::ast::AttrpathValue,
    comment: &str,
) -> TextEdit {
    let start = binding.syntax().text_range().start();
    let pos = analysis.syntax.line_index.position(start.into());
    let line_start = Position::new(pos.line, 0);

    if let Some(indent) = line_indent(binding.syntax()) {
        return TextEdit {
            range: Range::new(line_start, line_start),
            new_text: format!("{indent}{comment}\n"),
        };
    }

    TextEdit {
        range: Range::new(pos, pos),
        new_text: format!("{comment} "),
    }
}

// ==============================================================================
// "Remove unused binding" quick fix
// ==============================================================================
//
// When a let-binding has no references (detected via name resolution's inverted
// index), offers to remove the entire `name = value;` text from the source.

fn remove_unused_binding_actions(
    analysis: &FileSnapshot,
    params: &CodeActionParams,
    root: &rnix::Root,
    uri: &Url,
    actions: &mut Vec<CodeActionOrCommand>,
) {
    let request_range = params.range;

    for (name_id, name) in analysis.syntax.module.names() {
        // Only consider let-bindings for removal. Attrset fields and params
        // are structural and removing them would change semantics.
        if name.kind != NameKind::LetIn {
            continue;
        }

        // Skip the name if it has any references.
        let refs = analysis.syntax.name_res.refs_to(name_id);
        if !refs.is_empty() {
            continue;
        }

        // Skip names starting with underscore — conventional "unused" prefix.
        if name.text.starts_with('_') {
            continue;
        }

        // Get the name's source position.
        let ptr = match analysis.syntax.source_map.nodes_for_name(name_id).next() {
            Some(p) => p,
            None => continue,
        };
        let name_node = ptr.to_node(root.syntax());
        let name_range = analysis.syntax.line_index.range(name_node.text_range());

        // Only offer when the cursor overlaps the name.
        if !ranges_overlap(name_range, request_range) {
            continue;
        }

        // Find the full binding: walk up to the AttrpathValue node which
        // contains `name = value;`.
        let binding_node = name_node
            .ancestors()
            .find(|n| rnix::ast::AttrpathValue::can_cast(n.kind()));

        let binding_node = match binding_node {
            Some(n) => n,
            None => continue,
        };

        // Compute the range to delete. Include trailing whitespace/newline
        // so we don't leave blank lines.
        let binding_range = binding_node.text_range();
        let mut delete_end = binding_range.end();

        // Extend past trailing whitespace and one newline.
        let syntax_text = root.syntax().text();
        let end_offset = usize::from(delete_end);
        let remaining = &syntax_text.to_string()[end_offset..];
        for ch in remaining.chars() {
            if ch == ' ' || ch == '\t' {
                delete_end += rowan::TextSize::of(ch);
            } else if ch == '\n' {
                delete_end += rowan::TextSize::of(ch);
                break;
            } else {
                break;
            }
        }

        // Also extend backward to consume leading whitespace on the line.
        let mut delete_start = binding_range.start();
        let prefix = &syntax_text.to_string()[..usize::from(delete_start)];
        for ch in prefix.chars().rev() {
            if ch == ' ' || ch == '\t' {
                delete_start -= rowan::TextSize::of(ch);
            } else {
                break;
            }
        }

        let delete_range = Range::new(
            analysis.syntax.line_index.position(delete_start.into()),
            analysis.syntax.line_index.position(delete_end.into()),
        );

        let edit = TextEdit {
            range: delete_range,
            new_text: String::new(),
        };

        let mut changes = std::collections::HashMap::new();
        changes.insert(uri.clone(), vec![edit]);

        let name_text = &name.text;
        actions.push(quickfix(
            format!("Remove unused binding `{name_text}`"),
            CodeActionKind::QUICKFIX,
            None,
            changes,
            Some(false),
        ));
    }
}

// ==============================================================================
// Helpers
// ==============================================================================

/// Check if two LSP ranges overlap (share at least one character position).
fn ranges_overlap(a: Range, b: Range) -> bool {
    a.start <= b.end && b.start <= a.end
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_util::{parse_markers, TestAnalysis};
    use indoc::indoc;

    /// Helper: compute code actions at a marker position (zero-width range).
    fn actions_at_marker(src: &str, marker: u32) -> Vec<CodeActionOrCommand> {
        let markers = parse_markers(src);
        let offset = markers[&marker];
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let root = &t.root;
        let pos = analysis.syntax.line_index.position(offset);
        let range = Range::new(pos, pos);

        let params = CodeActionParams {
            text_document: TextDocumentIdentifier { uri: t.uri() },
            range,
            context: CodeActionContext {
                diagnostics: vec![],
                only: None,
                trigger_kind: None,
            },
            work_done_progress_params: Default::default(),
            partial_result_params: Default::default(),
        };

        code_actions(&analysis, &params, root)
    }

    /// Extract titles from code actions.
    fn action_titles(actions: &[CodeActionOrCommand]) -> Vec<String> {
        actions
            .iter()
            .filter_map(|a| match a {
                CodeActionOrCommand::CodeAction(ca) => Some(ca.title.clone()),
                _ => None,
            })
            .collect()
    }

    /// Extract the workspace edit from the first code action with the given title.
    fn edit_for_title(
        actions: &[CodeActionOrCommand],
        title_substring: &str,
    ) -> Option<WorkspaceEdit> {
        actions.iter().find_map(|a| match a {
            CodeActionOrCommand::CodeAction(ca) if ca.title.contains(title_substring) => {
                ca.edit.clone()
            }
            _ => None,
        })
    }

    // ======================================================================
    // "Add missing field" tests
    // ======================================================================

    #[test]
    fn add_missing_field_offers_quick_fix() {
        // The MissingField diagnostic's at_expr points to the attrpath literal
        // (`bar`), so the marker needs to point within that range.
        let src = indoc! {"
            let x = { foo = 1; }; in x.bar
            #                          ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("Add missing field")),
            "expected 'Add missing field' action, got: {titles:?}"
        );
    }

    #[test]
    fn add_missing_field_inserts_into_attrset() {
        let src = indoc! {"
            let x = { foo = 1; }; in x.bar
            #                          ^1
        "};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "Add missing field")
            .expect("should have an edit for missing field");

        // The edit should insert text containing `bar`.
        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert!(
            !all_edits.is_empty(),
            "should produce at least one text edit"
        );

        let new_text = &all_edits[0].new_text;
        assert!(
            new_text.contains("bar"),
            "inserted text should contain the field name 'bar', got: {new_text}"
        );
    }

    #[test]
    fn no_missing_field_action_when_field_exists() {
        let src = indoc! {"
            let x = { foo = 1; }; in x.foo
            #                          ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("Add missing field")),
            "should not offer 'Add missing field' when field exists, got: {titles:?}"
        );
    }

    // ======================================================================
    // "Add type annotation" tests
    // ======================================================================

    #[test]
    fn add_type_annotation_offers_refactor() {
        let src = indoc! {"
            let x = [ 42 ]; in x
            #   ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("Add type annotation")),
            "expected 'Add type annotation' action, got: {titles:?}"
        );
    }

    #[test]
    fn add_type_annotation_inserts_doc_comment() {
        let src = indoc! {"
            let x = [ 42 ]; in x
            #   ^1
        "};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "Add type annotation")
            .expect("should have an edit for type annotation");

        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert!(!all_edits.is_empty());

        let new_text = &all_edits[0].new_text;
        assert!(
            new_text.contains("/** type:"),
            "annotation should contain '/** type:', got: {new_text}"
        );
        assert!(
            new_text.contains("x ::"),
            "annotation should contain 'x ::', got: {new_text}"
        );
        assert!(
            new_text.contains("[int]"),
            "annotation should contain '[int]' for an int list, got: {new_text}"
        );
    }

    /// Apply the "Add type annotation" edit at `marker` and return the new
    /// source, or `None` if the action isn't offered. Positions are ASCII-only.
    fn annotate_at_marker(src: &str, marker: u32) -> Option<String> {
        let actions = actions_at_marker(src, marker);
        let edit = edit_for_title(&actions, "Add type annotation")?;
        let changes = edit.changes.expect("edit should carry changes");
        let [text_edit] = changes.values().next().expect("one file").as_slice() else {
            panic!("expected exactly one text edit");
        };

        let line_start: usize = src
            .split_inclusive('\n')
            .take(text_edit.range.start.line as usize)
            .map(str::len)
            .sum();
        let offset = line_start + text_edit.range.start.character as usize;

        let mut out = src.to_string();
        out.insert_str(offset, &text_edit.new_text);
        Some(out)
    }

    /// Whether lowering `src` attaches a `type:` doc comment to `name`.
    fn name_has_annotation(src: &str, name: &str) -> bool {
        let module = lang_ast::run_syntax_pipeline(src).module;
        let annotated = module.names().any(|(id, n)| {
            n.text == name
                && module
                    .type_dec_map
                    .docs_for_name(id)
                    .is_some_and(|docs| docs.iter().any(|d| d.contains("type:")))
        });
        annotated
    }

    #[test]
    fn add_type_annotation_plain_attrset_inline() {
        let src = indoc! {"
            { port = [ 8080 ]; }
            # ^1
        "};
        let out = annotate_at_marker(src, 1).expect("action should be offered");

        assert_eq!(
            out,
            indoc! {"
                { /** type: port :: [int] */ port = [ 8080 ]; }
                # ^1
            "}
        );
        assert!(name_has_annotation(&out, "port"));
    }

    #[test]
    fn add_type_annotation_let_inline() {
        let src = indoc! {"
            let x = [ 42 ]; in x
            #   ^1
        "};
        let out = annotate_at_marker(src, 1).expect("action should be offered");

        assert!(
            out.starts_with("let /** type: x :: [int] */ x = [ 42 ]; in x"),
            "got: {out}"
        );
        assert!(name_has_annotation(&out, "x"));
    }

    #[test]
    fn add_type_annotation_own_line_keeps_indent() {
        let src = indoc! {"
            {
              port = [ 8080 ];
            # ^1
            }
        "};
        let out = annotate_at_marker(src, 1).expect("action should be offered");

        assert!(
            out.starts_with("{\n  /** type: port :: [int] */\n  port = [ 8080 ];\n"),
            "got: {out}"
        );
        assert!(name_has_annotation(&out, "port"));
    }

    #[test]
    fn no_type_annotation_for_primitive() {
        let src = indoc! {"
            let x = 42; in x
            #   ^1
        "};

        assert_eq!(annotate_at_marker(src, 1), None);
    }

    /// Annotation names must be identifiers: `foo bar :: ...` can't parse.
    #[test]
    fn no_type_annotation_for_quoted_key() {
        let src = indoc! {"
            { \"foo bar\" = [ 1 ]; }
            #  ^1
        "};

        assert_eq!(annotate_at_marker(src, 1), None);
    }

    #[test]
    fn no_type_annotation_for_attrpath_segments() {
        let src = indoc! {"
            { a.b = [ 1 ]; }
            # ^1^2
        "};

        assert_eq!(annotate_at_marker(src, 1), None);
        assert_eq!(annotate_at_marker(src, 2), None);
    }

    #[test]
    fn no_type_annotation_for_inherit() {
        let src = indoc! {"
            let lib = [ 1 ]; in { inherit lib; }
            #                         ^1
        "};

        assert_eq!(annotate_at_marker(src, 1), None);
    }

    #[test]
    fn no_type_annotation_when_line_comment_exists() {
        let src = indoc! {"
            {
              # type: port :: [int]
              port = [ 8080 ];
            # ^1
            }
        "};

        assert_eq!(annotate_at_marker(src, 1), None);
    }

    #[test]
    fn no_type_annotation_for_param() {
        let src = indoc! {"
            x: x + 1
            #^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("Add type annotation")),
            "should not offer annotation for lambda params, got: {titles:?}"
        );
    }

    #[test]
    fn no_type_annotation_when_already_annotated() {
        let src = indoc! {"
            let
              /** type: x :: [int] */
              x = [ 42 ];
            # ^1
            in x
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("Add type annotation")),
            "should not offer annotation when one already exists, got: {titles:?}"
        );
    }

    // ======================================================================
    // "Remove unused binding" tests
    // ======================================================================

    #[test]
    fn remove_unused_binding_offers_quick_fix() {
        let src = indoc! {"
            let x = 1; y = 2; in y
            #   ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("Remove unused binding")),
            "expected 'Remove unused binding' action for unreferenced `x`, got: {titles:?}"
        );
    }

    #[test]
    fn no_remove_for_used_binding() {
        let src = indoc! {"
            let x = 1; in x
            #   ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("Remove unused binding")),
            "should not offer removal for used binding, got: {titles:?}"
        );
    }

    #[test]
    fn no_remove_for_underscore_prefix() {
        let src = indoc! {"
            let _x = 1; y = 2; in y
            #   ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("Remove unused binding")),
            "should not offer removal for underscore-prefixed names, got: {titles:?}"
        );
    }

    #[test]
    fn remove_unused_binding_deletes_correct_range() {
        let src = indoc! {"
            let
              unused = 42;
            # ^1
              used = 1;
            in used
        "};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "Remove unused binding")
            .expect("should have an edit for unused binding removal");

        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert!(!all_edits.is_empty());

        // The edit should be a deletion (empty new_text).
        assert!(
            all_edits[0].new_text.is_empty(),
            "removal edit should have empty new_text, got: {:?}",
            all_edits[0].new_text
        );
    }

    // ======================================================================
    // "Use path concatenation" tests
    // ======================================================================

    #[test]
    fn path_concatenation_offers_quick_fix() {
        let src = indoc! {r#"
            let
              /** type: f :: path -> int */
              f = x: 42;
            in f "${toString 1}/bar"
            #    ^1
        "#};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("path concatenation")),
            "expected 'path concatenation' action, got: {titles:?}"
        );
    }

    #[test]
    fn path_concatenation_produces_correct_edit() {
        let src = indoc! {r#"
            let
              /** type: f :: path -> int */
              f = x: 42;
            in f "${toString 1}/bar"
            #    ^1
        "#};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "path concatenation")
            .expect("should have an edit for path concatenation");

        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert!(!all_edits.is_empty());

        let new_text = &all_edits[0].new_text;
        assert!(
            new_text.contains("toString 1"),
            "replacement should preserve the interpolated expression, got: {new_text}"
        );
        assert!(
            new_text.contains("+ \"/bar\""),
            "replacement should use path concatenation with suffix, got: {new_text}"
        );
    }

    #[test]
    fn no_path_concatenation_for_plain_string() {
        // A plain string literal (not interpolation) should not get the action.
        let src = indoc! {r#"
            let
              /** type: f :: path -> int */
              f = x: 42;
            in f "hello"
            #    ^1
        "#};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("path concatenation")),
            "should not offer path concatenation for plain string, got: {titles:?}"
        );
    }

    // ======================================================================
    // "Wrap in toString / string interpolation" tests
    // ======================================================================

    #[test]
    fn tostring_wrap_offered_for_int_as_string() {
        let src = indoc! {"
            let
              /** type: f :: string -> int */
              f = x: 42;
            in f 123
            #    ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("toString")),
            "expected 'toString' action for int→string, got: {titles:?}"
        );
        assert!(
            !titles.iter().any(|t| t.contains("string interpolation")),
            "should NOT offer interpolation for int, got: {titles:?}"
        );
    }

    #[test]
    fn tostring_wrap_correct_edit() {
        let src = indoc! {"
            let
              /** type: f :: string -> int */
              f = x: 42;
            in f 123
            #    ^1
        "};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "toString").expect("should have toString edit");

        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert_eq!(
            all_edits[0].new_text, "(toString 123)",
            "should wrap literal in toString"
        );
    }

    #[test]
    fn interpolation_wrap_offered_for_attrset_as_string() {
        let src = indoc! {"
            let
              /** type: f :: string -> int */
              f = x: 42;
            in f { outPath = \"foo\"; }
            #    ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("toString")),
            "expected 'toString' action for attrset→string, got: {titles:?}"
        );
        assert!(
            titles.iter().any(|t| t.contains("string interpolation")),
            "expected 'string interpolation' action for attrset→string, got: {titles:?}"
        );
    }

    #[test]
    fn no_coercion_action_for_string_arg() {
        let src = indoc! {"
            let
              /** type: f :: string -> int */
              f = x: 42;
            in f \"hello\"
            #    ^1
        "};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            !titles.iter().any(|t| t.contains("toString")),
            "should not offer toString when arg is already string, got: {titles:?}"
        );
    }

    // ======================================================================
    // "Wrap in toString" for invalid interpolation (E015) tests
    // ======================================================================

    #[test]
    fn invalid_interpolation_offers_tostring() {
        let src = indoc! {r#"
            "hello ${42}"
            #        ^1
        "#};
        let actions = actions_at_marker(src, 1);
        let titles = action_titles(&actions);

        assert!(
            titles.iter().any(|t| t.contains("toString")),
            "expected 'toString' action for int in interpolation, got: {titles:?}"
        );
    }

    #[test]
    fn invalid_interpolation_tostring_edit() {
        let src = indoc! {r#"
            "hello ${42}"
            #        ^1
        "#};
        let actions = actions_at_marker(src, 1);
        let edit = edit_for_title(&actions, "toString").expect("should have toString edit");

        let changes = edit.changes.unwrap();
        let all_edits: Vec<_> = changes.values().flat_map(|v| v.iter()).collect();
        assert_eq!(
            all_edits[0].new_text, "toString 42",
            "should wrap in toString inside interpolation"
        );
    }

    // ======================================================================
    // Range overlap tests
    // ======================================================================

    #[test]
    fn ranges_overlap_same_point() {
        let p = Position::new(0, 5);
        assert!(ranges_overlap(Range::new(p, p), Range::new(p, p)));
    }

    #[test]
    fn ranges_overlap_nested() {
        assert!(ranges_overlap(
            Range::new(Position::new(0, 0), Position::new(0, 10)),
            Range::new(Position::new(0, 3), Position::new(0, 5)),
        ));
    }

    #[test]
    fn ranges_no_overlap() {
        assert!(!ranges_overlap(
            Range::new(Position::new(0, 0), Position::new(0, 3)),
            Range::new(Position::new(0, 5), Position::new(0, 8)),
        ));
    }
}
