// ==============================================================================
// textDocument/completion
// ==============================================================================
//
// Completion strategies, tried in priority order:
//
// 1. **Dot completion** — cursor after `.` in a Select expression (e.g. `lib.`).
//    Resolves the base expression's type, walks through any already-typed path
//    segments, then offers the remaining fields.
//
// 2. **Attrpath key completion** — cursor after `.` in an attrset key position
//    (e.g. `programs.` inside a NixOS module body). Finds the module's config
//    type from the root lambda's pattern fields and suggests nested option paths.
//
// 3. **Callsite attrset completion** — cursor inside `{ }` that is a function
//    argument (e.g. `mkDerivation { | }`). Looks up the function's parameter
//    type and suggests fields not already present.
//
// 4. **Inherit completion** — cursor inside `inherit ...;`. For plain `inherit`,
//    suggests names from the enclosing scope. For `inherit (expr)`, suggests
//    fields from the expression's type.
//
// 5. **Identifier completion** — catch-all for any expression position. Suggests
//    all visible names (let bindings, lambda params, `with` env fields, builtins).

use std::collections::BTreeMap;
use std::sync::Arc;

use lang_ast::nameres::{self, ResolveResult};
use lang_ast::{AstPtr, Expr, ExprId, NameKind};
use lang_check::aliases::DocIndex;
use lang_ty::{OutputTy, OwnedTy};
use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionResponse, Documentation, MarkupContent,
    MarkupKind, Position,
};
use rowan::ast::AstNode;
use smol_str::SmolStr;

use crate::convert::LineIndex;
use crate::state::FileSnapshot;

/// Entry point: try to produce completions for the given cursor position.
///
/// `line_index` and `root` may come from a fresher parse than `analysis` —
/// when the user types a trigger character like `.`, the editor sends
/// completion before the debounced analysis finishes. The caller can re-parse
/// the latest text to get a fresh tree+LineIndex while still using the stale
/// `analysis` for type inference results (which remain valid because the base
/// expression's text range hasn't changed).
///
/// Handles missing or stale inference gracefully:
/// - Type-dependent strategies (dot, attrpath-key, callsite, inherit) require
///   inference results. Each one has a name-text fallback for when the source_map
///   can't find a node (stale analysis with shifted ranges).
/// - When no inference exists at all (cold start, file just opened), only
///   scope-based identifier completion is available.
pub fn completion(
    analysis: &FileSnapshot,
    pos: Position,
    root: &rnix::Root,
    docs: &DocIndex,
    line_index: &LineIndex,
    file_path: Option<&std::path::Path>,
) -> Option<CompletionResponse> {
    let inference = analysis.inference_result();
    let offset = line_index.offset(pos);
    let token = root
        .syntax()
        .token_at_offset(rowan::TextSize::from(offset))
        // left_biased: when cursor is right after `.`, we want the `.` token itself
        // (not the whitespace/ident to the right).
        .left_biased()?;

    log::debug!(
        "completion: pos={pos:?}, token={:?} {:?}, inference={}, doc_field_docs={}, doc_decl_docs={}",
        token.kind(),
        token.text(),
        inference.is_some(),
        docs.field_docs_count(),
        docs.decl_docs_count(),
    );

    // Type-dependent strategies: only available when inference results exist.
    if let Some(inf) = inference {
        // Try dot completion first (cursor right after `.` in a Select).
        // Includes name-text fallback for stale analysis.
        if let Some(items) = try_dot_completion(analysis, inf, &token, docs) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }

        // Try attrpath key completion (cursor after `.` in an attrset key like
        // `programs.` inside a NixOS module return body).
        if let Some(items) = try_attrpath_key_completion(analysis, inf, &token, docs) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }

        // Try callsite attrset completion (cursor inside `{ }` argument).
        // Includes name-text fallback for stale analysis.
        if let Some(items) = try_callsite_completion(analysis, inf, &token, docs) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }

        // Try expected-type completion (cursor inside a value position of a
        // callsite arg, e.g. inside `[ ]` in `f { args = [ | ] }`).
        if let Some(items) = try_expected_type_completion(analysis, inf, &token, docs) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }

        // Try binding type completion (cursor inside `{ }` of an annotated let binding).
        if let Some(items) = try_binding_type_completion(analysis, inf, &token, docs, file_path) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }

        // Try inherit completion (cursor inside `inherit ...;`).
        if let Some(items) = try_inherit_completion(analysis, inf, &token) {
            if !items.is_empty() {
                return Some(CompletionResponse::Array(items));
            }
        }
    }

    // Catch-all: visible identifiers plus keywords the grammar allows here.
    let mut items = match inference {
        Some(inf) => try_identifier_completion(analysis, inf, &token).unwrap_or_default(),
        None => cold_identifier_completion(analysis, &token),
    };
    items.extend(keyword_items(&token, offset));
    (!items.is_empty()).then_some(CompletionResponse::Array(items))
}

/// Scope-based identifier completion without type details, for when no
/// inference exists yet (cold start).
fn cold_identifier_completion(
    analysis: &FileSnapshot,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Vec<CompletionItem> {
    let Some(scope_id) = scope_at_token(analysis, token) else {
        return Vec::new();
    };

    collect_visible_names_no_inference(analysis, scope_id)
        .into_iter()
        .map(|(name, ty)| CompletionItem {
            label: name.to_string(),
            kind: Some(completion_kind_for_ty(ty.as_ref())),
            detail: None,
            ..Default::default()
        })
        .collect()
}

/// Collect field names already present in an attrset literal by walking the
/// fresh rnix tree directly. Unlike `collect_existing_fields`, this does not
/// need the source_map — it reads ident tokens from `AttrpathValue` children.
fn collect_existing_fields_from_tree(attrset_node: &rnix::ast::AttrSet) -> Vec<SmolStr> {
    use rnix::ast::HasEntry;

    attrset_node
        .attrpath_values()
        .filter_map(|apv: rnix::ast::AttrpathValue| {
            // Only consider simple single-segment attrpaths (the common case
            // for function call arguments like `{ name = "x"; src = ./.; }`).
            let attrpath = apv.attrpath()?;
            let mut attrs = attrpath.attrs();
            let first = attrs.next()?;
            // Multi-segment paths (e.g. `a.b = ...`) are not callsite fields.
            if attrs.next().is_some() {
                return None;
            }
            match first {
                rnix::ast::Attr::Ident(ident) => {
                    ident.ident_token().map(|t| SmolStr::from(t.text()))
                }
                _ => None,
            }
        })
        .collect()
}

/// Extract the identifier text from a simple expression node (Ident).
/// Returns None for complex expressions like function calls or nested selects.
fn extract_ident_text(expr: &rnix::ast::Expr) -> Option<SmolStr> {
    match expr {
        rnix::ast::Expr::Ident(ident) => ident.ident_token().map(|t| SmolStr::from(t.text())),
        _ => None,
    }
}

/// Find a name's type by searching the stale module for a NameId with matching
/// text, then looking up its type in inference results.
///
/// Prefers names that have attrset fields (the common case for dot completion).
/// Falls back to lambda param extraction for PatField/Param names.
fn find_name_type_by_text(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    name_text: &str,
) -> Option<OwnedTy> {
    let mut best: Option<OwnedTy> = None;

    for (name_id, name) in analysis.syntax.module.names() {
        if name.text != name_text {
            continue;
        }

        // Try direct name_ty_map lookup.
        if let Some(&ty_ref) = inference.name_ty_map.get(name_id) {
            let ty = ty_at(&inference.arena, ty_ref);
            if !collect_attrset_fields(&ty).is_empty() {
                return Some(ty);
            }
            // Remember this as a fallback even if it has no attrset fields.
            if best.is_none() {
                best = Some(ty);
            }
        }

        // For lambda params, extract param type from the enclosing Lambda.
        if matches!(name.kind, NameKind::Param | NameKind::PatField) {
            if let Some(&lambda_expr_id) =
                analysis.syntax.module_indices.param_to_lambda.get(&name_id)
            {
                if let Some(&lambda_ty_ref) = inference.expr_ty_map.get(lambda_expr_id) {
                    let lambda_ty = ty_at(&inference.arena, lambda_ty_ref);
                    if let Some(param_ty) = extract_lambda_param(&lambda_ty) {
                        let resolved = if name.kind == NameKind::PatField {
                            // PatField: extract the specific field from the param type.
                            collect_attrset_fields(&param_ty).remove(&name.text)
                        } else {
                            Some(param_ty)
                        };
                        if let Some(ref ty) = resolved {
                            if !collect_attrset_fields(ty).is_empty() {
                                return resolved;
                            }
                            if best.is_none() {
                                best = resolved;
                            }
                        }
                    }
                }
            }
        }
    }

    best
}

// ==============================================================================
// Dot completion: `lib.` or `lib.strings.`
// ==============================================================================

fn try_dot_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
    docs: &DocIndex,
) -> Option<Vec<CompletionItem>> {
    // Walk ancestors from the token's parent to find a Select node.
    let node = token.parent()?;
    let select_node = node.ancestors().find_map(rnix::ast::Select::cast)?;

    // Get the base expression of the Select (e.g. `lib` in `lib.strings.x`).
    let base_expr = select_node.expr()?;

    // Collect the already-typed path segments (everything before the cursor).
    // For `lib.strings.`, the attrpath has segments ["strings", <missing>].
    // We resolve through each complete segment to get the nested type.
    //
    // We pass the cursor offset so that segments injected by rnix's error
    // recovery AFTER the cursor position are excluded.
    let cursor_offset = token.text_range().end();
    let typed_segments = collect_typed_segments(&select_node, cursor_offset);

    // Try precise source_map path first, fall back to name-text lookup when
    // the source_map can't find the node (stale analysis with shifted ranges).
    let base_ptr = AstPtr::new(base_expr.syntax());
    let precise_ty = analysis
        .syntax
        .source_map
        .expr_for_node(base_ptr)
        .and_then(|eid| resolve_base_type(analysis, inference, eid));

    let (base_ty, alias) = if let Some(ty) = precise_ty {
        let alias = extract_alias_name(&ty);
        (ty, alias)
    } else {
        // Fallback: name-text lookup (works when source_map can't find the
        // node due to stale analysis / shifted ranges).
        let base_name_text = extract_ident_text(&base_expr)?;
        let ty = find_name_type_by_text(analysis, inference, &base_name_text)?;
        // No alias info in the degraded path — acceptable tradeoff.
        (ty, None)
    };

    log::debug!("dot_completion: base_ty={base_ty:?}, typed_segments={typed_segments:?}");

    // Walk through the typed segments to resolve the nested type.
    // If segment resolution fails (e.g. the type doesn't have the expected
    // field, or error-recovery injected a bogus segment), fall back to just
    // showing the base type's fields.
    let resolved_ty = resolve_through_segments(&base_ty, &typed_segments).unwrap_or(base_ty);

    let doc_ctx = alias
        .as_ref()
        .map(|a| (docs, a.as_str(), typed_segments.as_slice()));

    // Extract fields from the resolved type and build completion items.
    let fields = collect_attrset_fields(&resolved_ty);
    Some(fields_to_completion_items(&fields, doc_ctx))
}

/// Resolve the type of a base expression for dot completion.
///
/// Tries expr_ty_map first. If that yields a bare type variable (common for
/// lambda parameters whose concrete type only exists at call sites), falls
/// back to:
/// 1. name_ty_map via name resolution (helps for let-bindings with richer names).
/// 2. Extracting the param type from the enclosing Lambda's canonicalized type.
///    The Lambda type captures constraints from within the body AND from call
///    sites when the function and its call are in the same analysis unit.
fn resolve_base_type(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    base_expr_id: ExprId,
) -> Option<OwnedTy> {
    let expr_ty = || {
        let &ty_ref = inference.expr_ty_map.get(base_expr_id)?;
        Some(ty_at(&inference.arena, ty_ref))
    };

    // Primary: direct expr_ty_map lookup.
    if let Some(ty) = expr_ty() {
        if !collect_attrset_fields(&ty).is_empty() {
            return Some(ty);
        }
    }

    // Fallback: resolve through name resolution.
    let resolve_result = analysis.syntax.name_res.get(base_expr_id)?;
    let name_id = match resolve_result {
        ResolveResult::Definition(name_id) => *name_id,
        _ => {
            // For `with` expressions, try the expr_ty_map type even if it
            // has no attrset fields (it may still be useful after segment resolution).
            return expr_ty();
        }
    };

    // Check name_ty_map for a concrete type.
    if let Some(&name_ty_ref) = inference.name_ty_map.get(name_id) {
        let name_ty = ty_at(&inference.arena, name_ty_ref);
        if !collect_attrset_fields(&name_ty).is_empty() {
            return Some(name_ty);
        }
    }

    // For lambda parameters, extract the param type from the enclosing
    // Lambda's canonicalized type.
    let name = &analysis.syntax.module[name_id];
    if matches!(name.kind, NameKind::Param | NameKind::PatField) {
        if let Some(&lambda_expr_id) = analysis.syntax.module_indices.param_to_lambda.get(&name_id)
        {
            if let Some(&lambda_ty_ref) = inference.expr_ty_map.get(lambda_expr_id) {
                let lambda_ty = ty_at(&inference.arena, lambda_ty_ref);
                log::debug!(
                    "dot_completion fallback: lambda ty={lambda_ty} for param {:?}",
                    name.text
                );
                if let Some(param_ty) = extract_lambda_param(&lambda_ty) {
                    // For PatField names (e.g. `pkgs` in `{ pkgs, ... }: body`),
                    // the lambda param type is the whole pattern attrset
                    // `{ pkgs: T, ... }`. We need the specific field's type `T`,
                    // not the entire attrset.
                    if name.kind == NameKind::PatField {
                        if let Some(field_ty) = collect_attrset_fields(&param_ty).remove(&name.text)
                        {
                            return Some(field_ty);
                        }
                    }
                    return Some(param_ty);
                }
            }
        }
    }

    // Last resort: return whatever expr_ty_map has, even if it's a TyVar.
    expr_ty()
}

/// Collect the attrpath segments that have already been typed (i.e. that have
/// a string literal in the lowered AST). The final segment (the one being
/// completed) is excluded because it maps to `Expr::Missing` or doesn't exist.
///
/// `cursor_offset` filters out segments that rnix's error recovery may have
/// injected from tokens after the cursor position.
fn collect_typed_segments(
    select: &rnix::ast::Select,
    cursor_offset: rowan::TextSize,
) -> Vec<SmolStr> {
    let mut segments = Vec::new();

    let Some(attrpath) = select.attrpath() else {
        return segments;
    };

    for attr in attrpath.attrs() {
        // Skip attrs that start at or after the cursor — they're either the
        // segment being completed or artifacts from error recovery.
        if attr.syntax().text_range().start() >= cursor_offset {
            break;
        }

        // Try to extract the static name from this Attr.
        let name = match attr {
            rnix::ast::Attr::Ident(ref ident) => {
                ident.ident_token().map(|t| SmolStr::from(t.text()))
            }
            rnix::ast::Attr::Str(ref s) => {
                // Try to get a simple string literal.
                get_str_literal(s)
            }
            rnix::ast::Attr::Dynamic(_) => None,
        };

        match name {
            Some(n) if !n.is_empty() => segments.push(n),
            _ => break,
        }
    }

    segments
}

use crate::ty_nav::{
    collect_attrset_fields, collect_parent_attrpath_context, collect_union_all_fields,
    extract_alias_name, extract_lambda_param, get_module_config_type, get_str_literal,
    resolve_through_segments, ty_at,
};

// ==============================================================================
// Attrpath key completion: `programs.` in NixOS module return body
// ==============================================================================
//
// Inside a NixOS module like `{ config, ... }: { programs.steam.enable = true; }`,
// the return attrset's keys are option paths. rnix parses `programs.` as an
// incomplete AttrpathValue (not a Select expression), so dot completion doesn't
// trigger. This strategy detects the pattern, finds the config type from the
// root lambda's pattern fields, and suggests the next level of option keys.

fn try_attrpath_key_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
    docs: &DocIndex,
) -> Option<Vec<CompletionItem>> {
    use rnix::SyntaxKind;

    // Guard: token must be a dot inside an attrpath key.
    if token.kind() != SyntaxKind::TOKEN_DOT {
        return None;
    }

    // Walk ancestors from the token's parent to find an Attrpath node.
    let node = token.parent()?;
    let attrpath_node = node.ancestors().find_map(rnix::ast::Attrpath::cast)?;

    // The Attrpath must be inside an AttrpathValue (not a Select — that's dot
    // completion). If the parent is a Select, bail out.
    let parent = attrpath_node.syntax().parent()?;
    if rnix::ast::Select::can_cast(parent.kind()) {
        return None;
    }
    let _attrpath_value_node = rnix::ast::AttrpathValue::cast(parent)?;

    // Find the enclosing AttrSet.
    let attrset_node = _attrpath_value_node
        .syntax()
        .parent()
        .and_then(rnix::ast::AttrSet::cast)?;

    // Collect segments from the current attrpath before the cursor.
    let cursor_offset = token.text_range().end();
    let current_segments =
        crate::ty_nav::collect_attrpath_segments(&attrpath_node, cursor_offset, false);

    // Collect parent context segments from enclosing AttrpathValue/AttrSet
    // nesting. For `{ services.openssh = { enable. } }`, if we're at `enable.`,
    // the parent context is ["services", "openssh"].
    let parent_segments = collect_parent_attrpath_context(&attrset_node);

    // Full path = parent context + current segments.
    let mut full_path = parent_segments;
    full_path.extend(current_segments);

    log::debug!("attrpath_key_completion: full_path={full_path:?}");

    // Find the module config type: scan the root lambda's pattern fields for
    // one whose type contains the first path segment as a field.
    let first_segment = full_path.first()?;
    let config_ty = get_module_config_type(
        analysis,
        inference,
        first_segment,
        &analysis.syntax.context_arg_types,
    )?;

    // Extract the alias name before unwrap_or moves config_ty.
    let alias = extract_alias_name(&config_ty);

    log::debug!(
        "attrpath_key_completion: config_ty alias={:?}, full_path={:?}",
        alias,
        full_path,
    );

    // Walk the config type through the full path.
    let resolved_ty = resolve_through_segments(&config_ty, &full_path).unwrap_or(config_ty);

    let doc_ctx = alias
        .as_ref()
        .map(|a| (docs, a.as_str(), full_path.as_slice()));

    // Extract fields and return completion items.
    let fields = collect_attrset_fields(&resolved_ty);
    Some(fields_to_completion_items(&fields, doc_ctx))
}

// ==============================================================================
// Callsite attrset completion: `f { | }`
// ==============================================================================

fn try_callsite_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
    docs: &DocIndex,
) -> Option<Vec<CompletionItem>> {
    let node = token.parent()?;

    // Find the enclosing function call and determine existing fields.
    //
    // Two rnix parse tree shapes depending on what the user has typed:
    //
    // 1. `f { name = "x"; }` — complete attrset binding:
    //    Apply(f, AttrSet({ name = "x"; }))
    //    → AttrSet parent is Apply
    //
    // 2. `f { en }` — partial identifier without `=`:
    //    Apply(f, Lambda(Pattern({ en })))
    //    → rnix thinks `{ en }` is a lambda pattern, not an attrset.
    //    Pattern → Lambda → Apply
    let (apply_node, existing) =
        if let Some(attrset_node) = node.ancestors().find_map(rnix::ast::AttrSet::cast) {
            // Bail if cursor is inside a field value (e.g. inside `[ ]` in
            // `args = [ | ]`). Callsite completion only applies when the
            // cursor is at the top level of the attrset, typing a new field.
            if cursor_is_in_attrset_value(&attrset_node, token.text_range().start()) {
                return None;
            }
            let apply = attrset_node
                .syntax()
                .parent()
                .and_then(rnix::ast::Apply::cast)?;
            // Collect fields already present in the attrset literal.
            let from_map = collect_existing_fields(analysis, &attrset_node);
            let existing = if from_map.is_empty() {
                collect_existing_fields_from_tree(&attrset_node)
            } else {
                from_map
            };
            (apply, existing)
        } else {
            let pat_node = node.ancestors().find_map(rnix::ast::Pattern::cast)?;
            // rnix parsed `{ en }` as a Pattern (lambda param). Walk up:
            // Pattern → Lambda → Apply.
            let lambda_node = pat_node
                .syntax()
                .parent()
                .and_then(rnix::ast::Lambda::cast)?;
            let apply = lambda_node
                .syntax()
                .parent()
                .and_then(rnix::ast::Apply::cast)?;
            // Treat PatEntry idents as "already typed" field names.
            let existing: Vec<SmolStr> = pat_node
                .pat_entries()
                .filter_map(|e| Some(e.ident()?.to_string().into()))
                .collect();
            (apply, existing)
        };

    // Get the function expression from the Apply.
    let fun_expr = apply_node.lambda()?;

    // Try source_map lookup first (precise, works when analysis is current).
    // Fall back to name-text lookup when analysis is stale (source_map can't
    // find the Apply node from the fresh tree).
    let fun_ty = match analysis
        .syntax
        .source_map
        .expr_for_node(AstPtr::new(fun_expr.syntax()))
    {
        Some(fun_expr_id) => {
            let &ty_ref = inference.expr_ty_map.get(fun_expr_id)?;
            ty_at(&inference.arena, ty_ref)
        }
        None => {
            let fun_name_text = extract_ident_text(&fun_expr)?;
            find_name_type_by_text(analysis, inference, &fun_name_text)?
        }
    };

    log::debug!("callsite_completion: fun_ty={fun_ty}");

    // Extract the parameter type from the function type.
    let param_ty = extract_lambda_param(&fun_ty)?;

    // Get expected fields from the parameter type.
    let expected_fields = collect_attrset_fields(&param_ty);
    if expected_fields.is_empty() {
        return None;
    }

    log::debug!(
        "callsite_completion: expected={:?}, existing={existing:?}",
        expected_fields.keys().collect::<Vec<_>>()
    );

    // Return only the fields that haven't been written yet.
    let remaining: BTreeMap<SmolStr, OwnedTy> = expected_fields
        .into_iter()
        .filter(|(k, _)| !existing.contains(k))
        .collect();

    // Try to surface docs for the parameter type's alias (e.g. Derivation fields).
    let alias = extract_alias_name(&param_ty);
    let doc_ctx = alias
        .as_ref()
        .map(|a| (docs, a.as_str(), &[] as &[SmolStr]));

    Some(fields_to_completion_items(&remaining, doc_ctx))
}

/// Collect field names already present in an attrset literal, using the lowered
/// AST (Bindings) rather than re-parsing rnix. We look up the AttrSet's ExprId
/// in the source map and read its static binding names from the Module.
fn collect_existing_fields(
    analysis: &FileSnapshot,
    attrset_node: &rnix::ast::AttrSet,
) -> Vec<SmolStr> {
    let ptr = AstPtr::new(attrset_node.syntax());
    let Some(expr_id) = analysis.syntax.source_map.expr_for_node(ptr) else {
        return Vec::new();
    };

    match &analysis.syntax.module[expr_id] {
        Expr::AttrSet { bindings, .. } => bindings
            .statics
            .iter()
            .map(|(name_id, _)| analysis.syntax.module[*name_id].text.clone())
            .collect(),
        _ => Vec::new(),
    }
}

/// Check if a token offset falls inside the value expression of any
/// `AttrpathValue` entry in the given attrset. Used to distinguish
/// cursor-in-key-position (top level, ready for a new field name) from
/// cursor-in-value-position (nested inside `args = [ | ]`).
fn cursor_is_in_attrset_value(attrset_node: &rnix::ast::AttrSet, offset: rowan::TextSize) -> bool {
    use rnix::ast::HasEntry;
    attrset_node.attrpath_values().any(|apv| {
        apv.value()
            .is_some_and(|v| v.syntax().text_range().contains(offset))
    })
}

// ==============================================================================
// Expected-type completion: cursor inside a value position of a callsite arg
// ==============================================================================
//
// When the cursor is nested inside a field value of a callsite attrset
// (e.g. inside the `[ ]` of `f { args = [ | ] }`), walk up the syntax
// tree to find the callsite, then walk down through the function's
// parameter type following the nesting path to determine the expected
// type at the cursor position. If the expected type has attrset fields
// (including union variants), suggest them.

/// Steps collected while walking UP from the cursor to the callsite root.
#[derive(Debug)]
enum ExpectedTypeStep {
    /// Cursor is inside a list — expected type is the element type.
    ListElement,
    /// Cursor is inside a field value — expected type is the field's type.
    FieldValue(SmolStr),
}

/// Result of walking up the syntax tree from cursor to callsite.
struct ExpectedTypePath {
    apply: rnix::ast::Apply,
    steps: Vec<ExpectedTypeStep>,
    /// The nearest ancestor AttrSet the cursor is directly inside
    /// (for filtering already-present fields). `None` when the cursor
    /// is inside a List or other non-attrset context.
    nearest_attrset: Option<rnix::ast::AttrSet>,
}

/// Walk UP the syntax tree from the cursor token to find a callsite
/// (Apply node) and collect the nesting path along the way.
///
/// Path steps are ordered bottom-up (innermost step first).
fn collect_expected_type_path(
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<ExpectedTypePath> {
    let mut steps = Vec::new();
    let mut nearest_attrset: Option<rnix::ast::AttrSet> = None;
    let node = token.parent()?;

    for ancestor in node.ancestors() {
        if rnix::ast::List::cast(ancestor.clone()).is_some() {
            steps.push(ExpectedTypeStep::ListElement);
            continue;
        }

        if let Some(apv) = rnix::ast::AttrpathValue::cast(ancestor.clone()) {
            // Only record a step if the cursor is inside the value side.
            if let Some(value_expr) = apv.value() {
                if value_expr
                    .syntax()
                    .text_range()
                    .contains(token.text_range().start())
                {
                    if let Some(attrpath) = apv.attrpath() {
                        if let Some(first_attr) = attrpath.attrs().next() {
                            let name = match first_attr {
                                rnix::ast::Attr::Ident(ident) => {
                                    ident.ident_token().map(|t| SmolStr::from(t.text()))
                                }
                                _ => None,
                            };
                            if let Some(name) = name {
                                steps.push(ExpectedTypeStep::FieldValue(name));
                            }
                        }
                    }
                    continue;
                }
            }
        }

        if let Some(attrset_node) = rnix::ast::AttrSet::cast(ancestor.clone()) {
            // Check if this attrset is a direct argument to an Apply.
            if let Some(apply) = attrset_node
                .syntax()
                .parent()
                .and_then(rnix::ast::Apply::cast)
            {
                return Some(ExpectedTypePath {
                    apply,
                    steps,
                    nearest_attrset,
                });
            }
            // Not a callsite attrset — track as nearest for field filtering.
            if nearest_attrset.is_none() {
                nearest_attrset = Some(attrset_node);
            }
            // Continue walking up.
        }
    }

    None
}

/// Resolve the expected type at the cursor by walking DOWN through the
/// function's parameter type following the collected path steps.
fn resolve_expected_type(param_ty: &OwnedTy, steps: &[ExpectedTypeStep]) -> Option<OwnedTy> {
    use crate::ty_nav::extract_list_element_ty;

    let mut current = param_ty.clone();

    // Steps are bottom-up; walk them in reverse (outermost first).
    for step in steps.iter().rev() {
        current = match step {
            ExpectedTypeStep::FieldValue(name) => collect_attrset_fields(&current).remove(name)?,
            ExpectedTypeStep::ListElement => extract_list_element_ty(&current)?,
        };
    }

    Some(current)
}

fn try_expected_type_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
    docs: &lang_check::aliases::DocIndex,
) -> Option<Vec<CompletionItem>> {
    let path = collect_expected_type_path(token)?;

    log::debug!("expected_type: steps={:?}", path.steps);

    // Must have at least one nesting step (otherwise callsite completion
    // handles it directly).
    if path.steps.is_empty() {
        return None;
    }

    let fun_expr = path.apply.lambda()?;

    // Resolve the function type (same pattern as try_callsite_completion).
    let fun_ty = match analysis
        .syntax
        .source_map
        .expr_for_node(AstPtr::new(fun_expr.syntax()))
    {
        Some(fun_expr_id) => {
            let &ty_ref = inference.expr_ty_map.get(fun_expr_id)?;
            ty_at(&inference.arena, ty_ref)
        }
        None => {
            let fun_name_text = extract_ident_text(&fun_expr)?;
            find_name_type_by_text(analysis, inference, &fun_name_text)?
        }
    };

    let param_ty = extract_lambda_param(&fun_ty)?;
    let expected_ty = resolve_expected_type(&param_ty, &path.steps)?;

    log::debug!("expected_type_completion: expected_ty={expected_ty}");

    // Collect fields from the expected type. For unions, include fields
    // from ALL variants (the user can construct any variant).
    let mut fields = collect_union_all_fields(&expected_ty);
    if fields.is_empty() {
        return None;
    }

    // Filter out fields already present in the nearest enclosing attrset.
    if let Some(ref attrset_node) = path.nearest_attrset {
        let existing = collect_existing_fields(analysis, attrset_node);
        let existing = if existing.is_empty() {
            collect_existing_fields_from_tree(attrset_node)
        } else {
            existing
        };
        fields.retain(|k, _| !existing.contains(k));
        if fields.is_empty() {
            return None;
        }
    }

    let alias = extract_alias_name(&expected_ty);
    let doc_ctx = alias
        .as_ref()
        .map(|a| (docs, a.as_str(), &[] as &[SmolStr]));

    Some(fields_to_completion_items(&fields, doc_ctx))
}

// ==============================================================================
// Binding type completion: cursor inside `{ }` of an annotated let binding
// ==============================================================================

/// When the cursor is inside an attrset `{ }` that is the value of a let
/// binding with a type annotation, suggest the annotation's fields.
///
/// Example: `let /** type: cfg :: { name: string, port: int } */ cfg = { | }; in cfg`
/// → suggests `name` and `port`.
fn try_binding_type_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
    _docs: &DocIndex,
    file_path: Option<&std::path::Path>,
) -> Option<Vec<CompletionItem>> {
    let node = token.parent()?;

    // Two rnix parse shapes depending on what's inside the `{ }`:
    //
    // 1. `cfg = { name = "x"; }` — AttrSet with key-value bindings:
    //    AttrpathValue(cfg, AttrSet({...}))
    //
    // 2. `cfg = { a }` — bare identifier, rnix thinks it's a lambda pattern:
    //    AttrpathValue(cfg, Lambda(Pattern({a}), ...))
    let (apv, existing) =
        if let Some(attrset_node) = node.ancestors().find_map(rnix::ast::AttrSet::cast) {
            if cursor_is_in_attrset_value(&attrset_node, token.text_range().start()) {
                return None;
            }
            let apv = attrset_node
                .syntax()
                .parent()
                .and_then(rnix::ast::AttrpathValue::cast)?;
            let from_map = collect_existing_fields(analysis, &attrset_node);
            let existing = if from_map.is_empty() {
                collect_existing_fields_from_tree(&attrset_node)
            } else {
                from_map
            };
            (apv, existing)
        } else {
            let pat_node = node.ancestors().find_map(rnix::ast::Pattern::cast)?;
            // rnix parsed `{ a }` as Pattern → Lambda. Walk up:
            // Pattern → Lambda → AttrpathValue
            let lambda_node = pat_node
                .syntax()
                .parent()
                .and_then(rnix::ast::Lambda::cast)?;
            let apv = lambda_node
                .syntax()
                .parent()
                .and_then(rnix::ast::AttrpathValue::cast)?;
            let existing: Vec<SmolStr> = pat_node
                .pat_entries()
                .filter_map(|e| Some(e.ident()?.to_string().into()))
                .collect();
            (apv, existing)
        };

    // Confirm we're inside a LetIn.
    apv.syntax().parent().and_then(rnix::ast::LetIn::cast)?;

    // Extract the binding name from the AttrpathValue.
    let attrpath = apv.attrpath()?;
    let mut attrs = attrpath.attrs();
    let first = attrs.next()?;
    if attrs.next().is_some() {
        return None;
    }
    let binding_name = match first {
        rnix::ast::Attr::Ident(ident) => ident.ident_token()?.text().to_string(),
        _ => return None,
    };

    // Expected fields: from the doc comment annotation (the authoritative
    // source of "what fields should be here"), else from the inferred type.
    let annotated = resolve_annotation_fields(analysis, &binding_name, file_path);
    let expected_fields = match annotated {
        Some(fields) => fields,
        None => {
            let (name_id, _) = analysis
                .syntax
                .module
                .names()
                .find(|(_, name)| name.text == binding_name.as_str())?;
            let &ty_ref = inference.name_ty_map.get(name_id)?;
            collect_attrset_fields(&ty_at(&inference.arena, ty_ref))
        }
    };

    let remaining: BTreeMap<SmolStr, OwnedTy> = expected_fields
        .into_iter()
        .filter(|(k, _)| !existing.contains(k))
        .collect();

    if remaining.is_empty() {
        return None;
    }

    Some(fields_to_completion_items(&remaining, None))
}

/// Resolve annotation fields directly from doc comments when the inferred type
/// doesn't have fields (e.g., annotation applied after early-canonical snapshot).
/// `None` when there is no annotation or it has no fields.
///
/// `file_path` is needed to resolve `import("./path.nix").TypeName` annotations
/// relative to the current file's directory.
fn resolve_annotation_fields(
    analysis: &FileSnapshot,
    binding_name: &str,
    file_path: Option<&std::path::Path>,
) -> Option<BTreeMap<SmolStr, OwnedTy>> {
    // Find the NameId for this binding.
    let (name_id, _) = analysis
        .syntax
        .module
        .names()
        .find(|(_, name)| name.text == binding_name)?;

    // Get doc comments for this name.
    let docs = analysis.syntax.module.type_dec_map.docs_for_name(name_id)?;

    // Parse the doc comments and find the annotation matching the binding name.
    let mut annotation_ty = None;
    for doc in docs.iter() {
        if let Ok(decls) = comment_parser::parse_and_collect(doc) {
            for decl in decls {
                if decl.identifier == binding_name {
                    annotation_ty = Some(decl.type_expr);
                    break;
                }
            }
        }
        if annotation_ty.is_some() {
            break;
        }
    }

    let parsed_ty = annotation_ty?;

    // If the annotation is an ImportType, resolve it by reading the target
    // file's type exports from disk. This handles cross-file annotations like
    // `import("./config.nix").Config` without depending on inference having
    // resolved the import first.
    let resolved_ty = resolve_import_type_annotation(&parsed_ty, file_path);
    let effective_ty = resolved_ty.as_ref().unwrap_or(&parsed_ty);

    // Convert ParsedTy to OutputTy in a temporary arena.
    let registry = lang_check::aliases::TypeAliasRegistry::default();
    let mut arena = lang_ty::TypeArena::new();
    let output_ty =
        lang_check::aliases::parsed_ty_to_output_ty(effective_ty, &registry, &mut arena, 0);
    let root = arena.intern(output_ty);

    let fields = collect_attrset_fields(&ty_at(&Arc::new(arena), root));
    if fields.is_empty() {
        return None;
    }

    Some(fields)
}

/// Resolve a `ParsedTy::ImportType(path, name)` by reading the target file
/// from disk and extracting the named type alias. Returns `None` if the
/// annotation is not an ImportType or resolution fails.
fn resolve_import_type_annotation(
    ty: &comment_parser::ParsedTy,
    file_path: Option<&std::path::Path>,
) -> Option<comment_parser::ParsedTy> {
    let comment_parser::ParsedTy::ImportType(import_path, type_name) = ty else {
        return None;
    };
    let base_dir = file_path?.parent()?;
    let target = base_dir.join(import_path);
    let target_src = std::fs::read_to_string(&target).ok()?;

    // Scan doc comment blocks (/** ... */) for type alias declarations.
    // This avoids depending on the full lower pipeline.
    extract_type_alias_from_source(&target_src, type_name)
}

/// Extract a named type alias from Nix source by scanning `/** ... */` blocks.
fn extract_type_alias_from_source(
    source: &str,
    type_name: &str,
) -> Option<comment_parser::ParsedTy> {
    let mut search_from = 0;
    while let Some(start) = source[search_from..].find("/**") {
        let abs_start = search_from + start + 3; // skip "/**"
        if let Some(end) = source[abs_start..].find("*/") {
            let comment_text = source[abs_start..abs_start + end].trim();
            if let Some((name, body)) = comment_parser::parse_inline_type_alias(comment_text) {
                if name == type_name {
                    return Some(body);
                }
            }
            search_from = abs_start + end + 2;
        } else {
            break;
        }
    }
    None
}

// ==============================================================================
// Inherit completion: `inherit ▊;` and `inherit (expr) ▊;`
// ==============================================================================

fn try_inherit_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<Vec<CompletionItem>> {
    let node = token.parent()?;

    // Walk ancestors to find an enclosing Inherit node.
    let inherit_node = node.ancestors().find_map(rnix::ast::Inherit::cast)?;

    // Collect names already present in this inherit clause so we can filter
    // them out. rnix models each inherited attr as an Ident inside the Inherit.
    let existing: Vec<SmolStr> = inherit_node
        .attrs()
        .filter_map(|attr| match attr {
            rnix::ast::Attr::Ident(ident) => ident.ident_token().map(|t| SmolStr::from(t.text())),
            _ => None,
        })
        .collect();

    let dc = lang_ty::DisplayConfig::completion();

    if let Some(from) = inherit_node.from() {
        // `inherit (expr) ▊;` — suggest fields from the expression's type.
        let expr_node = from.expr()?;
        let expr_ptr = AstPtr::new(expr_node.syntax());
        let expr_id = analysis.syntax.source_map.expr_for_node(expr_ptr)?;
        let &ty_ref = inference.expr_ty_map.get(expr_id)?;
        let fields = collect_attrset_fields(&ty_at(&inference.arena, ty_ref));

        let items = fields
            .iter()
            .filter(|(name, _)| !existing.contains(name))
            .map(|(name, field_ty)| CompletionItem {
                label: name.to_string(),
                kind: Some(CompletionItemKind::FIELD),
                detail: Some(field_ty.normalized().display_truncated(&dc)),
                ..Default::default()
            })
            .collect();

        Some(items)
    } else {
        // `inherit ▊;` — suggest names from the enclosing scope.
        //
        // Find the enclosing LetIn or AttrSet syntax node, map it to an
        // ExprId, and get the scope registered for that expression. In
        // nameres.rs, scope_by_expr records the PARENT scope for LetIn/AttrSet
        // (before bindings are introduced), which is exactly the scope that
        // `inherit` pulls names from.
        let enclosing_expr_id = inherit_node.syntax().ancestors().find_map(|n| {
            // Try LetIn first, then AttrSet.
            if rnix::ast::LetIn::can_cast(n.kind()) || rnix::ast::AttrSet::can_cast(n.kind()) {
                let ptr = AstPtr::new(&n);
                analysis.syntax.source_map.expr_for_node(ptr)
            } else {
                None
            }
        })?;

        let scope_id = analysis.syntax.scopes.scope_for_expr(enclosing_expr_id)?;
        let visible = collect_visible_names(analysis, inference, scope_id);

        let items = visible
            .iter()
            .filter(|(name, _)| !existing.contains(name))
            .map(|(name, ty)| CompletionItem {
                label: name.to_string(),
                kind: Some(completion_kind_for_ty(ty.as_ref())),
                detail: ty.as_ref().map(|ty| ty.normalized().display_truncated(&dc)),
                ..Default::default()
            })
            .collect();

        Some(items)
    }
}

// ==============================================================================
// Identifier completion: catch-all for expression positions
// ==============================================================================

fn try_identifier_completion(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<Vec<CompletionItem>> {
    let scope_id = scope_at_token(analysis, token)?;
    let visible = collect_visible_names(analysis, inference, scope_id);

    let dc = lang_ty::DisplayConfig::completion();
    let items: Vec<CompletionItem> = visible
        .iter()
        .map(|(name, ty)| CompletionItem {
            label: name.to_string(),
            kind: Some(completion_kind_for_ty(ty.as_ref())),
            detail: ty.as_ref().map(|ty| ty.normalized().display_truncated(&dc)),
            ..Default::default()
        })
        .collect();

    Some(items)
}

// ==============================================================================
// Keyword completion: syntax-only, from the tokens before the cursor
// ==============================================================================

type SyntaxToken = rowan::SyntaxToken<rnix::NixLanguage>;
type SyntaxNode = rowan::SyntaxNode<rnix::NixLanguage>;

/// Keywords that start an expression.
const EXPR_KEYWORDS: &[&str] = &["assert", "if", "let", "rec", "with"];
const KW_INHERIT: &str = "inherit";
const KW_IN: &str = "in";
const KW_THEN: &str = "then";
const KW_ELSE: &str = "else";
const KW_OR: &str = "or";

fn keyword_items(token: &SyntaxToken, offset: u32) -> Vec<CompletionItem> {
    keywords(token, rowan::TextSize::from(offset))
        .into_iter()
        .map(|kw| CompletionItem {
            label: kw.to_string(),
            kind: Some(CompletionItemKind::KEYWORD),
            ..Default::default()
        })
        .collect()
}

/// Keywords the grammar allows at the cursor. Contexts that can't be told
/// apart cheaply yield none.
fn keywords(token: &SyntaxToken, offset: rowan::TextSize) -> Vec<&'static str> {
    use rnix::SyntaxKind::*;

    if matches!(
        token.kind(),
        TOKEN_COMMENT | TOKEN_STRING_START | TOKEN_STRING_CONTENT | TOKEN_STRING_END
    ) {
        return Vec::new();
    }

    let Some(anchor) = anchor(token) else {
        return EXPR_KEYWORDS.to_vec();
    };
    if starts_expr(&anchor) {
        return EXPR_KEYWORDS.to_vec();
    }

    if let Some(bindings) = binding_container(&anchor) {
        if bindings.kind() == NODE_LET_IN && !has_token(&bindings, TOKEN_IN) {
            return vec![KW_IN, KW_INHERIT];
        }
        return vec![KW_INHERIT];
    }

    if !ends_operand(&anchor) {
        return Vec::new();
    }

    let or = ends_select(&anchor).then_some(KW_OR);
    or.into_iter()
        .chain(branch_keyword(&anchor, offset))
        .collect()
}

/// The last significant token before the word being typed (or the cursor).
fn anchor(token: &SyntaxToken) -> Option<SyntaxToken> {
    let kind = token.kind();
    let word = kind == rnix::SyntaxKind::TOKEN_IDENT || is_keyword(kind);
    let start = if word || kind.is_trivia() {
        token.prev_token()
    } else {
        Some(token.clone())
    };
    std::iter::successors(start, |t| t.prev_token()).find(|t| !t.kind().is_trivia())
}

fn is_keyword(kind: rnix::SyntaxKind) -> bool {
    use rnix::SyntaxKind::*;
    (TOKEN_ASSERT..=TOKEN_WITH).contains(&kind)
}

fn has_token(node: &SyntaxNode, kind: rnix::SyntaxKind) -> bool {
    node.children_with_tokens().any(|el| el.kind() == kind)
}

/// After `=`, `in`, `:`, `(`, `${`, `if`, `then`, `else`, `assert`, `with`,
/// or the `;` of `with`/`assert`.
fn starts_expr(anchor: &SyntaxToken) -> bool {
    use rnix::SyntaxKind::*;

    match anchor.kind() {
        TOKEN_ASSIGN | TOKEN_IN | TOKEN_COLON | TOKEN_L_PAREN | TOKEN_INTERPOL_START | TOKEN_IF
        | TOKEN_THEN | TOKEN_ELSE | TOKEN_ASSERT | TOKEN_WITH => true,
        TOKEN_SEMICOLON => anchor
            .parent()
            .is_some_and(|p| matches!(p.kind(), NODE_WITH | NODE_ASSERT)),
        _ => false,
    }
}

/// The let or attrset whose next binding starts after `anchor`.
fn binding_container(anchor: &SyntaxToken) -> Option<SyntaxNode> {
    use rnix::SyntaxKind::*;

    let parent = anchor.parent()?;
    let node = match anchor.kind() {
        TOKEN_LET | TOKEN_L_BRACE => parent,
        TOKEN_SEMICOLON if matches!(parent.kind(), NODE_ATTRPATH_VALUE | NODE_INHERIT) => {
            parent.parent()?
        }
        _ => return None,
    };
    matches!(node.kind(), NODE_LET_IN | NODE_ATTR_SET).then_some(node)
}

fn ends_operand(anchor: &SyntaxToken) -> bool {
    use rnix::SyntaxKind::*;
    matches!(
        anchor.kind(),
        TOKEN_IDENT
            | TOKEN_INTEGER
            | TOKEN_FLOAT
            | TOKEN_PATH
            | TOKEN_URI
            | TOKEN_STRING_END
            | TOKEN_R_PAREN
            | TOKEN_R_BRACK
            | TOKEN_R_BRACE
    )
}

/// `anchor` ends the attrpath of a select without a default: `x.y ▊`.
fn ends_select(anchor: &SyntaxToken) -> bool {
    use rnix::SyntaxKind::*;

    let Some(path) = anchor.parent().and_then(|n| n.parent()) else {
        return false;
    };
    if path.kind() != NODE_ATTRPATH || path.text_range().end() != anchor.text_range().end() {
        return false;
    }
    path.parent()
        .is_some_and(|s| s.kind() == NODE_SELECT && !has_token(&s, TOKEN_OR))
}

/// `then` or `else` when `anchor` ends a complete condition or then-branch.
fn branch_keyword(anchor: &SyntaxToken, offset: rowan::TextSize) -> Option<&'static str> {
    use rnix::SyntaxKind::*;

    for node in anchor.parent_ancestors() {
        if node.text_range().end() > offset {
            return None;
        }
        if node.kind() == NODE_IF_ELSE && !has_token(&node, TOKEN_THEN) {
            return Some(KW_THEN);
        }
        if node.kind() == NODE_IF_ELSE && !has_token(&node, TOKEN_ELSE) {
            return Some(KW_ELSE);
        }
        if !is_complete(&node) {
            return None;
        }
    }
    None
}

/// An expression node an if-branch may end with: closed brackets, and
/// let/with/assert/lambda/if once their body has started.
fn is_complete(node: &SyntaxNode) -> bool {
    use rnix::SyntaxKind::*;

    let closer = match node.kind() {
        NODE_IDENT | NODE_LITERAL | NODE_PATH | NODE_SELECT | NODE_ATTRPATH | NODE_APPLY
        | NODE_BIN_OP | NODE_UNARY_OP | NODE_HAS_ATTR => return true,
        NODE_PAREN => TOKEN_R_PAREN,
        NODE_LIST => TOKEN_R_BRACK,
        NODE_ATTR_SET => TOKEN_R_BRACE,
        NODE_STRING => TOKEN_STRING_END,
        NODE_LET_IN => TOKEN_IN,
        NODE_WITH | NODE_ASSERT => TOKEN_SEMICOLON,
        NODE_LAMBDA => TOKEN_COLON,
        NODE_IF_ELSE => TOKEN_ELSE,
        _ => return false,
    };
    has_token(node, closer)
}

// ==============================================================================
// Scope-walking helpers
// ==============================================================================

/// Find the scope at the given token by walking ancestor syntax nodes until one
/// maps to an ExprId with a registered scope.
///
/// When the token is whitespace (e.g. space between `in` and the body
/// expression), the parent node may be a container like LetIn whose registered
/// scope is the OUTER scope. In that case we try the next non-trivia token,
/// which is typically inside the inner expression with the correct scope.
fn scope_at_token(
    analysis: &FileSnapshot,
    token: &rowan::SyntaxToken<rnix::NixLanguage>,
) -> Option<nameres::ScopeId> {
    let effective_token = if matches!(
        token.kind(),
        rnix::SyntaxKind::TOKEN_WHITESPACE | rnix::SyntaxKind::TOKEN_COMMENT
    ) {
        token.next_token().unwrap_or_else(|| token.clone())
    } else {
        token.clone()
    };

    let node = effective_token.parent()?;
    for ancestor in node.ancestors() {
        let ptr = AstPtr::new(&ancestor);
        if let Some(expr_id) = analysis.syntax.source_map.expr_for_node(ptr) {
            if let Some(scope_id) = analysis.syntax.scopes.scope_for_expr(expr_id) {
                return Some(scope_id);
            }
        }
    }
    None
}

/// Collect all names visible at a given scope, walking the scope chain from
/// inner to outer. Inner definitions shadow outer ones (first insertion wins).
///
/// For `WithExpr` scopes, extracts attrset fields from the env expression's
/// inferred type.
///
/// Appends global builtins at lowest priority.
fn collect_visible_names(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    scope_id: nameres::ScopeId,
) -> BTreeMap<SmolStr, Option<OwnedTy>> {
    let mut result: BTreeMap<SmolStr, Option<OwnedTy>> = BTreeMap::new();

    for scope_data in analysis.syntax.scopes.ancestors(scope_id) {
        if let Some(defs) = scope_data.as_definitions() {
            for (name, name_id) in defs {
                result.entry(name.clone()).or_insert_with(|| {
                    let &ty_ref = inference.name_ty_map.get(*name_id)?;
                    Some(ty_at(&inference.arena, ty_ref))
                });
            }
        } else if let Some(with_expr_id) = scope_data.as_with() {
            // The With expression's env is the first child.
            if let Expr::With { env, .. } = &analysis.syntax.module[with_expr_id] {
                if let Some(&env_ty_ref) = inference.expr_ty_map.get(*env) {
                    let env_ty = ty_at(&inference.arena, env_ty_ref);
                    for (field_name, field_ty) in collect_attrset_fields(&env_ty) {
                        result.entry(field_name).or_insert(Some(field_ty));
                    }
                }
            }
        }
    }

    // Append builtins at lowest priority, sourced from the authoritative list
    // in nameres. Extras: `builtins` namespace and keyword-like literals.
    for name in lang_ast::nameres::GLOBAL_BUILTIN_NAMES {
        result.entry(SmolStr::from(*name)).or_insert(None);
    }
    for name in ["builtins", "true", "false", "null"] {
        result.entry(SmolStr::from(name)).or_insert(None);
    }

    result
}

/// Like `collect_visible_names` but doesn't require inference results.
///
/// Uses inference types opportunistically when available (from stale analysis),
/// but produces results even without them. Used as the cold-start fallback
/// when no inference exists yet (file just opened, first analysis in progress).
fn collect_visible_names_no_inference(
    analysis: &FileSnapshot,
    scope_id: nameres::ScopeId,
) -> BTreeMap<SmolStr, Option<OwnedTy>> {
    let mut result: BTreeMap<SmolStr, Option<OwnedTy>> = BTreeMap::new();
    let inference = analysis.inference_result();

    for scope_data in analysis.syntax.scopes.ancestors(scope_id) {
        if let Some(defs) = scope_data.as_definitions() {
            for (name, name_id) in defs {
                result.entry(name.clone()).or_insert_with(|| {
                    let inf = inference?;
                    let &ty_ref = inf.name_ty_map.get(*name_id)?;
                    Some(ty_at(&inf.arena, ty_ref))
                });
            }
        } else if let Some(with_expr_id) = scope_data.as_with() {
            if let Some(inf) = inference {
                if let Expr::With { env, .. } = &analysis.syntax.module[with_expr_id] {
                    if let Some(&env_ty_ref) = inf.expr_ty_map.get(*env) {
                        let env_ty = ty_at(&inf.arena, env_ty_ref);
                        for (field_name, field_ty) in collect_attrset_fields(&env_ty) {
                            result.entry(field_name).or_insert(Some(field_ty));
                        }
                    }
                }
            }
        }
    }

    // Append builtins at lowest priority.
    for name in lang_ast::nameres::GLOBAL_BUILTIN_NAMES {
        result.entry(SmolStr::from(*name)).or_insert(None);
    }
    for name in ["builtins", "true", "false", "null"] {
        result.entry(SmolStr::from(name)).or_insert(None);
    }

    result
}

/// Map a type to the appropriate LSP CompletionItemKind.
fn completion_kind_for_ty(ty: Option<&OwnedTy>) -> CompletionItemKind {
    match ty {
        Some(ty) if is_function_ty(ty) => CompletionItemKind::FUNCTION,
        _ => CompletionItemKind::VARIABLE,
    }
}

/// Check if a type is a function (Lambda), unwrapping Named wrappers.
fn is_function_ty(ty: &OwnedTy) -> bool {
    let ty = ty.through_externs();
    match ty.get() {
        OutputTy::Lambda { .. } => true,
        OutputTy::Named(_, inner) => is_function_ty(&ty_at(&ty.arena, *inner)),
        _ => false,
    }
}

// ==============================================================================
// Type unwrapping helpers
// ==============================================================================

// ==============================================================================
// CompletionItem construction
// ==============================================================================

/// Build completion items from attrset fields, optionally enriching each item
/// with doc comments from the DocIndex.
///
/// `doc_ctx` is `Some((docs, alias_name, path_prefix))` when we know which type
/// alias the fields belong to and the path prefix leading to them. For example,
/// completing `programs.` in a NixOS module gives alias "NixosConfig" with
/// prefix `["programs"]`, so field "steam" looks up
/// `field_doc("NixosConfig", &["programs", "steam"])`.
fn fields_to_completion_items(
    fields: &BTreeMap<SmolStr, OwnedTy>,
    doc_ctx: Option<(&DocIndex, &str, &[SmolStr])>,
) -> Vec<CompletionItem> {
    let dc = lang_ty::DisplayConfig::completion();
    fields
        .iter()
        .map(|(name, ty)| {
            let documentation = doc_ctx.and_then(|(docs, alias, prefix)| {
                let mut path: Vec<SmolStr> = prefix.to_vec();
                path.push(name.clone());
                docs.field_doc(alias, &path).map(|d| {
                    Documentation::MarkupContent(MarkupContent {
                        kind: MarkupKind::Markdown,
                        value: d.to_string(),
                    })
                })
            });

            // Store alias + field path in `data` for completionItem/resolve.
            // This lets the client lazily fetch documentation on highlight.
            let data = doc_ctx.map(|(_, alias, prefix)| {
                let mut path: Vec<&str> = prefix.iter().map(|s| s.as_str()).collect();
                path.push(name.as_str());
                serde_json::json!({ "alias": alias, "path": path })
            });

            CompletionItem {
                label: name.to_string(),
                kind: Some(CompletionItemKind::FIELD),
                detail: Some(ty.normalized().display_truncated(&dc)),
                documentation,
                data,
                ..Default::default()
            }
        })
        .collect()
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    use crate::project_config::{ContextConfig, ProjectConfig};
    use crate::test_util::{find_offset, parse_markers, TestAnalysis, TestDb};
    use indoc::indoc;
    use lang_check::aliases::TypeAliasRegistry;

    /// Analyze source and get completions at a given byte offset.
    fn complete_at(src: &str, offset: u32) -> Vec<CompletionItem> {
        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let pos = analysis.syntax.line_index.position(offset);
        let docs = DocIndex::new();

        match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        }
    }

    fn labels(items: &[CompletionItem]) -> Vec<&str> {
        items.iter().map(|i| i.label.as_str()).collect()
    }

    /// Run completions at all marker positions. Returns marker → completions.
    fn complete_at_markers(src: &str) -> BTreeMap<u32, Vec<CompletionItem>> {
        let markers = parse_markers(src);
        assert!(!markers.is_empty(), "no markers found in source");

        let t = TestAnalysis::new(src);
        let analysis = t.snapshot();
        let docs = DocIndex::new();

        markers
            .into_iter()
            .map(|(num, offset)| {
                let pos = analysis.syntax.line_index.position(offset);
                let items = match completion(
                    &analysis,
                    pos,
                    &t.root,
                    &docs,
                    &analysis.syntax.line_index,
                    None,
                ) {
                    Some(CompletionResponse::Array(items)) => items,
                    _ => Vec::new(),
                };
                (num, items)
            })
            .collect()
    }

    // ------------------------------------------------------------------
    // Dot completion
    // ------------------------------------------------------------------

    #[test]
    fn dot_completion_simple() {
        let src = indoc! {r#"
            let lib = { x = 1; y = "hello"; };
            in lib.
            #      ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(names.contains(&"x"), "should complete x, got: {names:?}");
        assert!(names.contains(&"y"), "should complete y, got: {names:?}");
    }

    #[test]
    fn dot_completion_nested() {
        let src = indoc! {r#"
            let lib = { strings = { concat = 1; sep = 2; }; };
            in lib.strings.
            #              ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"concat"),
            "should complete concat, got: {names:?}"
        );
        assert!(
            names.contains(&"sep"),
            "should complete sep, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // Callsite completion
    // ------------------------------------------------------------------

    #[test]
    fn callsite_completion_basic() {
        let src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { }
            #     ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"name"),
            "should complete name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "should complete src, got: {names:?}"
        );
    }

    #[test]
    fn dot_completion_inside_list() {
        let src = indoc! {r#"
            let pkgs = { hello = 1; gcc = 2; };
            in [ pkgs. ]
            #         ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"hello"),
            "should complete hello inside list, got: {names:?}"
        );
        assert!(
            names.contains(&"gcc"),
            "should complete gcc inside list, got: {names:?}"
        );
    }

    #[test]
    fn dot_completion_lambda_param() {
        // When a function is called BEFORE the incomplete expression, the call
        // site parses cleanly and its argument type constrains the lambda parameter.
        // The lambda param fallback extracts the param type from the Lambda's
        // canonicalized type.
        let src = indoc! {r#"
            let f = pkgs: pkgs;
                r = f { hello = 1; gcc = 2; };
            in r.
            #    ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"hello"),
            "should complete hello from called lambda, got: {names:?}"
        );
        assert!(
            names.contains(&"gcc"),
            "should complete gcc from called lambda, got: {names:?}"
        );
    }

    #[test]
    fn dot_completion_lambda_param_body() {
        // Inside a lambda body, the parameter's type comes from the Lambda's
        // own canonicalized type. When the lambda body already uses known
        // fields from the parameter, those fields appear in completions.
        let src = r#"let f = pkgs: pkgs.name + pkgs.; in f { name = "x"; src = ./.; }"#;
        let offset = find_offset(src, "pkgs.;") + 5;
        let items = complete_at(src, offset);
        let names = labels(&items);
        // The lambda param type captures within-body constraints: at minimum
        // "name" (from `pkgs.name`). "src" comes from the call site which
        // may or may not survive rnix error recovery.
        assert!(
            names.contains(&"name"),
            "should complete name from within-body constraint, got: {names:?}"
        );
    }

    #[test]
    fn dot_completion_map_lambda_param() {
        // The param's type comes only from `map`'s element var, linked to
        // the list's element type.
        let src = indoc! {r#"
            builtins.map (a: a.value) [ { name = "n"; value = 1; } ]
            #                  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(names.contains(&"name"), "got: {names:?}");
        assert!(names.contains(&"value"), "got: {names:?}");
    }

    /// The param's only bounds are vars: `map`'s element var, fed by a
    /// stub's result element.
    #[test]
    fn dot_completion_map_lambda_param_var_bounds() {
        let stubs = "val attrsToList :: { _: a, ... } -> [{ name: string, value: a }];";
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            arg: map (a: a.value) (attrsToList arg)
            #              ^1
        "#};
        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &DocIndex::new(),
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(names.contains(&"name"), "got: {names:?}");
        assert!(names.contains(&"value"), "got: {names:?}");
    }

    #[test]
    fn dot_completion_pat_param() {
        // Pattern parameter: `{ pkgs, ... }: body`. The patfield's type is
        // extracted from the Lambda param type's matching field.
        // When the patfield is used with known selectors, those appear.
        let src = r#"let f = { pkgs, ... }: pkgs.name + pkgs.; in f { pkgs = { name = "x"; src = ./.; }; }"#;
        let offset = find_offset(src, "pkgs.;") + 5;
        let items = complete_at(src, offset);
        let names = labels(&items);
        assert!(
            names.contains(&"name"),
            "should complete name from within-body usage, got: {names:?}"
        );
    }

    /// Dot completion on a pattern field annotated with a type alias.
    /// The alias provides the attrset type without a concrete call site.
    #[test]
    fn dot_completion_alias_typed_pat_field() {
        use lang_check::aliases::TypeAliasRegistry;

        let stubs = r#"
            type Pkgs = { lib: { id: a -> a, ... }, hello: string, ... };
        "#;
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            {
              # type: pkgs :: Pkgs
              pkgs,
              ...
            }:
            pkgs.
            #    ^1
        "#};

        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let docs = DocIndex::new();

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            names.contains(&"lib"),
            "should complete `lib` from Pkgs alias, got: {names:?}"
        );
        assert!(
            names.contains(&"hello"),
            "should complete `hello` from Pkgs alias, got: {names:?}"
        );
    }

    /// Regression test: dot completion works when using a fresh parse tree
    /// against stale analysis results. This simulates the real LSP scenario
    /// where the user types `.` (a trigger character) and the editor sends
    /// completion before the debounced analysis finishes.
    #[test]
    fn dot_completion_with_stale_analysis() {
        use crate::convert::LineIndex;

        // Step 1: Analyze the file WITHOUT the trailing dot.
        let stale_src = indoc! {r#"
            let lib = { x = 1; y = "hello"; };
            in lib
        "#};
        let t = TestAnalysis::new(stale_src);
        let stale_analysis = t.snapshot();

        // Step 2: The user types `.` — fresh text has `lib.` but analysis
        // is still from the pre-dot version.
        let fresh_src = indoc! {r#"
            let lib = { x = 1; y = "hello"; };
            in lib.
        "#};
        let fresh_root = rnix::Root::parse(fresh_src).tree();
        let fresh_line_index = LineIndex::new(fresh_src);

        // Cursor is right after the `.`
        let dot_offset = fresh_src.rfind('.').unwrap() as u32 + 1;
        let pos = fresh_line_index.position(dot_offset);
        let docs = DocIndex::new();

        let items = match completion(
            &stale_analysis,
            pos,
            &fresh_root,
            &docs,
            &fresh_line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            names.contains(&"x"),
            "stale analysis + fresh parse should complete x, got: {names:?}"
        );
        assert!(
            names.contains(&"y"),
            "stale analysis + fresh parse should complete y, got: {names:?}"
        );
    }

    #[test]
    fn callsite_completion_filters_existing() {
        let src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { name = "x"; }
            #                  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"name"),
            "should NOT complete already-present name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "should complete src, got: {names:?}"
        );
    }

    #[test]
    fn callsite_completion_with_defaults() {
        // Regression test: functions with `? null` defaults should still
        // offer callsite completion for all pattern fields.
        let src = indoc! {r#"
            let
              f = { args, name, script, pasta ? null, paths ? null }: name;
            in f { }
            #      ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"args"),
            "should complete args, got: {names:?}"
        );
        assert!(
            names.contains(&"name"),
            "should complete name, got: {names:?}"
        );
        assert!(
            names.contains(&"script"),
            "should complete script, got: {names:?}"
        );
        assert!(
            names.contains(&"pasta"),
            "should complete pasta, got: {names:?}"
        );
        assert!(
            names.contains(&"paths"),
            "should complete paths, got: {names:?}"
        );
    }

    /// Callsite completion when the call is in a let-binding value (not body).
    /// This matches the real-world pattern: `foo = bubblewrap_helper { };`.
    #[test]
    fn callsite_completion_in_let_binding() {
        let src = indoc! {r#"
            let
              f = { args, name, script, pasta ? null, paths ? null }: name;
              foo = f { }
              #        ^1
            ;
            in foo
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"args"),
            "should complete args in let binding, got: {names:?}"
        );
        assert!(
            names.contains(&"name"),
            "should complete name in let binding, got: {names:?}"
        );
    }

    /// Regression test: callsite completion works when using a fresh parse
    /// tree against stale analysis results. This simulates the real LSP
    /// scenario where the user adds `f { }` and the editor sends completion
    /// before the debounced analysis finishes.
    #[test]
    fn callsite_completion_with_stale_analysis() {
        use crate::convert::LineIndex;

        // Step 1: Analyze the file WITHOUT the callsite.
        let stale_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f
        "#};
        let t = TestAnalysis::new(stale_src);
        let stale_analysis = t.snapshot();

        // Step 2: The user types ` { }` — fresh text has the callsite but
        // analysis is still from the pre-callsite version.
        let fresh_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { }
            #     ^1
        "#};
        let fresh_root = rnix::Root::parse(fresh_src).tree();
        let fresh_line_index = LineIndex::new(fresh_src);
        let markers = parse_markers(fresh_src);
        let docs = DocIndex::new();

        let pos = fresh_line_index.position(markers[&1]);
        let items = match completion(
            &stale_analysis,
            pos,
            &fresh_root,
            &docs,
            &fresh_line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            names.contains(&"name"),
            "stale analysis + fresh callsite should complete name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "stale analysis + fresh callsite should complete src, got: {names:?}"
        );
    }

    /// Regression test: callsite completion with stale analysis correctly
    /// filters out fields already present in the fresh attrset literal.
    #[test]
    fn callsite_completion_with_stale_analysis_filters_existing() {
        use crate::convert::LineIndex;

        let stale_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f
        "#};
        let t = TestAnalysis::new(stale_src);
        let stale_analysis = t.snapshot();

        let fresh_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { name = "x"; }
            #                  ^1
        "#};
        let fresh_root = rnix::Root::parse(fresh_src).tree();
        let fresh_line_index = LineIndex::new(fresh_src);
        let markers = parse_markers(fresh_src);
        let docs = DocIndex::new();

        let pos = fresh_line_index.position(markers[&1]);
        let items = match completion(
            &stale_analysis,
            pos,
            &fresh_root,
            &docs,
            &fresh_line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            !names.contains(&"name"),
            "should NOT complete already-present name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "stale analysis + fresh callsite should complete src, got: {names:?}"
        );
    }

    /// Regression test: callsite completion for a complex function whose body
    /// contains many let-bindings, if-else chains, and nested lambdas. This
    /// mirrors the real-world `bubblewrap_helper` from `test/null_default.nix`
    /// where the simple `callsite_completion_in_let_binding` test passes but
    /// the full file fails.
    #[test]
    fn callsite_completion_complex_function() {
        // Simplified version of the real file — uses the same structure
        // (top-level pattern lambda, lib bindings, complex function body)
        // but without external nixpkgs dependencies.
        let src = indoc! {r#"
            {
              pkgs,
            }:
            let
              lib = pkgs.lib;

              bubblewrap_helper =
                {
                  args,
                  name,
                  script,
                  pasta ? null,
                  paths ? null,
                }:
                let
                  inner_script = pkgs.writeShellScript name script;

                  bindTypes = {
                    ro = "--ro-bind";
                    ro_maybe = "--ro-bind-try";
                    rw = "--bind";
                    rw_maybe = "--bind-try";
                    dev_maybe = "--dev-bind-try";
                  };

                  renderArg =
                    arg':
                    let
                      arg = if builtins.isString arg' then { escaped = arg'; } else arg';
                    in
                    if !(arg.cond or true) then
                      ""
                    else if arg ? escaped then
                      lib.escapeShellArg arg.escaped
                    else if arg ? unescaped then
                      arg.unescaped
                    else if arg ? tmpfs then
                      "--tmpfs ${arg.tmpfs}"
                    else if arg ? setenv then
                      "--setenv ${lib.escapeShellArg arg.setenv} ${lib.escapeShellArg arg.value}"
                    else
                      let
                        kind = lib.findFirst (k: arg ? ${k}) null (builtins.attrNames bindTypes);
                      in
                      if kind == null then
                        builtins.throw "Unsupported bwrap argument: ${builtins.toJSON arg}"
                      else
                        "${bindTypes.${kind}} ${arg.src or arg.${kind}} ${arg.${kind}}";
                  bwrap_args = lib.concatMapStringsSep " " renderArg args;

                  pastaFlags = lib.optionalString (pasta != null) (
                    let
                      hasTcp = pasta.tcpForward or [ ] != [ ];
                      hasUdp = pasta.udpForward or [ ] != [ ];
                      tcpFlags =
                        if hasTcp then "-t none -T ${lib.concatMapStringsSep "," builtins.toString pasta.tcpForward}" else "-t none";
                      udpFlags =
                        if hasUdp then "-u none -U ${lib.concatMapStringsSep "," builtins.toString pasta.udpForward}" else "-u none";
                      extraFlags = lib.concatStringsSep " " (pasta.extraFlags or [ ]);
                    in
                    lib.concatStringsSep " " (
                      lib.filter (s: s != "") [
                        tcpFlags
                        udpFlags
                        extraFlags
                      ]
                    )
                  );
                  bwrap_cmd = ''${pkgs.bubblewrap}/bin/bwrap ${bwrap_args} ${inner_script} "$@"'';

                  main_cmd =
                    if pasta == null then
                      bwrap_cmd
                    else
                      "${pkgs.passt}/bin/pasta --config-net ${pastaFlags} -- ${bwrap_cmd}";

                in
                "${main_cmd}";

              foo = bubblewrap_helper { }
              #                        ^1
            ;
            in
            {
              inherit bubblewrap_helper;
            }
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"args"),
            "should complete args for complex function, got: {names:?}"
        );
        assert!(
            names.contains(&"name"),
            "should complete name for complex function, got: {names:?}"
        );
        assert!(
            names.contains(&"script"),
            "should complete script for complex function, got: {names:?}"
        );
        assert!(
            names.contains(&"pasta"),
            "should complete pasta for complex function, got: {names:?}"
        );
    }

    /// Callsite completion with a partial identifier already typed.
    /// Simulates the real-world scenario of typing `en` inside `f { en| }`.
    /// VS Code auto-triggers completion when typing identifier characters.
    #[test]
    fn callsite_completion_with_partial_identifier() {
        let src = indoc! {r#"
            let f = { enable ? false, name, src, ... }: name;
            in f { en }
            #       ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // Should still offer callsite fields, not just identifier completion
        assert!(
            names.contains(&"enable"),
            "should complete enable, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // Callsite completion must NOT fire inside a field value
    // ------------------------------------------------------------------

    /// Callsite completion should not fire when cursor is inside a list
    /// that is a field value of the callsite attrset.
    #[test]
    fn callsite_completion_not_inside_list_value() {
        let src = indoc! {r#"
            let
              f = { args, name, script }: name;
            in f { args = [  ]; }
            #               ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"args"),
            "should NOT suggest callsite fields inside list value, got: {names:?}"
        );
        assert!(
            !names.contains(&"name"),
            "should NOT suggest callsite fields inside list value, got: {names:?}"
        );
    }

    /// Callsite completion should not fire when cursor is inside a nested
    /// attrset that is a field value.
    #[test]
    fn callsite_completion_not_inside_attrset_value() {
        let src = indoc! {r#"
            let
              f = { config, name }: name;
            in f { config = {  }; }
            #                 ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"config"),
            "should NOT suggest callsite fields inside nested attrset value, got: {names:?}"
        );
        assert!(
            !names.contains(&"name"),
            "should NOT suggest callsite fields inside nested attrset value, got: {names:?}"
        );
    }

    /// Regression: top-level callsite completion still works after the
    /// cursor-in-value guard.
    #[test]
    fn callsite_completion_still_works_after_value_guard() {
        let src = indoc! {r#"
            let
              f = { args, name, script }: name;
            in f { args = []; }
            #                  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"name"),
            "should still complete name at top level, got: {names:?}"
        );
        assert!(
            names.contains(&"script"),
            "should still complete script at top level, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // Binding type completion (annotation-based)
    // ------------------------------------------------------------------

    #[test]
    fn binding_type_completion_basic() {
        let src = indoc! {r#"
            let
                /** type: cfg :: { name: string, debug: bool, port: int } */
                cfg = { };
            #           ^1
            in cfg
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"name"),
            "should complete name from annotation, got: {names:?}"
        );
        assert!(
            names.contains(&"debug"),
            "should complete debug from annotation, got: {names:?}"
        );
        assert!(
            names.contains(&"port"),
            "should complete port from annotation, got: {names:?}"
        );
    }

    #[test]
    fn binding_type_completion_filters_existing() {
        let src = indoc! {r#"
            let
                /** type: cfg :: { name: string, debug: bool, port: int } */
                cfg = { name = "x";  };
            #                       ^1
            in cfg
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"name"),
            "should NOT complete already-present name, got: {names:?}"
        );
        assert!(
            names.contains(&"debug"),
            "should complete debug, got: {names:?}"
        );
        assert!(
            names.contains(&"port"),
            "should complete port, got: {names:?}"
        );
    }

    #[test]
    fn binding_type_completion_import_type() {
        // Cross-file import type annotation: the annotation references a type
        // alias declared in another file via import("./config.nix").Config.
        let temp_dir =
            std::env::temp_dir().join(format!("tix_import_type_test_{}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        // Write the config file with a Config type alias.
        let config_src = indoc! {r#"
            /**
              type Config = { name: string, debug: bool, port: int, ... };
            */
            { name, debug ? false, port ? 8080, ... }:
            {
                greeting = "Hello, ${name}!";
            }
        "#};
        std::fs::write(temp_dir.join("config.nix"), config_src).unwrap();

        // Write the app file that imports Config.
        let app_src = indoc! {r#"
            let
                /**
                  type: cfg :: import("./config.nix").Config
                */
                cfg = {  };
            #           ^1
            in cfg
        "#};
        let app_path = temp_dir.join("app.nix");
        std::fs::write(&app_path, app_src).unwrap();

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(app_path.clone(), app_src.to_string());

        let analysis = state.snapshot(&app_path);
        let root = rnix::Root::parse(app_src).tree();
        let markers = parse_markers(app_src);
        let docs = &state.registry.docs;
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let items = match completion(
            &analysis,
            pos,
            &root,
            docs,
            &analysis.syntax.line_index,
            Some(&app_path),
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };

        let names = labels(&items);
        assert!(
            names.contains(&"name"),
            "should complete name from imported Config type, got: {names:?}"
        );
        assert!(
            names.contains(&"debug"),
            "should complete debug from imported Config type, got: {names:?}"
        );
        assert!(
            names.contains(&"port"),
            "should complete port from imported Config type, got: {names:?}"
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    // ------------------------------------------------------------------
    // Identifier completion
    // ------------------------------------------------------------------

    #[test]
    fn identifier_in_let_body() {
        let src = indoc! {r#"
            let x = 1; y = "hello";
            in x
            #  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(names.contains(&"x"), "should suggest x, got: {names:?}");
        assert!(names.contains(&"y"), "should suggest y, got: {names:?}");
    }

    #[test]
    fn identifier_in_list() {
        let src = indoc! {r#"
            let pkgs = 1;
            in [ pkgs ]
            #    ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"pkgs"),
            "should suggest pkgs, got: {names:?}"
        );
    }

    #[test]
    fn identifier_includes_builtins() {
        let src = indoc! {r#"
            let x = 1;
            in x
            #  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"import"),
            "should suggest import, got: {names:?}"
        );
        assert!(names.contains(&"map"), "should suggest map, got: {names:?}");
        assert!(
            names.contains(&"true"),
            "should suggest true, got: {names:?}"
        );
        assert!(
            names.contains(&"null"),
            "should suggest null, got: {names:?}"
        );
    }

    #[test]
    fn identifier_function_kind() {
        let src = indoc! {r#"
            let f = x: x;
            in f
            #  ^1
        "#};
        let results = complete_at_markers(src);
        let f_item = results[&1]
            .iter()
            .find(|i| i.label == "f")
            .expect("should have f");
        assert_eq!(
            f_item.kind,
            Some(CompletionItemKind::FUNCTION),
            "lambda-typed name should get FUNCTION kind"
        );
    }

    // ------------------------------------------------------------------
    // Keyword completion
    // ------------------------------------------------------------------

    /// Keyword labels offered at each marker, sorted.
    fn keywords_at_markers(src: &str) -> BTreeMap<u32, Vec<String>> {
        complete_at_markers(src)
            .into_iter()
            .map(|(num, items)| {
                let mut kws: Vec<String> = items
                    .into_iter()
                    .filter(|i| i.kind == Some(CompletionItemKind::KEYWORD))
                    .map(|i| i.label)
                    .collect();
                kws.sort();
                (num, kws)
            })
            .collect()
    }

    const EXPR_KWS: [&str; 5] = ["assert", "if", "let", "rec", "with"];

    #[test]
    fn keywords_at_expression_start() {
        let src = indoc! {"
            let a = x;
            #       ^1
            in [ (y) ({ b = z: w; }) ]
            #  ^2 ^3        ^4 ^5
        "};
        let kws = keywords_at_markers(src);
        for marker in [1, 2, 3, 4, 5] {
            assert_eq!(kws[&marker], EXPR_KWS, "marker {marker}");
        }
    }

    #[test]
    fn keywords_at_binding_start() {
        let src = indoc! {"
            { a = let b = 1; c = 2; in b; d = 3; }
            #         ^1     ^2           ^3
        "};
        let kws = keywords_at_markers(src);
        assert_eq!(kws[&1], ["inherit"]);
        assert_eq!(kws[&2], ["inherit"]);
        assert_eq!(kws[&3], ["inherit"]);
    }

    #[test]
    fn keywords_in_unfinished_let() {
        let src = indoc! {"
            let a = 1;
              b
            # ^1
        "};
        assert_eq!(keywords_at_markers(src)[&1], ["in", "inherit"]);
    }

    #[test]
    fn keywords_after_if_condition() {
        let src = indoc! {"
            if c t
            #     ^1
        "};
        assert_eq!(keywords_at_markers(src)[&1], ["then"]);
    }

    #[test]
    fn keywords_after_then_branch() {
        let src = indoc! {"
            if c then let a = 1; in a e
            #                          ^1
        "};
        assert_eq!(keywords_at_markers(src)[&1], ["else"]);
    }

    #[test]
    fn keywords_after_select() {
        let src = indoc! {"
            let x = { y = 1; }; in x.y o
            #                           ^1
        "};
        assert_eq!(keywords_at_markers(src)[&1], ["or"]);
    }

    #[test]
    fn no_keywords_outside_keyword_positions() {
        let src = indoc! {r#"
            let x = { y = 1; }; in [ x.y "a b" (1 + x) { p.q = 1; inherit x z; } (if x then [ x y ]) ]
            #                          ^1   ^2      ^3     ^4               ^5                  ^6
        "#};
        let kws = keywords_at_markers(src);
        for marker in [1, 2, 3, 4, 5, 6] {
            assert!(
                kws[&marker].is_empty(),
                "marker {marker}: {:?}",
                kws[&marker]
            );
        }
    }

    // ------------------------------------------------------------------
    // Stale-analysis completion (fresh tree against stale inference)
    // ------------------------------------------------------------------

    /// Analyze stale source, then run the unified completion() with a fresh
    /// parse of different source. Simulates the pending_text scenario: the
    /// analysis is from a previous version of the file, but the fresh text
    /// has a new edit (e.g. appended `.` or `{ }`).
    fn stale_completion_at_markers(
        stale_src: &str,
        fresh_src: &str,
    ) -> BTreeMap<u32, Vec<CompletionItem>> {
        let markers = parse_markers(fresh_src);
        assert!(!markers.is_empty(), "no markers found in fresh source");

        let t = TestAnalysis::new(stale_src);
        let stale_analysis = t.snapshot();

        let fresh_root = rnix::Root::parse(fresh_src).tree();
        let fresh_line_index = crate::convert::LineIndex::new(fresh_src);
        let docs = DocIndex::new();

        markers
            .into_iter()
            .map(|(num, offset)| {
                let pos = fresh_line_index.position(offset);
                let items = match completion(
                    &stale_analysis,
                    pos,
                    &fresh_root,
                    &docs,
                    &fresh_line_index,
                    None,
                ) {
                    Some(CompletionResponse::Array(items)) => items,
                    _ => Vec::new(),
                };
                (num, items)
            })
            .collect()
    }

    #[test]
    fn stale_returns_identifiers() {
        // Stale source doesn't have the trailing expression; fresh source does.
        // Completion should still find scope names from the stale analysis's
        // scope chain.
        let stale_src = indoc! {r#"
            let x = 1; y = "hello";
            in x
        "#};
        let fresh_src = indoc! {r#"
            let x = 1; y = "hello";
            in x + y
            #  ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(names.contains(&"x"), "should suggest x, got: {names:?}");
        assert!(names.contains(&"y"), "should suggest y, got: {names:?}");
    }

    #[test]
    fn stale_includes_builtins() {
        let stale_src = "let x = 1; in x";
        let fresh_src = indoc! {r#"
            let x = 1; in x
            #              ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"import"),
            "should include builtins, got: {names:?}"
        );
        assert!(
            names.contains(&"true"),
            "should include true, got: {names:?}"
        );
    }

    #[test]
    fn stale_dot_completion_simple() {
        // When fresh_text has a `.` that triggers completion, the unified
        // completion should provide dot completion via name-text lookup
        // against stale analysis. The definition's type hasn't changed,
        // only the cursor position is new.
        let stale_src = indoc! {r#"
            let lib = { x = 1; y = 2; };
            in lib
        "#};
        let fresh_src = indoc! {r#"
            let lib = { x = 1; y = 2; };
            in lib.
            #      ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"x"),
            "stale should dot-complete x, got: {names:?}"
        );
        assert!(
            names.contains(&"y"),
            "stale should dot-complete y, got: {names:?}"
        );
    }

    #[test]
    fn stale_dot_completion_new_line() {
        // The key scenario: user adds a new line with `lib.`, shifting all
        // ranges. Source_map can't find the base expr, but the name-text
        // fallback in try_dot_completion resolves the type.
        let stale_src = indoc! {r#"
            let lib = { x = 1; y = 2; };
            in lib
        "#};
        let fresh_src = indoc! {r#"
            let lib = { x = 1; y = 2; };
            in
              lib.
            #     ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"x"),
            "stale should dot-complete x on new line, got: {names:?}"
        );
        assert!(
            names.contains(&"y"),
            "stale should dot-complete y on new line, got: {names:?}"
        );
    }

    #[test]
    fn stale_dot_completion_nested() {
        // Nested dot completion: `lib.strings.` on a new line.
        let stale_src = indoc! {r#"
            let lib = { strings = { concat = 1; sep = 2; }; };
            in lib
        "#};
        let fresh_src = indoc! {r#"
            let lib = { strings = { concat = 1; sep = 2; }; };
            in
              lib.strings.
            #             ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"concat"),
            "stale should dot-complete concat, got: {names:?}"
        );
        assert!(
            names.contains(&"sep"),
            "stale should dot-complete sep, got: {names:?}"
        );
    }

    #[test]
    fn stale_callsite_completion() {
        // When the user adds a call site `f { }` that doesn't exist in the
        // stale analysis, the source_map can't find the Apply node. The
        // name-text fallback in try_callsite_completion resolves the function
        // type by identifier text.
        let stale_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f
        "#};
        let fresh_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { }
            #     ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"name"),
            "stale should callsite-complete name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "stale should callsite-complete src, got: {names:?}"
        );
    }

    #[test]
    fn stale_callsite_completion_filters_existing() {
        // Existing fields in the fresh tree should be filtered out, even
        // though the attrset doesn't exist in the stale analysis.
        let stale_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f
        "#};
        let fresh_src = indoc! {r#"
            let f = { name, src, ... }: name;
            in f { name = "x"; }
            #                  ^1
        "#};
        let results = stale_completion_at_markers(stale_src, fresh_src);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"name"),
            "stale should NOT complete already-present name, got: {names:?}"
        );
        assert!(
            names.contains(&"src"),
            "stale should complete src, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // With-scope completion
    // ------------------------------------------------------------------

    #[test]
    fn with_scope_completion() {
        let src = indoc! {r#"
            let pkgs = { hello = 1; gcc = 2; };
            in with pkgs; [ hello ]
            #               ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"hello"),
            "should suggest hello from with, got: {names:?}"
        );
        assert!(
            names.contains(&"gcc"),
            "should suggest gcc from with, got: {names:?}"
        );
        // Outer let-bindings should also be visible.
        assert!(
            names.contains(&"pkgs"),
            "should suggest pkgs from outer let, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // Expected-type completion (value position inside callsite arguments)
    // ------------------------------------------------------------------

    /// Core feature: cursor inside a list value of a callsite attrset
    /// should suggest fields from ALL union variants of the expected
    /// element type.
    #[test]
    fn expected_type_completion_list_element_union() {
        use lang_check::aliases::TypeAliasRegistry;

        // Use `val` declaration so the function type is fully specified
        // (annotations on let bindings don't expand alias internals).
        let stubs = r#"
            type BwrapArg = { escaped: string } | { tmpfs: string } | { unescaped: string };
            val f :: { args: [BwrapArg], name: string } -> string;
        "#;
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            f { args = [  ]; }
            #           ^1
        "#};

        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let docs = DocIndex::new();

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            names.contains(&"escaped"),
            "should suggest escaped from union variant, got: {names:?}"
        );
        assert!(
            names.contains(&"tmpfs"),
            "should suggest tmpfs from union variant, got: {names:?}"
        );
        assert!(
            names.contains(&"unescaped"),
            "should suggest unescaped from union variant, got: {names:?}"
        );
    }

    /// Expected-type completion for a nested attrset field inside a callsite.
    #[test]
    fn expected_type_completion_nested_attrset_field() {
        use lang_check::aliases::TypeAliasRegistry;

        let stubs = r#"
            type Pasta = { tcpForward: [int], udpForward: [int], extraFlags: [string] };
            val f :: { pasta: Pasta, name: string } -> string;
        "#;
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            f { pasta = {  }; }
            #            ^1
        "#};

        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let docs = DocIndex::new();

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            names.contains(&"tcpForward"),
            "should suggest tcpForward from Pasta type, got: {names:?}"
        );
        assert!(
            names.contains(&"udpForward"),
            "should suggest udpForward, got: {names:?}"
        );
        assert!(
            names.contains(&"extraFlags"),
            "should suggest extraFlags, got: {names:?}"
        );
    }

    /// When the expected type at cursor has no attrset fields (e.g. a
    /// TyVar from an unconstrained parameter), expected-type completion
    /// returns nothing and falls through to identifier completion.
    #[test]
    fn expected_type_falls_through_for_unconstrained() {
        let src = indoc! {r#"
            let
              f = { name, src }: name;
            in f { src = [  ]; }
            #             ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // `src` is unused in body → TyVar → list element is TyVar → no fields.
        // Should fall through to identifier completion.
        assert!(
            names.contains(&"f"),
            "should fall through to identifier completion, got: {names:?}"
        );
        // Should NOT contain callsite fields
        assert!(
            !names.contains(&"name"),
            "should NOT suggest callsite fields inside a value, got: {names:?}"
        );
    }

    /// Expected-type completion should filter out fields already present
    /// in the nearest enclosing attrset.
    #[test]
    fn expected_type_filters_existing_nested_fields() {
        use lang_check::aliases::TypeAliasRegistry;

        let stubs = r#"
            type Pasta = { tcpForward: [int], udpForward: [int], extraFlags: [string] };
            val f :: { pasta: Pasta, name: string } -> string;
        "#;
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            f { pasta = { tcpForward = [];  }; }
            #                              ^1
        "#};

        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let docs = DocIndex::new();

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let names = labels(&items);
        assert!(
            !names.contains(&"tcpForward"),
            "should NOT suggest already-present tcpForward, got: {names:?}"
        );
        assert!(
            names.contains(&"udpForward"),
            "should suggest udpForward, got: {names:?}"
        );
    }

    /// Expected-type completion with purely inferred types (no stubs).
    #[test]
    fn expected_type_completion_inferred_from_body() {
        let src = indoc! {r#"
            let
              f = { items }:
                builtins.map (item: "${item.name}: ${item.value}") items;
            in f { items = [  ]; }
            #                ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"name"),
            "should suggest name from inferred list element type, got: {names:?}"
        );
        assert!(
            names.contains(&"value"),
            "should suggest value from inferred list element type, got: {names:?}"
        );
    }

    /// Expected-type completion items include type detail and kind.
    #[test]
    fn expected_type_completion_includes_detail() {
        use lang_check::aliases::TypeAliasRegistry;

        let stubs = r#"
            type BwrapArg = { escaped: string } | { tmpfs: string };
            val f :: { args: [BwrapArg] } -> string;
        "#;
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            f { args = [  ]; }
            #           ^1
        "#};

        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let docs = DocIndex::new();

        let items = match completion(
            &analysis,
            pos,
            &t.root,
            &docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };
        let escaped_item = items.iter().find(|i| i.label == "escaped");
        assert!(escaped_item.is_some(), "should have escaped item");
        assert!(
            escaped_item.unwrap().detail.is_some(),
            "escaped item should have type detail"
        );
        assert_eq!(
            escaped_item.unwrap().kind,
            Some(CompletionItemKind::FIELD),
            "expected-type items should have FIELD kind"
        );
    }

    /// Type details name vars `a`, `b`, ... like hover, not by their
    /// inference-internal index (which shifts with unrelated edits).
    #[test]
    fn completion_detail_normalizes_type_vars() {
        let stubs = "val lib :: { all: (a -> bool) -> [a] -> bool };";
        let file = comment_parser::parse_tix_file(stubs).expect("parse stubs");
        let mut registry = TypeAliasRegistry::new();
        registry.load_tix_file(&file);

        let src = indoc! {r#"
            let
              id = x: x;
            in [ id lib.all ]
            #     ^1    ^2
        "#};
        let t = TestAnalysis::with_registry(src, registry);
        let analysis = t.snapshot();
        let docs = DocIndex::new();
        let markers = parse_markers(src);

        let detail = |marker: u32, label: &str| {
            let line_index = &analysis.syntax.line_index;
            let pos = line_index.position(markers[&marker]);
            let Some(CompletionResponse::Array(items)) =
                completion(&analysis, pos, &t.root, &docs, line_index, None)
            else {
                return None;
            };
            items.into_iter().find(|i| i.label == label)?.detail
        };

        assert_eq!(detail(1, "id").as_deref(), Some("a -> a"));
        let all = "(a -> bool) -> [...] -> bool";
        assert_eq!(detail(2, "all").as_deref(), Some(all));
    }

    // ------------------------------------------------------------------
    // Inherit completion
    // ------------------------------------------------------------------

    #[test]
    fn inherit_plain() {
        let src = indoc! {r#"
            let x = 1; y = 2;
            in { inherit x ; }
            #            ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // `x` is already inherited — filtered out; `y` is still available.
        assert!(
            !names.contains(&"x"),
            "should NOT suggest x (already inherited), got: {names:?}"
        );
        assert!(names.contains(&"y"), "should suggest y, got: {names:?}");
    }

    #[test]
    fn inherit_from_expr() {
        let src = indoc! {r#"
            let lib = { id = 1; map = 2; };
            in { inherit (lib) id ; }
            #                  ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // `id` is already inherited from lib — filtered out.
        assert!(
            !names.contains(&"id"),
            "should NOT suggest id (already inherited), got: {names:?}"
        );
        assert!(names.contains(&"map"), "should suggest map, got: {names:?}");
    }

    #[test]
    fn inherit_from_filters_existing() {
        let src = indoc! {r#"
            let lib = { id = 1; map = 2; filter = 3; };
            in { inherit (lib) id filter ; }
            #                      ^1
        "#};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // `id` and `filter` are already inherited — should be filtered out.
        assert!(
            !names.contains(&"id"),
            "should NOT suggest id (already inherited), got: {names:?}"
        );
        assert!(
            !names.contains(&"filter"),
            "should NOT suggest filter (already inherited), got: {names:?}"
        );
        assert!(names.contains(&"map"), "should suggest map, got: {names:?}");
    }

    // ------------------------------------------------------------------
    // Attrpath key completion (NixOS module option paths)
    // ------------------------------------------------------------------

    /// Small context stubs for testing attrpath key completion.
    /// Defines a TestConfig type with nested programs/services structure,
    /// and declares `config :: TestConfig` as a context arg.
    const TEST_CONTEXT_STUBS: &str = indoc! {"
        type TestConfig = {
            programs: {
                steam: { enable: bool, ... },
                firefox: { enable: bool, ... },
                ...
            },
            services: {
                openssh: { enable: bool, port: int, ... },
                ...
            },
            ...
        };
        val config :: TestConfig;
    "};

    /// A context `lib` with polymorphic functions.
    const LIB_CONTEXT_STUBS: &str = indoc! {"
        module lib {
            val id :: a -> a;
            val optional :: bool -> a -> [a];
        }
        val lib :: Lib;
    "};

    /// Completion on a context `lib` lists its functions, including where a
    /// select copies only one field of `lib`'s scheme.
    #[test]
    fn dot_completion_on_context_lib() {
        let src = indoc! {"
            { lib, ... }:
            let
              a = lib.id 1;
            #         ^1
              b = with lib; optional true 2;
            #               ^2
            in lib.
            #      ^3
        "};
        let results = complete_at_markers_with_context(src, LIB_CONTEXT_STUBS);
        for marker in [1, 2, 3] {
            let names = labels(&results[&marker]);
            assert!(
                names.contains(&"id") && names.contains(&"optional"),
                "marker {marker}: should complete lib's functions, got: {names:?}"
            );
        }
    }

    /// Run completions at marker positions with context stubs injected.
    ///
    /// Writes the context stubs to a temp directory, configures a
    /// ProjectConfig that matches all .nix files with those stubs, and
    /// runs analysis with context args applied to the root lambda.
    fn complete_at_markers_with_context(
        src: &str,
        context_stubs: &str,
    ) -> BTreeMap<u32, Vec<CompletionItem>> {
        use crate::test_util::ContextTestSetup;

        let markers = parse_markers(src);
        assert!(!markers.is_empty(), "no markers found in source");

        let ctx = ContextTestSetup::new(src, context_stubs);
        let analysis = ctx.snapshot();
        let root = ctx.root();
        let docs = ctx.docs();

        markers
            .into_iter()
            .map(|(num, offset)| {
                let pos = analysis.syntax.line_index.position(offset);
                let items = match completion(
                    &analysis,
                    pos,
                    &root,
                    docs,
                    &analysis.syntax.line_index,
                    None,
                ) {
                    Some(CompletionResponse::Array(items)) => items,
                    _ => Vec::new(),
                };
                (num, items)
            })
            .collect()
    }

    #[test]
    fn attrpath_key_top_level() {
        // `{ config, ... }: { programs. }` — should suggest fields of
        // TestConfig.programs (steam, firefox).
        let src = indoc! {"
            { config, ... }: { programs. }
            #                           ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam, got: {names:?}"
        );
        assert!(
            names.contains(&"firefox"),
            "should complete firefox, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_nested_path() {
        // `{ config, ... }: { programs.steam. }` — should suggest fields of
        // TestConfig.programs.steam (enable).
        let src = indoc! {"
            { config, ... }: { programs.steam. }
            #                                 ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"enable"),
            "should complete enable, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_services() {
        // Verify that services paths also work.
        let src = indoc! {"
            { config, ... }: { services. }
            #                           ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"openssh"),
            "should complete openssh, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_no_false_positive_without_context() {
        // Without context stubs, attrpath key completion should not fire.
        let src = indoc! {"
            { config, ... }: { programs. }
            #                           ^1
        "};
        let results = complete_at_markers(src);
        let names = labels(&results[&1]);
        // Without context stubs, `config` has no rich type, so `programs`
        // won't resolve to anything and no field completions should appear.
        assert!(
            !names.contains(&"steam"),
            "should NOT suggest steam without context stubs, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_inside_function_call() {
        // NixOS modules commonly wrap the return attrset in `lib.mkIf`:
        //   { config, lib, ... }: { config = lib.mkIf cond { programs. }; }
        // The attrset is an argument to mkIf, not the direct return value.
        // Completion should still find the config type from the root lambda.
        let stubs = indoc! {"
            type TestConfig = {
                programs: {
                    steam: { enable: bool, ... },
                    firefox: { enable: bool, ... },
                    ...
                },
                services: {
                    openssh: { enable: bool, port: int, ... },
                    ...
                },
                ...
            };
            type Lib = { mkIf: bool -> a -> a, ... };
            val config :: TestConfig;
            val lib :: Lib;
        "};
        let src = indoc! {"
            { config, lib, ... }:
            {
              config = lib.mkIf true {
                programs.
            #            ^1
              };
            }
        "};
        let results = complete_at_markers_with_context(src, stubs);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam inside mkIf, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_not_plain_lambda() {
        // A plain lambda (not a pattern) should not trigger attrpath key completion.
        let src = indoc! {"
            config: { programs. }
            #                   ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"steam"),
            "should NOT suggest steam for plain lambda param, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_without_destructured_config() {
        // Regression: modules that don't destructure `config` (e.g.
        // `{ pkgs, ... }:`) should still get attrpath key completion via
        // the context_arg_types fallback from tix.toml.
        let src = indoc! {"
            { pkgs, ... }: { programs. }
            #                         ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam via context_arg_types fallback, got: {names:?}"
        );
        assert!(
            names.contains(&"firefox"),
            "should complete firefox via context_arg_types fallback, got: {names:?}"
        );
    }

    #[test]
    fn attrpath_key_plain_attrset_module() {
        // Plain attrset modules (no lambda wrapper) should get attrpath key
        // completion from context_arg_types.
        let src = indoc! {"
            { programs. }
            #          ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam in plain attrset module, got: {names:?}"
        );
        assert!(
            names.contains(&"firefox"),
            "should complete firefox in plain attrset module, got: {names:?}"
        );
    }

    #[test]
    fn no_module_directive_disables_attrpath_key_completion() {
        // A `/** no-module */` comment at the top of the file opts out of
        // module-aware completion, even when context stubs are loaded.
        let src = indoc! {"
            /** no-module */
            { pkgs, ... }: { programs. }
            #                         ^1
        "};
        let results = complete_at_markers_with_context(src, TEST_CONTEXT_STUBS);
        let names = labels(&results[&1]);
        assert!(
            !names.contains(&"steam"),
            "no-module directive should suppress attrpath key completion, got: {names:?}"
        );
    }

    // ------------------------------------------------------------------
    // Completion items include doc comments from stubs
    // ------------------------------------------------------------------

    #[test]
    fn dot_completion_includes_docs() {
        // Dot completion on `config.` in a value position (Select expression).
        // Fields with `##` doc comments should have documentation set.
        let stubs = indoc! {"
            type TestConfig = {
                ## Enable the steam game launcher.
                steam: { enable: bool, ... },
                firefox: { enable: bool, ... },
                ...
            };
            val config :: TestConfig;
        "};
        let src = indoc! {"
            { config, ... }:
            let x = config.
            #              ^1
            in x
        "};
        let results = complete_at_markers_with_context(src, stubs);
        let items = &results[&1];
        let steam = items.iter().find(|i| i.label == "steam");
        assert!(
            steam.is_some(),
            "should complete steam, got: {:?}",
            labels(items)
        );
        assert_eq!(
            steam.unwrap().documentation,
            Some(Documentation::MarkupContent(MarkupContent {
                kind: MarkupKind::Markdown,
                value: "Enable the steam game launcher.".to_string()
            })),
            "steam should have doc comment from stubs"
        );
        // firefox has no doc comment — documentation should be None.
        let firefox = items.iter().find(|i| i.label == "firefox");
        assert!(firefox.is_some(), "should complete firefox");
        assert_eq!(
            firefox.unwrap().documentation,
            None,
            "firefox should have no documentation"
        );
    }

    #[test]
    fn attrpath_key_completion_includes_docs() {
        // Attrpath key completion on `programs.` — fields with `##` doc
        // comments should have documentation set on the CompletionItem.
        let stubs = indoc! {"
            type TestConfig = {
                programs: {
                    ## Enable the steam game launcher.
                    steam: { enable: bool, ... },
                    firefox: { enable: bool, ... },
                    ...
                },
                ...
            };
            val config :: TestConfig;
        "};
        let src = indoc! {"
            { config, ... }: { programs.
            #                           ^1
            }
        "};
        let results = complete_at_markers_with_context(src, stubs);
        let items = &results[&1];
        let steam = items.iter().find(|i| i.label == "steam");
        assert!(
            steam.is_some(),
            "should complete steam, got: {:?}",
            labels(items)
        );
        assert_eq!(
            steam.unwrap().documentation,
            Some(Documentation::MarkupContent(MarkupContent {
                kind: MarkupKind::Markdown,
                value: "Enable the steam game launcher.".to_string()
            })),
        );
        // firefox has no doc comment.
        let firefox = items.iter().find(|i| i.label == "firefox");
        assert!(firefox.is_some(), "should complete firefox");
        assert_eq!(firefox.unwrap().documentation, None);
    }

    // ==================================================================
    // NixOS config fixture integration tests
    // ==================================================================
    //
    // These tests exercise the full attrpath key completion pipeline with
    // realistic NixOS/Home Manager module structures: tix.toml context
    // config, .tix stubs with named types, glob-matched file paths, and
    // various Nix module patterns (plain return attrset, lib.mkIf wrapping,
    // nested attrsets, etc.).

    /// Minimal but realistic NixOS context stubs. Declares a `NixosConfig`
    /// type with nested `programs`, `services`, and `networking` sections,
    /// plus `Lib` with `mkIf`/`mkMerge` and `Pkgs`.
    const NIXOS_FIXTURE_STUBS: &str = indoc! {"
        type NixosConfig = {
            programs: {
                steam: {
                    enable: bool,
                    remotePlay: { enable: bool, ... },
                    ...
                },
                firefox: { enable: bool, ... },
                dconf: { enable: bool, ... },
                ...
            },
            services: {
                openssh: {
                    enable: bool,
                    settings: { PasswordAuthentication: bool, ... },
                    ...
                },
                pipewire: { enable: bool, ... },
                ...
            },
            networking: {
                firewall: { enable: bool, allowedTCPPorts: [int], ... },
                hostName: string,
                ...
            },
            ...
        };

        type Lib = { mkIf: bool -> a -> a, mkMerge: [a] -> a, ... };
        type Pkgs = { hello: string, firefox: string, ... };

        val config :: NixosConfig;
        val lib :: Lib;
        val pkgs :: Pkgs;
        val options :: { ... };
        val modulesPath :: path;
    "};

    /// Minimal Home Manager context stubs. Declares a `HomeManagerConfig`
    /// type with `programs` and `services` sections distinct from NixOS.
    const HM_FIXTURE_STUBS: &str = indoc! {"
        type HomeManagerConfig = {
            programs: {
                bash: { enable: bool, ... },
                git: { enable: bool, userName: string, ... },
                ...
            },
            services: {
                syncthing: { enable: bool, ... },
                ...
            },
            ...
        };

        type Lib = { mkIf: bool -> a -> a, ... };
        type Pkgs = { ... };

        val config :: HomeManagerConfig;
        val lib :: Lib;
        val pkgs :: Pkgs;
        val osConfig :: { ... };
    "};

    // ------------------------------------------------------------------
    // NixosFixtureProject: multi-file project with context stubs
    // ------------------------------------------------------------------

    /// A temporary project directory with tix.toml, .tix stubs, and .nix
    /// module files. Configures a `TestDb` with project-level context
    /// so that attrpath key completion resolves through the stub types.
    struct NixosFixtureProject {
        temp_dir: std::path::PathBuf,
        state: TestDb,
    }

    fn next_fixture_id() -> u32 {
        use std::sync::atomic::{AtomicU32, Ordering};
        static FIXTURE_COUNTER: AtomicU32 = AtomicU32::new(0);
        FIXTURE_COUNTER.fetch_add(1, Ordering::Relaxed)
    }

    /// Create a fixture project with inline context stubs.
    ///
    /// Each context is a `(name, glob_patterns, stubs_content)` tuple.
    /// Stubs are written to `stubs/{name}.tix` and referenced from the
    /// project config.
    fn make_fixture(contexts: &[(&str, &[&str], &str)]) -> NixosFixtureProject {
        let id = next_fixture_id();
        let temp_dir =
            std::env::temp_dir().join(format!("tix_nixos_fixture_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        let stubs_dir = temp_dir.join("stubs");
        std::fs::create_dir_all(&stubs_dir).unwrap();

        let mut context_map = std::collections::HashMap::default();
        for (name, globs, stubs_content) in contexts {
            let stub_filename = format!("{name}.tix");
            std::fs::write(stubs_dir.join(&stub_filename), stubs_content).unwrap();
            context_map.insert(
                name.to_string(),
                ContextConfig {
                    includes: globs.iter().map(|s| s.to_string()).collect(),
                    excludes: vec![],
                    stubs: vec![format!("stubs/{stub_filename}")],
                },
            );
        }

        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let state = TestDb::with_project(TypeAliasRegistry::default(), &config, &temp_dir);

        NixosFixtureProject { temp_dir, state }
    }

    /// Create a fixture project using `@builtin` context references.
    ///
    /// If `override_stubs` is provided, the registry's builtin stubs dir
    /// is set to a temp directory containing those files, so `@nixos` etc.
    /// resolve to the rich stubs instead of the compiled-in minimal ones.
    fn make_builtin_fixture(
        contexts: &[(&str, &[&str])],
        override_stubs: Option<&[(&str, &str)]>,
    ) -> NixosFixtureProject {
        let id = next_fixture_id();
        let temp_dir =
            std::env::temp_dir().join(format!("tix_builtin_fixture_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        let mut registry = TypeAliasRegistry::default();
        if let Some(overrides) = override_stubs {
            let dir = temp_dir.join("builtin_override");
            std::fs::create_dir_all(&dir).unwrap();
            for (name, content) in overrides {
                std::fs::write(dir.join(format!("{name}.tix")), content).unwrap();
            }
            registry.set_builtin_stubs_dir(dir);
        }

        let mut context_map = std::collections::HashMap::default();
        for (name, globs) in contexts {
            context_map.insert(
                name.to_string(),
                ContextConfig {
                    includes: globs.iter().map(|s| s.to_string()).collect(),
                    excludes: vec![],
                    stubs: vec![format!("@{name}")],
                },
            );
        }

        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let state = TestDb::with_project(registry, &config, &temp_dir);

        NixosFixtureProject { temp_dir, state }
    }

    impl NixosFixtureProject {
        /// Add (or update) a .nix module file at the given path relative to
        /// the project root. Parent directories are created automatically.
        fn add_file(&mut self, relative_path: &str, content: &str) {
            let path = self.temp_dir.join(relative_path);
            if let Some(parent) = path.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            std::fs::write(&path, content).unwrap();
            self.state.update_file(path, content.to_string());
        }

        /// Run completions at all `# ^N` marker positions in the file.
        fn complete_at_markers(&self, relative_path: &str) -> BTreeMap<u32, Vec<CompletionItem>> {
            let path = self.temp_dir.join(relative_path);
            let src = std::fs::read_to_string(&path).unwrap();
            let analysis = self.state.snapshot(&path);
            let root = rnix::Root::parse(&src).tree();
            let markers = parse_markers(&src);
            let docs = &self.state.registry.docs;
            assert!(!markers.is_empty(), "no markers found in {relative_path}");

            markers
                .into_iter()
                .map(|(num, offset)| {
                    let pos = analysis.syntax.line_index.position(offset);
                    let items = match completion(
                        &analysis,
                        pos,
                        &root,
                        docs,
                        &analysis.syntax.line_index,
                        Some(&path),
                    ) {
                        Some(CompletionResponse::Array(items)) => items,
                        _ => Vec::new(),
                    };
                    (num, items)
                })
                .collect()
        }
    }

    impl Drop for NixosFixtureProject {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.temp_dir);
        }
    }

    // ------------------------------------------------------------------
    // Integration tests: NixOS config completion with fixture stubs
    // ------------------------------------------------------------------

    #[test]
    fn nixos_fixture_programs_dot() {
        // The user's exact bug: `programs.` in a NixOS module should suggest
        // the program names from the config type.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam, got: {names:?}"
        );
        assert!(
            names.contains(&"firefox"),
            "should complete firefox, got: {names:?}"
        );
        assert!(
            names.contains(&"dconf"),
            "should complete dconf, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_nested_path() {
        // `programs.steam.` should suggest fields of the steam submodule.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, ... }: { programs.steam. }
                #                                 ^1
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"enable"),
            "should complete enable, got: {names:?}"
        );
        assert!(
            names.contains(&"remotePlay"),
            "should complete remotePlay, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_services_dot() {
        // `services.` should suggest service names.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, ... }: { services. }
                #                           ^1
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"openssh"),
            "should complete openssh, got: {names:?}"
        );
        assert!(
            names.contains(&"pipewire"),
            "should complete pipewire, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_deep_nesting() {
        // `services.openssh.settings.` should reach deeply nested fields.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, ... }: { services.openssh.settings. }
                #                                            ^1
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"PasswordAuthentication"),
            "should complete PasswordAuthentication, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_mkif_wrapping() {
        // NixOS modules commonly wrap the return attrset in `lib.mkIf`:
        //   { config, lib, ... }: { config = lib.mkIf cond { programs. }; }
        // Completion should still find the config type from the root lambda.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, lib, ... }:
                {
                  config = lib.mkIf true {
                    programs.
                #            ^1
                  };
                }
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam inside mkIf, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_mkif_config_guard() {
        // A common NixOS pattern: guard a config block with a config option
        // reference, e.g. `lib.mkIf config.programs.steam.enable { ... }`.
        // The `config.programs.steam.enable` is a Select on the config param,
        // and the attrset argument should still get attrpath key completion.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/gaming.nix",
            indoc! {"
                { config, lib, ... }:
                {
                  config = lib.mkIf config.programs.steam.enable {
                    networking.firewall.
                #                       ^1
                  };
                }
            "},
        );
        let results = project.complete_at_markers("modules/gaming.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"enable"),
            "should complete firewall.enable inside mkIf with config guard, got: {names:?}"
        );
        assert!(
            names.contains(&"allowedTCPPorts"),
            "should complete allowedTCPPorts inside mkIf with config guard, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_mkif_nested_config_guard() {
        // lib.mkIf guarded by a deeply nested config option reference.
        // The guard reads `config.services.pipewire.enable` and the body
        // configures a different section — a realistic cross-section pattern.
        let mut project = make_fixture(&[("nixos", &["**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "modules/audio.nix",
            indoc! {"
                { config, lib, ... }:
                lib.mkIf config.services.pipewire.enable {
                  services.openssh.
                #                  ^1
                }
            "},
        );
        let results = project.complete_at_markers("modules/audio.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"enable"),
            "should complete openssh.enable in mkIf with config guard, got: {names:?}"
        );
        assert!(
            names.contains(&"settings"),
            "should complete openssh.settings in mkIf with config guard, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_home_manager_context() {
        // Home Manager context should provide HM-specific completions,
        // not NixOS ones.
        let mut project = make_fixture(&[("home", &["**/*.nix"], HM_FIXTURE_STUBS)]);
        project.add_file(
            "modules/test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );
        let results = project.complete_at_markers("modules/test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"bash"),
            "should complete bash, got: {names:?}"
        );
        assert!(
            names.contains(&"git"),
            "should complete git, got: {names:?}"
        );
        assert!(
            !names.contains(&"steam"),
            "should NOT complete steam in HM context, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_context_isolation() {
        // NixOS and HM files in the same project should get different
        // completions based on their context glob match.
        let mut project = make_fixture(&[
            ("nixos", &["hosts/**/*.nix"], NIXOS_FIXTURE_STUBS),
            ("home", &["home/**/*.nix"], HM_FIXTURE_STUBS),
        ]);
        project.add_file(
            "hosts/test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );
        project.add_file(
            "home/test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );

        // NixOS file should get NixOS completions.
        let nixos_results = project.complete_at_markers("hosts/test.nix");
        let nixos_names = labels(&nixos_results[&1]);
        assert!(
            nixos_names.contains(&"steam"),
            "NixOS file should complete steam, got: {nixos_names:?}"
        );

        // HM file should get HM completions.
        let hm_results = project.complete_at_markers("home/test.nix");
        let hm_names = labels(&hm_results[&1]);
        assert!(
            hm_names.contains(&"bash"),
            "HM file should complete bash, got: {hm_names:?}"
        );
        assert!(
            !hm_names.contains(&"steam"),
            "HM file should NOT complete steam, got: {hm_names:?}"
        );
    }

    #[test]
    fn nixos_fixture_hosts_glob() {
        // Deeply nested file paths should match `hosts/**/*.nix` glob.
        let mut project = make_fixture(&[("nixos", &["hosts/**/*.nix"], NIXOS_FIXTURE_STUBS)]);
        project.add_file(
            "hosts/desktop/gaming.nix",
            indoc! {"
                { pkgs, config, ... }: { programs. }
                #                                 ^1
            "},
        );
        let results = project.complete_at_markers("hosts/desktop/gaming.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "should complete steam via hosts glob, got: {names:?}"
        );
    }

    #[test]
    fn nixos_fixture_builtin_stubs_have_completions() {
        // The compiled-in @nixos stubs (generated at depth 4) now include
        // full option trees. Using @nixos without any override dir should
        // produce completions for top-level option groups.
        let mut project = make_builtin_fixture(&[("nixos", &["**/*.nix"])], None);
        project.add_file(
            "test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );
        let results = project.complete_at_markers("test.nix");
        let names = labels(&results[&1]);
        assert!(
            !names.is_empty(),
            "builtin @nixos stubs should produce completions, got: {names:?}"
        );
    }

    #[test]
    fn builtin_override_stubs_surface_docs_in_completion() {
        // When TIX_BUILTIN_STUBS overrides the compiled-in stubs with richer
        // stubs that include `##` doc comments, the DocIndex gets populated
        // and completion items carry the documentation field.
        let rich_stubs = indoc! {"
            type NixosConfig = {
                programs: {
                    ## Whether to enable the steam game platform.
                    steam: { enable: bool, ... },
                    firefox: { enable: bool, ... },
                    ...
                },
                ...
            };
            val config :: NixosConfig;
            val lib :: { ... };
            val pkgs :: { ... };
        "};
        let mut project =
            make_builtin_fixture(&[("nixos", &["**/*.nix"])], Some(&[("nixos", rich_stubs)]));
        project.add_file(
            "test.nix",
            indoc! {"
                { config, ... }: { programs. }
                #                           ^1
            "},
        );
        let results = project.complete_at_markers("test.nix");
        let items = &results[&1];
        let steam = items.iter().find(|i| i.label == "steam");
        assert!(
            steam.is_some(),
            "should complete steam, got: {:?}",
            labels(items)
        );
        assert_eq!(
            steam.unwrap().documentation,
            Some(Documentation::MarkupContent(MarkupContent {
                kind: MarkupKind::Markdown,
                value: "Whether to enable the steam game platform.".to_string()
            })),
            "steam completion item should carry doc from override stubs"
        );
        // firefox has no doc comment — should be None.
        let firefox = items.iter().find(|i| i.label == "firefox");
        assert!(firefox.is_some(), "should complete firefox");
        assert_eq!(firefox.unwrap().documentation, None);
    }

    #[test]
    fn generated_stubs_surface_docs_in_completion() {
        // End-to-end: load the real generated stubs from stubs/generated/
        // (produced by `just gen-stubs`) as an override, and verify that
        // doc comments appear on completion items.
        let generated_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../stubs/generated")
            .canonicalize();
        let generated_dir = match generated_dir {
            Ok(dir) if dir.join("nixos.tix").is_file() => dir,
            _ => {
                // Generated stubs don't exist (CI or fresh clone without
                // `just gen-stubs`). Skip rather than fail.
                println!("skipping: stubs/generated/nixos.tix not found (run `just gen-stubs`)");
                return;
            }
        };
        let mut registry = TypeAliasRegistry::default();
        registry.set_builtin_stubs_dir(generated_dir);

        let mut context_map = std::collections::HashMap::default();
        context_map.insert(
            "nixos".to_string(),
            ContextConfig {
                includes: vec!["**/*.nix".to_string()],
                excludes: vec![],
                stubs: vec!["@nixos".to_string()],
            },
        );
        let temp_dir = std::env::temp_dir().join(format!(
            "tix_gen_stubs_doc_test_{}_{}",
            std::process::id(),
            next_fixture_id(),
        ));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let mut state = TestDb::with_project(registry, &config, &temp_dir);

        let src = indoc! {"
            { config, ... }: { programs. }
            #                           ^1
        "};
        let nix_path = temp_dir.join("test.nix");
        std::fs::write(&nix_path, src).unwrap();
        state.update_file(nix_path.clone(), src.to_string());

        let analysis = state.snapshot(&nix_path);
        let root = rnix::Root::parse(src).tree();
        let docs = &state.registry.docs;
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let items = match completion(
            &analysis,
            pos,
            &root,
            docs,
            &analysis.syntax.line_index,
            None,
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };

        // The generated stubs should produce completions.
        assert!(
            !items.is_empty(),
            "generated stubs should produce completions"
        );

        // At least some fields under `programs` should have doc comments.
        let with_docs: Vec<_> = items
            .iter()
            .filter(|i| i.documentation.is_some())
            .map(|i| i.label.as_str())
            .collect();
        assert!(
            !with_docs.is_empty(),
            "expected some completion items with docs from generated stubs, but none had documentation. \
             First 5 items: {:?}",
            items.iter().take(5).map(|i| (&i.label, &i.documentation)).collect::<Vec<_>>()
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    // ======================================================================
    // Module stub merging: pkgs.tix extends Pkgs for dot-completion
    // ======================================================================

    #[test]
    fn pkgs_dot_completion_with_module_stub_merging() {
        // When builtin_stubs_dir contains pkgs.tix alongside nixos.tix,
        // `pkgs.` completions should include entries from pkgs.tix — not
        // just the hand-curated subset from lib.tix.
        //
        // This is the core scenario: @nixos declares `val pkgs :: Pkgs;`,
        // lib.tix defines `module pkgs { ... }` with ~28 entries, and
        // pkgs.tix in the generated stubs dir adds thousands more. The
        // `try_load_module_stub` mechanism should merge pkgs.tix into the
        // Pkgs alias so that dot-completion sees the full set.
        let nixos_stubs = indoc! {"
            val config :: { ... };
            val lib :: Lib;
            val pkgs :: Pkgs;
        "};
        let pkgs_stubs = indoc! {"
            module pkgs {
                val hello :: Derivation;
                val curl :: Derivation;
                val jq :: Derivation;
                val ripgrep :: Derivation;
            }
        "};
        let mut project = make_builtin_fixture(
            &[("nixos", &["**/*.nix"])],
            Some(&[("nixos", nixos_stubs), ("pkgs", pkgs_stubs)]),
        );
        project.add_file(
            "test.nix",
            indoc! {"
                { pkgs, ... }: let foo = pkgs. ; in foo
                #                             ^1
            "},
        );
        let results = project.complete_at_markers("test.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"hello"),
            "pkgs. should include 'hello' from pkgs.tix module stub, got: {names:?}"
        );
        assert!(
            names.contains(&"ripgrep"),
            "pkgs. should include 'ripgrep' from pkgs.tix module stub, got: {names:?}"
        );
    }

    #[test]
    fn pkgs_dot_completion_without_module_stub_only_has_lib_tix_entries() {
        // Without a pkgs.tix in builtin_stubs_dir, `pkgs.` should only
        // show the entries from the hand-curated lib.tix module pkgs block.
        // This documents the current (limited) behavior as a baseline.
        //
        // Uses with_builtins() so lib.tix's `module pkgs { ... }` is loaded,
        // giving us the Pkgs alias with its ~28 hand-curated entries.
        let nixos_stubs = indoc! {"
            val config :: { ... };
            val lib :: Lib;
            val pkgs :: Pkgs;
        "};
        // Only nixos.tix — no pkgs.tix in the override dir.
        // Set up manually with with_builtins() to have lib.tix loaded.
        let id = next_fixture_id();
        let temp_dir =
            std::env::temp_dir().join(format!("tix_pkgs_no_stub_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        let mut registry = TypeAliasRegistry::with_builtins();
        let override_dir = temp_dir.join("builtin_override");
        std::fs::create_dir_all(&override_dir).unwrap();
        std::fs::write(override_dir.join("nixos.tix"), nixos_stubs).unwrap();
        registry.set_builtin_stubs_dir(override_dir);

        let mut context_map = std::collections::HashMap::default();
        context_map.insert(
            "nixos".to_string(),
            ContextConfig {
                includes: vec!["**/*.nix".to_string()],
                excludes: vec![],
                stubs: vec!["@nixos".to_string()],
            },
        );
        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let mut state = TestDb::with_project(registry, &config, &temp_dir);

        let src = indoc! {"
            { pkgs, ... }: let foo = pkgs. ; in foo
            #                             ^1
        "};
        let nix_path = temp_dir.join("test.nix");
        std::fs::write(&nix_path, src).unwrap();
        state.update_file(nix_path.clone(), src.to_string());

        let analysis = state.snapshot(&nix_path);
        let root = rnix::Root::parse(src).tree();
        let docs = &state.registry.docs;
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let items = match completion(
            &analysis,
            pos,
            &root,
            docs,
            &analysis.syntax.line_index,
            Some(&nix_path),
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };

        let names: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
        // Should still have the lib.tix hand-curated entries
        assert!(
            names.contains(&"mkShell"),
            "pkgs. should include 'mkShell' from lib.tix, got: {names:?}"
        );
        // Should NOT have entries that only exist in a generated pkgs.tix
        assert!(
            !names.contains(&"hello"),
            "pkgs. should NOT include 'hello' without pkgs.tix module stub, got: {names:?}"
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn pkgs_dot_completion_merges_lib_tix_and_module_stub() {
        // The generated pkgs.tix should merge WITH lib.tix's module pkgs
        // entries, not replace them. Both hand-curated entries (mkShell)
        // and generated entries (hello) should appear.
        //
        // Uses with_builtins() so lib.tix is loaded (giving mkShell etc.),
        // then sets builtin_stubs_dir with a pkgs.tix that adds more entries.
        let nixos_stubs = indoc! {"
            val config :: { ... };
            val lib :: Lib;
            val pkgs :: Pkgs;
        "};
        let pkgs_stubs = indoc! {"
            module pkgs {
                val hello :: Derivation;
                val someObscurePackage :: Derivation;
            }
        "};

        let id = next_fixture_id();
        let temp_dir =
            std::env::temp_dir().join(format!("tix_pkgs_merge_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        let mut registry = TypeAliasRegistry::with_builtins();
        let override_dir = temp_dir.join("builtin_override");
        std::fs::create_dir_all(&override_dir).unwrap();
        std::fs::write(override_dir.join("nixos.tix"), nixos_stubs).unwrap();
        std::fs::write(override_dir.join("pkgs.tix"), pkgs_stubs).unwrap();
        registry.set_builtin_stubs_dir(override_dir);

        let mut context_map = std::collections::HashMap::default();
        context_map.insert(
            "nixos".to_string(),
            ContextConfig {
                includes: vec!["**/*.nix".to_string()],
                excludes: vec![],
                stubs: vec!["@nixos".to_string()],
            },
        );
        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let mut state = TestDb::with_project(registry, &config, &temp_dir);

        let src = indoc! {"
            { pkgs, ... }: let foo = pkgs. ; in foo
            #                             ^1
        "};
        let nix_path = temp_dir.join("test.nix");
        std::fs::write(&nix_path, src).unwrap();
        state.update_file(nix_path.clone(), src.to_string());

        let analysis = state.snapshot(&nix_path);
        let root = rnix::Root::parse(src).tree();
        let docs = &state.registry.docs;
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let items = match completion(
            &analysis,
            pos,
            &root,
            docs,
            &analysis.syntax.line_index,
            Some(&nix_path),
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };

        let names: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
        // From lib.tix hand-curated entries
        assert!(
            names.contains(&"mkShell"),
            "should include 'mkShell' from lib.tix, got: {names:?}"
        );
        // From generated pkgs.tix module stub
        assert!(
            names.contains(&"hello"),
            "should include 'hello' from pkgs.tix, got: {names:?}"
        );
        assert!(
            names.contains(&"someObscurePackage"),
            "should include 'someObscurePackage' from pkgs.tix, got: {names:?}"
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    #[test]
    fn pkgs_dot_completion_stubs_dir_without_pkgs_tix_still_shows_lib_tix_entries() {
        // Regression test for the real-world scenario: TIX_BUILTIN_STUBS
        // points to a directory with lib.tix (which defines `module pkgs`)
        // but NO pkgs.tix. The @nixos context declares `val pkgs :: Pkgs`.
        //
        // Even without a generated pkgs.tix, the hand-curated entries from
        // lib.tix's `module pkgs { ... }` should still appear in pkgs.
        // completions (mkShell, fetchurl, stdenv, etc.).
        let nixos_stubs = indoc! {"
            val config :: { ... };
            val lib :: Lib;
            val pkgs :: Pkgs;
        "};

        let id = next_fixture_id();
        let temp_dir =
            std::env::temp_dir().join(format!("tix_pkgs_no_generated_{}_{id}", std::process::id()));
        std::fs::create_dir_all(&temp_dir).unwrap();
        let temp_dir = temp_dir.canonicalize().unwrap();

        // with_builtins() loads lib.tix which defines `module pkgs { ... }`
        let mut registry = TypeAliasRegistry::with_builtins();
        // Override dir has nixos.tix but NOT pkgs.tix — simulates
        // TIX_BUILTIN_STUBS pointing to stubs/ without generated/
        let override_dir = temp_dir.join("builtin_override");
        std::fs::create_dir_all(&override_dir).unwrap();
        std::fs::write(override_dir.join("nixos.tix"), nixos_stubs).unwrap();
        registry.set_builtin_stubs_dir(override_dir);

        let mut context_map = std::collections::HashMap::default();
        context_map.insert(
            "nixos".to_string(),
            ContextConfig {
                includes: vec!["**/*.nix".to_string()],
                excludes: vec![],
                stubs: vec!["@nixos".to_string()],
            },
        );
        let config = ProjectConfig {
            stubs: Default::default(),
            context: context_map,
            project: None,
            diagnostics: None,
        };
        let mut state = TestDb::with_project(registry, &config, &temp_dir);

        let src = indoc! {"
            { pkgs, ... }: let foo = pkgs. ; in foo
            #                             ^1
        "};
        let nix_path = temp_dir.join("test.nix");
        std::fs::write(&nix_path, src).unwrap();
        state.update_file(nix_path.clone(), src.to_string());

        let analysis = state.snapshot(&nix_path);
        let root = rnix::Root::parse(src).tree();
        let docs = &state.registry.docs;
        let markers = parse_markers(src);
        let pos = analysis.syntax.line_index.position(markers[&1]);
        let items = match completion(
            &analysis,
            pos,
            &root,
            docs,
            &analysis.syntax.line_index,
            Some(&nix_path),
        ) {
            Some(CompletionResponse::Array(items)) => items,
            _ => Vec::new(),
        };

        let names: Vec<&str> = items.iter().map(|i| i.label.as_str()).collect();
        // Hand-curated entries from lib.tix should be present
        assert!(
            names.contains(&"mkShell"),
            "pkgs. should include 'mkShell' from lib.tix even without pkgs.tix, got: {names:?}"
        );
        assert!(
            names.contains(&"fetchurl"),
            "pkgs. should include 'fetchurl' from lib.tix, got: {names:?}"
        );

        let _ = std::fs::remove_dir_all(&temp_dir);
    }

    // ======================================================================
    // On-disk fixture tests (test/nixos_fixture/)
    // ======================================================================
    //
    // These load real Nix files from test/nixos_fixture/ and verify
    // completion through the full pipeline: tix.toml discovery -> stub
    // loading -> context injection -> completion.

    /// Set up a TestDb pointing at the test/nixos_fixture/ directory.
    ///
    /// Loads the fixture's tix.toml and configures the state so that
    /// context resolution works for files under the fixture directory.
    /// Uses `with_builtins()` so that Lib/Pkgs from `stubs/lib.tix` resolve
    /// when context stubs reference them.
    fn fixture_state() -> (TestDb, PathBuf) {
        let fixture_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../test/nixos_fixture")
            .canonicalize()
            .expect("test/nixos_fixture fixture directory must exist");

        let config_path = fixture_dir.join("tix.toml");
        let config = crate::project_config::load_config(&config_path)
            .expect("fixture tix.toml should parse");

        let state = TestDb::with_project(TypeAliasRegistry::with_builtins(), &config, &fixture_dir);

        (state, fixture_dir)
    }

    /// Run completions at marker positions in a fixture file.
    fn complete_fixture_markers(rel_path: &str) -> BTreeMap<u32, Vec<CompletionItem>> {
        let (mut state, fixture_dir) = fixture_state();
        let file_path = fixture_dir.join(rel_path);
        let src = std::fs::read_to_string(&file_path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", file_path.display()));

        let markers = parse_markers(&src);
        assert!(!markers.is_empty(), "no markers in {rel_path}");

        state.update_file(file_path.clone(), src.clone());
        let analysis = state.snapshot(&file_path);
        let root = rnix::Root::parse(&src).tree();
        let docs = &state.registry.docs;

        markers
            .into_iter()
            .map(|(num, offset)| {
                let pos = analysis.syntax.line_index.position(offset);
                let items = match completion(
                    &analysis,
                    pos,
                    &root,
                    docs,
                    &analysis.syntax.line_index,
                    None,
                ) {
                    Some(CompletionResponse::Array(items)) => items,
                    _ => Vec::new(),
                };
                (num, items)
            })
            .collect()
    }

    #[test]
    fn fixture_gaming_nix_programs() {
        // gaming.nix has `programs.` with a marker — should complete with
        // steam, firefox, etc. from the fixture's nixos.tix stubs.
        let results = complete_fixture_markers("hosts/desktop/gaming.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"steam"),
            "expected steam in gaming.nix, got: {names:?}"
        );
        assert!(
            names.contains(&"firefox"),
            "expected firefox in gaming.nix, got: {names:?}"
        );
    }

    #[test]
    fn fixture_home_shell_nix_programs() {
        // home/shell.nix uses the @home-manager context (via tix.toml
        // `[context.home]`). The compiled-in HM stubs define
        // HomeManagerConfig with programs, services, etc. Verify that
        // `programs.` completion includes common HM program modules.
        let results = complete_fixture_markers("home/shell.nix");
        let names = labels(&results[&1]);
        assert!(
            names.contains(&"fish"),
            "expected fish in home/shell.nix programs completion, got: {names:?}"
        );
        assert!(
            names.contains(&"git"),
            "expected git in home/shell.nix programs completion, got: {names:?}"
        );
        assert!(
            names.contains(&"bash"),
            "expected bash in home/shell.nix programs completion, got: {names:?}"
        );
    }
}
