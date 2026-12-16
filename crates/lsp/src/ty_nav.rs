// ==============================================================================
// Type navigation helpers
// ==============================================================================
//
// General-purpose utilities for traversing and querying OutputTy structures.
// Used by both completion and hover to resolve attrset fields, walk through
// type aliases, and extract lambda parameter types.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap as HashMap;
use std::sync::Arc;

use lang_ast::Expr;
use lang_ty::{OutputTy, OwnedTy, TyRef, TypeArena};
use rowan::ast::AstNode;
use smol_str::SmolStr;

use crate::state::FileSnapshot;

// Navigation hands types around as `OwnedTy` (arena + root), not bare
// `TyRef`s: an imported type is an `Extern` into the import's arena, so
// following a field can switch arenas.

/// `ty` in `arena`.
pub(crate) fn ty_at(arena: &Arc<TypeArena>, ty: TyRef) -> OwnedTy {
    OwnedTy::new(Arc::clone(arena), ty)
}

/// `child`, a node of `parent`'s arena.
fn child_of(parent: &OwnedTy, child: TyRef) -> OwnedTy {
    ty_at(&parent.arena, child)
}

/// The structural type under any `Named` and `Extern` wrappers. An
/// `Extern`'s args are dropped: its variables show unsubstituted.
pub(crate) fn structural(ty: &OwnedTy) -> OwnedTy {
    let mut ty = ty.through_all_externs();
    while let OutputTy::Named(_, inner) = ty.get() {
        ty = child_of(&ty, *inner).through_all_externs();
    }
    ty
}

/// How a binding's type variables display.
#[derive(Clone, Copy)]
pub(crate) enum VarNames {
    /// As inferred: parameters are genuinely polymorphic.
    Keep,
    /// Renumbered from `a`; a bare variable shows as `?` (unknown).
    Normalize,
}

impl VarNames {
    pub(crate) fn of(kind: lang_ast::NameKind) -> Self {
        match kind {
            lang_ast::NameKind::Param | lang_ast::NameKind::PatField => Self::Keep,
            _ => Self::Normalize,
        }
    }
}

/// Where `display_binding` normalizes. Reuse one across a request: subtrees
/// shared between bindings are imported once.
pub(crate) struct DisplayScratch {
    arena: TypeArena,
    /// Import cache per source arena: an `Extern` root switches arenas. Keyed
    /// by address; every source arena outlives the request.
    imports: HashMap<*const TypeArena, HashMap<TyRef, TyRef>>,
    /// Normalized displays by source root. Bindings from one frozen context
    /// type share a handful of roots.
    shown: HashMap<(*const TypeArena, TyRef), String>,
    #[cfg(test)]
    normalized: usize,
}

impl DisplayScratch {
    pub(crate) fn new() -> Self {
        Self {
            arena: TypeArena::new(),
            imports: HashMap::default(),
            shown: HashMap::default(),
            #[cfg(test)]
            normalized: 0,
        }
    }

    #[cfg(test)]
    pub(crate) fn normalized(&self) -> usize {
        self.normalized
    }
}

/// Display `ty` (in `arena`) as hover and inlay hints show bindings.
pub(crate) fn display_binding(
    arena: &Arc<TypeArena>,
    ty: TyRef,
    names: VarNames,
    dc: &lang_ty::DisplayConfig,
    scratch: &mut DisplayScratch,
) -> String {
    // An `Extern` root stands for a node of a frozen arena.
    let src = ty_at(arena, ty).through_externs().inline_scoped();
    if matches!(names, VarNames::Keep) || !src.arena.needs_var_normalization(src.root) {
        return src.arena.display_truncated(src.root, dc);
    }

    let key = (Arc::as_ptr(&src.arena), src.root);
    if let Some(shown) = scratch.shown.get(&key) {
        return shown.clone();
    }

    // Normalizing interns nodes: import only the displayed subtree into the
    // scratch arena, O(subtree) instead of cloning the whole arena.
    let cache = scratch.imports.entry(key.0).or_default();
    let local = lang_ty::import_from_arena(&mut scratch.arena, &src.arena, src.root, cache);
    let normalized = scratch.arena.normalize_replacing_unknown(local);
    #[cfg(test)]
    {
        scratch.normalized += 1;
    }
    let shown = scratch.arena.display_truncated(normalized, dc);
    scratch.shown.insert(key, shown.clone());
    shown
}

/// Extract a plain string literal from an rnix Str node (no interpolation).
pub(crate) fn get_str_literal(s: &rnix::ast::Str) -> Option<SmolStr> {
    // normalized_parts() returns InterpolPart<String> with escape sequences resolved.
    let parts = s.normalized_parts();
    if parts.len() != 1 {
        return None;
    }
    match &parts[0] {
        rnix::ast::InterpolPart::Literal(lit) => Some(SmolStr::from(lit.as_str())),
        rnix::ast::InterpolPart::Interpolation(_) => None,
    }
}

/// Walk a type through a series of field names, resolving each one.
pub(crate) fn resolve_through_segments(ty: &OwnedTy, segments: &[SmolStr]) -> Option<OwnedTy> {
    let mut current = ty.clone();
    for seg in segments {
        current = collect_attrset_fields(&current).remove(seg)?;
    }
    Some(current)
}

/// Find the module config type (e.g. NixosConfig) from the root lambda's
/// pattern fields, based on the first attrpath segment.
///
/// First checks explicitly destructured pattern fields (e.g. `config` in
/// `{ config, ... }:`). If no match is found and the pattern has `...`,
/// falls back to checking `context_arg_types` — these are the resolved types
/// from tix.toml context args that weren't explicitly named in the pattern
/// (e.g. `config :: NixosConfig` when the module only writes `{ pkgs, ... }:`).
///
/// Also handles plain attrset modules (no lambda wrapper at all) by checking
/// context_arg_types directly — NixOS modules can be `{ services.foo = ...; }`
/// without any function.
///
/// Returns `None` when no pattern field or context arg type contains the
/// given segment.
pub(crate) fn get_module_config_type(
    analysis: &FileSnapshot,
    inference: &lang_check::InferenceResult,
    first_segment: &SmolStr,
    context_arg_types: &HashMap<SmolStr, OwnedTy>,
) -> Option<OwnedTy> {
    // Escape hatch: a `/** no-module */` comment at the top of the file
    // opts out of all module-aware hover/completion. Useful for files that
    // match a tix.toml glob but aren't actually NixOS/HM modules.
    if has_no_module_directive(analysis) {
        return None;
    }

    let root_expr_id = analysis.syntax.module.entry_expr;

    match &analysis.syntax.module[root_expr_id] {
        // Pattern lambda: check destructured fields first, then fall through
        // to context_arg_types if the pattern has `...`.
        Expr::Lambda { pat: Some(pat), .. } => {
            for (name_id, _default) in pat.fields.iter() {
                let Some(name_id) = name_id else { continue };
                if let Some(&tyref) = inference.name_ty_map.get(*name_id) {
                    let ty = ty_at(&inference.arena, tyref);
                    if collect_attrset_fields(&ty).contains_key(first_segment) {
                        return Some(ty);
                    }
                }
            }

            // Only fall through to context_arg_types if the pattern has `...`
            // (i.e. it accepts extra args beyond those listed).
            if !pat.ellipsis {
                return None;
            }
        }

        // Plain lambda (no pattern, e.g. `config: body`) is not a NixOS module
        // convention — don't use context_arg_types.
        Expr::Lambda { pat: None, .. } => return None,

        // Non-lambda root (plain attrset, etc.): fall through to
        // context_arg_types. NixOS modules can be plain `{ services.foo = ...; }`.
        _ => {}
    }

    // Fallback: check context arg types. Covers two cases:
    // 1. Lambda with `...` where `config` isn't destructured
    //    (e.g. `{ pkgs, ... }:`)
    // 2. Plain attrset module with no lambda wrapper
    //    (e.g. `{ services.openssh.enable = true; }`)
    context_arg_types
        .values()
        .find(|ty| collect_attrset_fields(ty).contains_key(first_segment))
        .cloned()
}

/// Check whether the file has a `no-module` directive in its leading comments.
///
/// Scans the first tokens of the syntax tree for a comment containing
/// `no-module`. Both line comments (`# no-module`) and block comments
/// (`/** no-module */`) are recognized. Stops at the first non-trivia token
/// (i.e. the first real code token).
fn has_no_module_directive(analysis: &FileSnapshot) -> bool {
    use rnix::SyntaxKind;

    let root = analysis.syntax.parsed.tree();
    for token in root.syntax().descendants_with_tokens() {
        let rowan::NodeOrToken::Token(t) = token else {
            continue;
        };
        match t.kind() {
            SyntaxKind::TOKEN_COMMENT => {
                if t.text().contains("no-module") {
                    return true;
                }
            }
            SyntaxKind::TOKEN_WHITESPACE => continue,
            // Stop at the first non-trivia token.
            _ => break,
        }
    }
    false
}

/// Walk up through nested AttrSet → AttrpathValue chains to collect parent
/// path context.
///
/// For `{ services.openssh = { enable. } }`, when called on the inner AttrSet
/// (the one containing `enable.`), this returns `["services", "openssh"]` —
/// the segments from the outer AttrpathValue that nests into this AttrSet.
pub(crate) fn collect_parent_attrpath_context(attrset_node: &rnix::ast::AttrSet) -> Vec<SmolStr> {
    let mut all_segments = Vec::new();
    let mut current = attrset_node.syntax().clone();

    loop {
        // Check if this AttrSet is the value of an AttrpathValue.
        let Some(parent) = current.parent() else {
            break;
        };
        let Some(apv) = rnix::ast::AttrpathValue::cast(parent) else {
            break;
        };

        // Collect all segments from the parent AttrpathValue's attrpath.
        if let Some(attrpath) = apv.attrpath() {
            let mut parent_segs = Vec::new();
            for attr in attrpath.attrs() {
                let name = match attr {
                    rnix::ast::Attr::Ident(ref ident) => {
                        ident.ident_token().map(|t| SmolStr::from(t.text()))
                    }
                    rnix::ast::Attr::Str(ref s) => get_str_literal(s),
                    rnix::ast::Attr::Dynamic(_) => None,
                };
                match name {
                    Some(n) if !n.is_empty() => parent_segs.push(n),
                    _ => break,
                }
            }
            // Prepend parent segments (outer-to-inner order).
            all_segments.splice(0..0, parent_segs);
        }

        // Move up to the AttrSet that contains this AttrpathValue.
        let Some(grandparent) = apv.syntax().parent() else {
            break;
        };
        if !rnix::ast::AttrSet::can_cast(grandparent.kind()) {
            break;
        }
        current = grandparent;
    }

    all_segments
}

/// Extract attrset fields from a type, unwrapping Named, Intersection, and Union
/// wrappers as appropriate.
pub(crate) fn collect_attrset_fields(ty: &OwnedTy) -> BTreeMap<SmolStr, OwnedTy> {
    let ty = ty.through_all_externs();
    match ty.get() {
        OutputTy::AttrSet(attr) => attr
            .fields
            .iter()
            .map(|(name, &field)| (name.clone(), child_of(&ty, field)))
            .collect(),

        // Named wraps an alias around an inner type — look through it.
        OutputTy::Named(_, inner) => collect_attrset_fields(&child_of(&ty, *inner)),

        // Intersection of attrsets: merge all fields (a field present in any
        // member is available).
        OutputTy::Intersection(members) => {
            let mut merged = BTreeMap::new();
            for &m in members {
                for (k, v) in collect_attrset_fields(&child_of(&ty, m)) {
                    merged.entry(k).or_insert(v);
                }
            }
            merged
        }

        // Union of attrsets: only fields present in ALL members are safe to
        // complete on.
        OutputTy::Union(members) => {
            let mut iter = members.iter();
            let Some(&first) = iter.next() else {
                return BTreeMap::new();
            };
            let mut common = collect_attrset_fields(&child_of(&ty, first));
            for &m in iter {
                let member_fields = collect_attrset_fields(&child_of(&ty, m));
                common.retain(|k, _| member_fields.contains_key(k));
            }
            common
        }

        _ => BTreeMap::new(),
    }
}

/// Extract the parameter type from a function type.
pub(crate) fn extract_lambda_param(ty: &OwnedTy) -> Option<OwnedTy> {
    let ty = ty.through_all_externs();
    match ty.get() {
        OutputTy::Lambda { param, .. } => Some(child_of(&ty, *param)),
        OutputTy::Named(_, inner) => extract_lambda_param(&child_of(&ty, *inner)),
        // For an intersection of lambdas (overloaded function), try the first
        // member that's a lambda. For a union of lambdas (e.g.
        // canonicalization produced `(A→B) | (A→C)`), the param types are
        // typically identical across members.
        OutputTy::Intersection(members) | OutputTy::Union(members) => members
            .iter()
            .find_map(|&m| extract_lambda_param(&child_of(&ty, m))),
        _ => None,
    }
}

/// Extract the element type from a list type, unwrapping Named and
/// Union/Intersection wrappers as needed.
pub(crate) fn extract_list_element_ty(ty: &OwnedTy) -> Option<OwnedTy> {
    let ty = ty.through_all_externs();
    match ty.get() {
        OutputTy::List(elem) => Some(child_of(&ty, *elem)),
        OutputTy::Named(_, inner) => extract_list_element_ty(&child_of(&ty, *inner)),
        OutputTy::Intersection(members) | OutputTy::Union(members) => members
            .iter()
            .find_map(|&m| extract_list_element_ty(&child_of(&ty, m))),
        _ => None,
    }
}

/// Collect attrset fields from ALL union variants (not just common ones).
///
/// Unlike `collect_attrset_fields` which intersects union members (only keeping
/// fields common to ALL variants), this function merges fields from ALL variants.
/// Used for expected-type completion where the user is constructing a value and
/// can choose ANY variant of a union.
pub(crate) fn collect_union_all_fields(ty: &OwnedTy) -> BTreeMap<SmolStr, OwnedTy> {
    let ty = ty.through_all_externs();
    match ty.get() {
        // Intersection merges too, so that a union inside gets the
        // all-variants treatment rather than falling through to
        // collect_attrset_fields (which intersects union members).
        OutputTy::Union(members) | OutputTy::Intersection(members) => {
            let mut merged = BTreeMap::new();
            for &m in members {
                for (k, v) in collect_union_all_fields(&child_of(&ty, m)) {
                    merged.entry(k).or_insert(v);
                }
            }
            merged
        }
        OutputTy::Named(_, inner) => collect_union_all_fields(&child_of(&ty, *inner)),
        _ => collect_attrset_fields(&ty),
    }
}

/// The type's alias name, if it's a Named type. An applied alias
/// (`Overridable(int)`) gives the alias's own name (`Overridable`).
pub(crate) fn extract_alias_name(ty: &OwnedTy) -> Option<SmolStr> {
    match ty.through_all_externs().get() {
        OutputTy::Named(name, _) => Some(alias_base_name(name)),
        _ => None,
    }
}

/// `Overridable` for a `Named` shown as `Overridable(int)`.
pub(crate) fn alias_base_name(name: &str) -> SmolStr {
    SmolStr::from(name.split_once('(').map_or(name, |(base, _)| base))
}

// Re-export from lang_check::aliases for backward compatibility within the LSP crate.
pub(crate) use lang_check::aliases::parsed_ty_to_output_ty;

/// Convert context args (from tix.toml) to types sharing a single arena.
pub(crate) fn convert_context_args(
    context_args: &HashMap<SmolStr, comment_parser::ParsedTy>,
    registry: &lang_check::aliases::TypeAliasRegistry,
) -> HashMap<SmolStr, OwnedTy> {
    let mut arena = TypeArena::new();
    let roots: Vec<(SmolStr, TyRef)> = context_args
        .iter()
        .map(|(name, parsed_ty)| {
            let output_ty = parsed_ty_to_output_ty(parsed_ty, registry, &mut arena, 0);
            (name.clone(), arena.intern(output_ty))
        })
        .collect();

    let arena = Arc::new(arena);
    roots
        .into_iter()
        .map(|(name, root)| (name, ty_at(&arena, root)))
        .collect()
}

/// Collect attrpath segments from an Attrpath node, relative to a boundary position.
///
/// When `inclusive` is true (hover), includes the segment whose end >= boundary.
/// When `inclusive` is false (completion), excludes segments whose start >= boundary.
/// Handles both Ident and Str attrs.
pub(crate) fn collect_attrpath_segments(
    attrpath: &rnix::ast::Attrpath,
    boundary: rowan::TextSize,
    inclusive: bool,
) -> Vec<SmolStr> {
    let mut segments = Vec::new();

    for attr in attrpath.attrs() {
        // In exclusive mode (completion), skip segments at or after the boundary.
        if !inclusive && attr.syntax().text_range().start() >= boundary {
            break;
        }

        let name = match attr {
            rnix::ast::Attr::Ident(ref ident) => {
                ident.ident_token().map(|t| SmolStr::from(t.text()))
            }
            rnix::ast::Attr::Str(ref s) => get_str_literal(s),
            rnix::ast::Attr::Dynamic(_) => None,
        };

        match name {
            Some(n) if !n.is_empty() => {
                segments.push(n);
                // In inclusive mode (hover), stop after the boundary segment.
                if inclusive && attr.syntax().text_range().end() >= boundary {
                    break;
                }
            }
            _ => break,
        }
    }

    segments
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_ty::{AttrSetTy, OutputTy, PrimitiveTy, TypeArena};

    /// `node`, whose children live in `arena`, as a navigable type.
    fn owned(mut arena: TypeArena, node: OutputTy) -> OwnedTy {
        let root = arena.intern(node);
        ty_at(&Arc::new(arena), root)
    }

    fn prim(ty: &OwnedTy) -> OutputTy {
        ty.get().clone()
    }

    // Build primitive TyRef helpers to avoid repeated arena.intern() calls.
    fn mk_int(arena: &mut TypeArena) -> TyRef {
        arena.intern(OutputTy::Primitive(PrimitiveTy::Int))
    }
    fn mk_string(arena: &mut TypeArena) -> TyRef {
        arena.intern(OutputTy::Primitive(PrimitiveTy::String))
    }
    fn mk_bool(arena: &mut TypeArena) -> TyRef {
        arena.intern(OutputTy::Primitive(PrimitiveTy::Bool))
    }

    fn mk_attrset(arena: &mut TypeArena, fields: &[(&str, TyRef)]) -> TyRef {
        let map = fields
            .iter()
            .map(|(k, v)| (SmolStr::from(*k), *v))
            .collect();
        arena.intern(OutputTy::AttrSet(AttrSetTy::from_fields(map)))
    }

    #[test]
    fn collect_fields_plain_attrset() {
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let str_ = mk_string(&mut arena);
        let ty_ref = mk_attrset(&mut arena, &[("x", int), ("y", str_)]);
        let node = arena[ty_ref].clone();
        let ty = owned(arena, node);
        let fields = collect_attrset_fields(&ty);
        assert_eq!(fields.len(), 2);
        assert_eq!(prim(&fields["x"]), OutputTy::Primitive(PrimitiveTy::Int));
        assert_eq!(prim(&fields["y"]), OutputTy::Primitive(PrimitiveTy::String));
    }

    #[test]
    fn collect_fields_named_wrapper() {
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let inner = mk_attrset(&mut arena, &[("x", int)]);
        let ty_ref = arena.intern(OutputTy::Named(SmolStr::from("Foo"), inner));
        let node = arena[ty_ref].clone();
        let ty = owned(arena, node);
        let fields = collect_attrset_fields(&ty);
        assert_eq!(fields.len(), 1);
        assert_eq!(prim(&fields["x"]), OutputTy::Primitive(PrimitiveTy::Int));
    }

    #[test]
    fn applied_alias_name_is_the_alias() {
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let ty_ref = arena.intern(OutputTy::Named(SmolStr::from("Overridable(int)"), int));
        let node = arena[ty_ref].clone();
        let ty = owned(arena, node);
        assert_eq!(extract_alias_name(&ty).as_deref(), Some("Overridable"));
    }

    #[test]
    fn collect_fields_intersection() {
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let str_ = mk_string(&mut arena);
        let a = mk_attrset(&mut arena, &[("x", int)]);
        let b = mk_attrset(&mut arena, &[("y", str_)]);
        let ty = owned(arena, OutputTy::Intersection(vec![a, b]));
        let fields = collect_attrset_fields(&ty);
        assert_eq!(fields.len(), 2);
        assert!(fields.contains_key("x"));
        assert!(fields.contains_key("y"));
    }

    #[test]
    fn collect_fields_union_common_only() {
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let str_ = mk_string(&mut arena);
        let bool_ = mk_bool(&mut arena);
        // {x: int, y: str} | {x: int, z: bool} → common field is x
        let a = mk_attrset(&mut arena, &[("x", int), ("y", str_)]);
        let b = mk_attrset(&mut arena, &[("x", int), ("z", bool_)]);
        let ty = owned(arena, OutputTy::Union(vec![a, b]));
        let fields = collect_attrset_fields(&ty);
        assert_eq!(fields.len(), 1, "only common field x should remain");
        assert!(fields.contains_key("x"));
    }

    #[test]
    fn collect_fields_union_empty() {
        // Non-attrset union members produce no fields.
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let str_ = mk_string(&mut arena);
        let ty = owned(arena, OutputTy::Union(vec![int, str_]));
        let fields = collect_attrset_fields(&ty);
        assert!(fields.is_empty());
    }

    #[test]
    fn collect_fields_nested_named_inter() {
        // Named("A", {x:int}) & {y:str} → {x:int, y:str}
        let mut arena = TypeArena::new();
        let int = mk_int(&mut arena);
        let str_ = mk_string(&mut arena);
        let inner = mk_attrset(&mut arena, &[("x", int)]);
        let named_ref = arena.intern(OutputTy::Named(SmolStr::from("A"), inner));
        let attrset_ref = mk_attrset(&mut arena, &[("y", str_)]);
        let ty = owned(arena, OutputTy::Intersection(vec![named_ref, attrset_ref]));
        let fields = collect_attrset_fields(&ty);
        assert_eq!(fields.len(), 2);
        assert!(fields.contains_key("x"));
        assert!(fields.contains_key("y"));
    }

    /// An imported type is an `Extern` into another arena; its fields
    /// resolve there.
    #[test]
    fn collect_fields_through_extern() {
        let mut imported = TypeArena::new();
        let int = mk_int(&mut imported);
        let inner = mk_attrset(&mut imported, &[("val", int)]);
        let node = imported[inner].clone();
        let imported = owned(imported, node);

        let mut arena = TypeArena::new();
        mk_string(&mut arena);
        let ext = arena.intern(OutputTy::Extern(lang_ty::ExternTy::whole(imported)));
        let outer = mk_attrset(&mut arena, &[("a", ext)]);
        let node = arena[outer].clone();
        let ty = owned(arena, node);

        let val = resolve_through_segments(&ty, &["a".into(), "val".into()]).expect("val");
        assert_eq!(prim(&val), OutputTy::Primitive(PrimitiveTy::Int));
    }

    fn make_lambda(arena: &mut TypeArena, param: TyRef, body: TyRef) -> TyRef {
        arena.intern(OutputTy::Lambda { param, body })
    }

    #[test]
    fn extract_param_lambda() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let str_ref = mk_string(&mut arena);
        let lam_ref = make_lambda(&mut arena, int_ref, str_ref);
        let node = arena[lam_ref].clone();
        let ty = owned(arena, node);
        let result = extract_lambda_param(&ty).map(|ty| prim(&ty));
        assert_eq!(result, Some(OutputTy::Primitive(PrimitiveTy::Int)));
    }

    #[test]
    fn extract_param_named_lambda() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let str_ref = mk_string(&mut arena);
        let lam_ref = make_lambda(&mut arena, int_ref, str_ref);
        let named_ref = arena.intern(OutputTy::Named(SmolStr::from("F"), lam_ref));
        let node = arena[named_ref].clone();
        let ty = owned(arena, node);
        let result = extract_lambda_param(&ty).map(|ty| prim(&ty));
        assert_eq!(result, Some(OutputTy::Primitive(PrimitiveTy::Int)));
    }

    #[test]
    fn extract_param_intersection_of_lambdas() {
        // First lambda match wins.
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let bool_ref = mk_bool(&mut arena);
        let str_ref = mk_string(&mut arena);
        let lam1 = make_lambda(&mut arena, int_ref, str_ref);
        let lam2 = make_lambda(&mut arena, bool_ref, str_ref);
        let ty = owned(arena, OutputTy::Intersection(vec![lam1, lam2]));
        let result = extract_lambda_param(&ty).map(|ty| prim(&ty));
        assert_eq!(result, Some(OutputTy::Primitive(PrimitiveTy::Int)));
    }

    #[test]
    fn extract_param_union_of_lambdas() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let bool_ref = mk_bool(&mut arena);
        let str_ref = mk_string(&mut arena);
        let lam1 = make_lambda(&mut arena, int_ref, str_ref);
        let lam2 = make_lambda(&mut arena, int_ref, bool_ref);
        let ty = owned(arena, OutputTy::Union(vec![lam1, lam2]));
        let result = extract_lambda_param(&ty).map(|ty| prim(&ty));
        assert_eq!(result, Some(OutputTy::Primitive(PrimitiveTy::Int)));
    }

    // ------------------------------------------------------------------
    // extract_list_element_ty
    // ------------------------------------------------------------------

    #[test]
    fn extract_list_element() {
        let mut arena = TypeArena::new();
        let str_ref = mk_string(&mut arena);
        let list_ref = arena.intern(OutputTy::List(str_ref));
        let node = arena[list_ref].clone();
        let ty = owned(arena, node);
        assert_eq!(
            extract_list_element_ty(&ty).map(|ty| prim(&ty)),
            Some(OutputTy::Primitive(PrimitiveTy::String))
        );
    }

    #[test]
    fn extract_list_element_named() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let list_ref = arena.intern(OutputTy::List(int_ref));
        let named_ref = arena.intern(OutputTy::Named(SmolStr::from("MyList"), list_ref));
        let node = arena[named_ref].clone();
        let ty = owned(arena, node);
        assert_eq!(
            extract_list_element_ty(&ty).map(|ty| prim(&ty)),
            Some(OutputTy::Primitive(PrimitiveTy::Int))
        );
    }

    #[test]
    fn extract_list_element_non_list() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let node = arena[int_ref].clone();
        let ty = owned(arena, node);
        assert_eq!(extract_list_element_ty(&ty).map(|ty| prim(&ty)), None);
    }

    // ------------------------------------------------------------------
    // collect_union_all_fields
    // ------------------------------------------------------------------

    #[test]
    fn collect_union_all_fields_basic() {
        let mut arena = TypeArena::new();
        let str_ref = mk_string(&mut arena);
        let a = mk_attrset(&mut arena, &[("escaped", str_ref)]);
        let b = mk_attrset(&mut arena, &[("tmpfs", str_ref)]);
        let c = mk_attrset(&mut arena, &[("unescaped", str_ref)]);
        let ty = owned(arena, OutputTy::Union(vec![a, b, c]));
        let fields = collect_union_all_fields(&ty);
        assert_eq!(fields.len(), 3);
        assert!(fields.contains_key("escaped"));
        assert!(fields.contains_key("tmpfs"));
        assert!(fields.contains_key("unescaped"));
    }

    #[test]
    fn collect_union_all_fields_non_attrset_skipped() {
        let mut arena = TypeArena::new();
        let str_ref = mk_string(&mut arena);
        let a = mk_attrset(&mut arena, &[("escaped", str_ref)]);
        let ty = owned(arena, OutputTy::Union(vec![str_ref, a]));
        let fields = collect_union_all_fields(&ty);
        assert_eq!(fields.len(), 1);
        assert!(fields.contains_key("escaped"));
    }

    #[test]
    fn collect_union_all_fields_plain_attrset() {
        let mut arena = TypeArena::new();
        let str_ref = mk_string(&mut arena);
        let attrset_ref = mk_attrset(&mut arena, &[("x", str_ref)]);
        let node = arena[attrset_ref].clone();
        let ty = owned(arena, node);
        let fields = collect_union_all_fields(&ty);
        assert_eq!(fields.len(), 1);
        assert!(fields.contains_key("x"));
    }

    #[test]
    fn collect_union_all_fields_named_union() {
        // Named("Foo", Union([{a: int}, {b: str}])) should unwrap Named
        // and collect from ALL union variants.
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let str_ref = mk_string(&mut arena);
        let a = mk_attrset(&mut arena, &[("a", int_ref)]);
        let b = mk_attrset(&mut arena, &[("b", str_ref)]);
        let union_ref = arena.intern(OutputTy::Union(vec![a, b]));
        let named_ref = arena.intern(OutputTy::Named(SmolStr::from("Foo"), union_ref));
        let node = arena[named_ref].clone();
        let ty = owned(arena, node);
        let fields = collect_union_all_fields(&ty);
        assert_eq!(fields.len(), 2);
        assert!(fields.contains_key("a"));
        assert!(fields.contains_key("b"));
    }

    #[test]
    fn collect_union_all_fields_overlapping() {
        let mut arena = TypeArena::new();
        let int_ref = mk_int(&mut arena);
        let str_ref = mk_string(&mut arena);
        let bool_ref = mk_bool(&mut arena);
        let a = mk_attrset(&mut arena, &[("x", int_ref), ("y", str_ref)]);
        let b = mk_attrset(&mut arena, &[("x", bool_ref), ("z", str_ref)]);
        let ty = owned(arena, OutputTy::Union(vec![a, b]));
        let fields = collect_union_all_fields(&ty);
        assert_eq!(fields.len(), 3, "all 3 fields: {fields:?}");
        assert!(fields.contains_key("x"));
        assert!(fields.contains_key("y"));
        assert!(fields.contains_key("z"));
    }
}
