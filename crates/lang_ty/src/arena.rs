// ==============================================================================
// TypeArena — arena-interned OutputTy storage with hash-consing
// ==============================================================================
//
// Replaces Arc<OutputTy>-based TyRef with arena-indexed TyRef (4-byte Idx).
// Each unique OutputTy is stored once; structurally identical types share the
// same index. This eliminates per-node allocation overhead, enables O(1)
// equality via index comparison, and improves cache locality.

use std::cell::OnceCell;
use std::fmt;
use std::ops::{ControlFlow, Index};
use std::sync::Arc;

use crate::arc_ty::{
    needs_parens_in_intersection_member, needs_parens_in_lambda_param, needs_parens_in_neg,
    needs_parens_in_pred, needs_parens_in_union_member, quote_str_lit, tyvar_name, DisplayConfig,
    PRED_ANON_SUBJECT, UNKNOWN_TYVAR,
};
use crate::{AttrSetTy, OutputTy, PrimitiveTy, Substitutions};
use hashbrown::HashTable;
use la_arena::{Arena, Idx};
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::BuildHasher;

/// Compact 4-byte index into a TypeArena. Copy, no atomic refcounting.
pub type TyRef = Idx<OutputTy>;

// ==============================================================================
// TypeArena
// ==============================================================================

/// Arena-allocated output type storage with hash-consing.
///
/// All OutputTy nodes are stored in a contiguous Vec (via la_arena::Arena).
/// The `index` ensures structurally identical nodes get the same index.
#[derive(Clone)]
pub struct TypeArena {
    inner: Arena<OutputTy>,
    /// Hash-consing: structurally identical types get the same index. Holds
    /// each node's hash and index, not a copy of the node: an attrset node
    /// owns its field map, and copying those doubled an arena's size.
    index: HashTable<(u64, TyRef)>,
    form: ArenaForm,
}

fn node_hash(node: &OutputTy) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(node)
}

/// Whether an arena's nodes are in [`Signature`] canonical form.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ArenaForm {
    Raw,
    /// Built by [`Signature::new`]; any later allocation makes it `Raw`.
    Signature,
}

impl TypeArena {
    pub fn new() -> Self {
        Self {
            inner: Arena::new(),
            index: HashTable::new(),
            form: ArenaForm::Raw,
        }
    }

    /// Intern a type node. Returns existing index if structurally identical
    /// node already exists, otherwise allocates and returns new index.
    pub fn intern(&mut self, node: OutputTy) -> TyRef {
        // Every node is allocated here, so a short index was dropped.
        if self.index.len() < self.inner.len() {
            self.rebuild_index();
        }

        let hash = node_hash(&node);
        let nodes = &self.inner;
        if let Some(&(_, id)) = self.index.find(hash, |&(entry_hash, id)| {
            entry_hash == hash && nodes[id] == node
        }) {
            return id;
        }

        self.form = ArenaForm::Raw;
        let id = self.inner.alloc(node);
        self.index
            .insert_unique(hash, (hash, id), |&(entry_hash, _)| entry_hash);
        id
    }

    fn rebuild_index(&mut self) {
        self.index = HashTable::with_capacity(self.inner.len());
        for (id, node) in self.inner.iter() {
            let hash = node_hash(node);
            self.index
                .insert_unique(hash, (hash, id), |&(entry_hash, _)| entry_hash);
        }
    }

    /// Frees the hash-consing index for arenas that are done growing.
    /// Interning again rebuilds it.
    pub fn drop_index(&mut self) {
        self.index = HashTable::new();
        self.inner.shrink_to_fit();
    }

    /// Look up a type by index.
    pub fn get(&self, ty: TyRef) -> &OutputTy {
        &self.inner[ty]
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    // ==========================================================================
    // Display
    // ==========================================================================

    /// Create a displayable wrapper for a type.
    pub fn display(&self, ty: TyRef) -> TypeDisplay<'_> {
        TypeDisplay { arena: self, ty }
    }

    /// The node `ty` displays as: an `Extern` shows the node it stands for.
    fn shown(&self, ty: TyRef) -> &OutputTy {
        match &self[ty] {
            OutputTy::Extern(owned) => owned.arena.shown(owned.root),
            node => node,
        }
    }

    /// One past the highest variable of `ty` outside its `Extern`s: where
    /// the names of those externs' variables start.
    fn var_span(&self, ty: TyRef) -> u32 {
        let vars = self.local_free_type_vars(ty);
        vars.iter().max().map_or(0, |&max| max.saturating_add(1))
    }

    /// Render the type with truncation limits applied.
    pub fn display_truncated(&self, ty: TyRef, config: &DisplayConfig) -> String {
        if config.is_unlimited() {
            return format!("{}", self.display(ty));
        }
        let mut buf = String::new();
        let mut state = TruncState {
            config,
            bytes_written: 0,
            budget_exceeded: false,
            vars: VarScope::new(0, ty),
        };
        self.write_truncated(ty, &mut buf, &mut state, 0);
        buf
    }

    // ==========================================================================
    // Traversal / query methods (moved from impl OutputTy)
    // ==========================================================================

    /// Returns true if this type or any child contains a TyVar.
    pub fn has_type_vars(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::TyVar(_)))
    }

    /// Normalize all ty vars to start from 0 instead of the original indices.
    /// `Extern` nodes keep their own (already normalized) numbering.
    pub fn normalize_vars(&mut self, ty: TyRef) -> TyRef {
        // Extern types are already finalized in their source arena.
        if matches!(self[ty], OutputTy::Extern(_)) {
            return ty;
        }
        let free_vars = self.local_free_type_vars(ty);

        // Concrete types with no TyVar nodes are already normalized.
        if free_vars.is_empty() {
            return ty;
        }

        let subs: Substitutions = free_vars
            .iter()
            .enumerate()
            .map(|(i, var)| (*var, i as u32))
            .collect();

        // Handle root TyVar directly.
        if let OutputTy::TyVar(x) = self[ty] {
            return self.intern(OutputTy::TyVar(*subs.get(&x).unwrap()));
        }

        let mut cache = FxHashMap::default();
        self.normalize_inner_cached(ty, &subs, &mut cache)
    }

    /// Memoized normalize_inner that caches by TyRef identity.
    pub(crate) fn normalize_inner_cached(
        &mut self,
        ty: TyRef,
        subs: &Substitutions,
        cache: &mut FxHashMap<TyRef, TyRef>,
    ) -> TyRef {
        if let Some(&cached) = cache.get(&ty) {
            return cached;
        }
        let node = self[ty].clone();
        let result = crate::stack::with_stack(|| {
            if let OutputTy::TyVar(x) = &node {
                return self.intern(OutputTy::TyVar(*subs.get(x).unwrap()));
            }
            let new_node =
                node.map_children(&mut |child| self.normalize_inner_cached(child, subs, cache));
            self.intern(new_node)
        });
        cache.insert(ty, result);
        result
    }

    /// Check if `normalize_replacing_unknown` would actually mutate the arena.
    /// Returns false when the type has no free vars and isn't a bare TyVar,
    /// meaning normalization would return the input unchanged.
    pub fn needs_var_normalization(&self, ty: TyRef) -> bool {
        if matches!(self[ty], OutputTy::Extern(_)) {
            return false;
        }
        if matches!(self[ty], OutputTy::TyVar(_)) {
            return true;
        }
        !self.local_free_type_vars(ty).is_empty()
    }

    /// Like `normalize_vars`, but displays `?` when the entire type is a bare
    /// type variable (meaning "unconstrained / unknown").
    pub fn normalize_replacing_unknown(&mut self, ty: TyRef) -> TyRef {
        if matches!(self[ty], OutputTy::Extern(_)) {
            return ty;
        }
        if matches!(self[ty], OutputTy::TyVar(_)) {
            return self.intern(OutputTy::TyVar(UNKNOWN_TYVAR));
        }
        self.normalize_vars(ty)
    }

    /// Collect free type variables in order of first appearance, deduplicated.
    pub fn free_type_vars(&self, ty: TyRef) -> Vec<u32> {
        self.free_type_vars_with(ty, ExternVars::Include)
    }

    /// Like `free_type_vars`, but without the variables of `Extern` nodes:
    /// those are numbered in their own arena.
    fn local_free_type_vars(&self, ty: TyRef) -> Vec<u32> {
        self.free_type_vars_with(ty, ExternVars::Skip)
    }

    fn free_type_vars_with(&self, ty: TyRef, externs: ExternVars) -> Vec<u32> {
        let mut result = Vec::new();
        let mut seen = FxHashSet::default();
        let mut visited = FxHashSet::default();
        self.collect_free_type_vars(ty, externs, &mut result, &mut seen, &mut visited);
        result
    }

    fn collect_free_type_vars(
        &self,
        ty: TyRef,
        externs: ExternVars,
        result: &mut Vec<u32>,
        seen: &mut FxHashSet<u32>,
        visited: &mut FxHashSet<TyRef>,
    ) {
        if let OutputTy::Extern(owned) = &self[ty] {
            if externs == ExternVars::Skip {
                return;
            }
            // Delegate to the external arena for its free vars.
            let ext_vars = owned.arena.free_type_vars(owned.root);
            for v in ext_vars {
                if seen.insert(v) {
                    result.push(v);
                }
            }
            return;
        }
        if let OutputTy::TyVar(x) = self[ty] {
            if seen.insert(x) {
                result.push(x);
            }
            return;
        }
        crate::stack::with_stack(|| {
            self[ty].for_each_child(&mut |child| {
                if visited.insert(child) {
                    self.collect_free_type_vars(child, externs, result, seen, visited);
                }
            });
        });
    }

    /// Collect free type vars for an attrset's fields and dyn_ty.
    pub fn free_type_vars_attrset(&self, attr: &AttrSetTy<TyRef>) -> Vec<u32> {
        let mut result = Vec::new();
        let mut seen = FxHashSet::default();
        let mut visited = FxHashSet::default();
        for &v in attr.fields.values() {
            self.collect_free_type_vars(
                v,
                ExternVars::Include,
                &mut result,
                &mut seen,
                &mut visited,
            );
        }
        if let Some(dyn_ty) = attr.dyn_ty {
            self.collect_free_type_vars(
                dyn_ty,
                ExternVars::Include,
                &mut result,
                &mut seen,
                &mut visited,
            );
        }
        for &v in attr.defaults().map(|(_, v)| v) {
            self.collect_free_type_vars(
                v,
                ExternVars::Include,
                &mut result,
                &mut seen,
                &mut visited,
            );
        }
        result
    }

    /// Returns true if any Lambda has a non-primitive param type.
    pub fn has_non_primitive_lambda_param(&self, ty: TyRef) -> bool {
        let mut visited = FxHashSet::default();
        self.has_non_primitive_lambda_param_inner(ty, &mut visited)
    }

    fn has_non_primitive_lambda_param_inner(
        &self,
        ty: TyRef,
        visited: &mut FxHashSet<TyRef>,
    ) -> bool {
        let node = &self[ty];
        if let OutputTy::Lambda { param, .. } = node {
            if !matches!(
                self[*param],
                OutputTy::Primitive(_) | OutputTy::StrLit(_) | OutputTy::TyVar(_)
            ) {
                return true;
            }
        }
        node.try_for_each_child(&mut |child| {
            if visited.insert(child) && self.has_non_primitive_lambda_param_inner(child, visited) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        })
        .is_break()
    }

    /// Returns true if this type or any child contains a Union or Intersection.
    pub fn contains_union_or_intersection(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| {
            matches!(node, OutputTy::Union(_) | OutputTy::Intersection(_))
        })
    }

    /// Returns true if this type or any child contains an Intersection.
    pub fn contains_intersection(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Intersection(_)))
    }

    /// Returns true if this type or any child contains a Neg.
    /// How the argument is spelled in a displayed `a -> a is T`: the param's
    /// type variable, or `_` when the param is anything else.
    fn pred_subject(&self, param: TyRef) -> String {
        match &self[param] {
            OutputTy::TyVar(var) => tyvar_name(*var),
            _ => PRED_ANON_SUBJECT.to_string(),
        }
    }

    pub fn contains_neg(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Neg(_)))
    }

    /// Returns true if this type is or contains Top or Bottom.
    pub fn contains_top_or_bottom(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Top | OutputTy::Bottom))
    }

    /// Returns true if this type is or contains a bare TyVar outside Lambda params.
    pub fn contains_bare_tyvar(&self, ty: TyRef) -> bool {
        let mut visited = FxHashSet::default();
        self.contains_bare_tyvar_inner(ty, &mut visited)
    }

    fn contains_bare_tyvar_inner(&self, ty: TyRef, visited: &mut FxHashSet<TyRef>) -> bool {
        match &self[ty] {
            OutputTy::TyVar(_) => true,
            OutputTy::Lambda { body, .. } => {
                visited.insert(*body) && self.contains_bare_tyvar_inner(*body, visited)
            }
            node => node
                .try_for_each_child(&mut |child| {
                    if visited.insert(child) && self.contains_bare_tyvar_inner(child, visited) {
                        ControlFlow::Break(())
                    } else {
                        ControlFlow::Continue(())
                    }
                })
                .is_break(),
        }
    }

    /// Returns true if any TyVar index appears in Lambda param position more
    /// than once across distinct Lambdas.
    pub fn has_shared_tyvar_across_lambda_params(&self, ty: TyRef) -> bool {
        let mut seen = FxHashSet::default();
        let mut visited = FxHashSet::default();
        self.check_shared_lambda_param_tyvars(ty, &mut seen, &mut visited)
    }

    fn check_shared_lambda_param_tyvars(
        &self,
        ty: TyRef,
        seen: &mut FxHashSet<u32>,
        visited: &mut FxHashSet<TyRef>,
    ) -> bool {
        match &self[ty] {
            OutputTy::Lambda { param, body } => {
                if let OutputTy::TyVar(idx) = self[*param] {
                    if !seen.insert(idx) {
                        return true;
                    }
                }
                (visited.insert(*param)
                    && self.check_shared_lambda_param_tyvars(*param, seen, visited))
                    || (visited.insert(*body)
                        && self.check_shared_lambda_param_tyvars(*body, seen, visited))
            }
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Bottom
            | OutputTy::Top => false,
            node => node
                .try_for_each_child(&mut |child| {
                    if visited.insert(child)
                        && self.check_shared_lambda_param_tyvars(child, seen, visited)
                    {
                        ControlFlow::Break(())
                    } else {
                        ControlFlow::Continue(())
                    }
                })
                .is_break(),
        }
    }

    /// Returns true if this type contains a mapped type.
    pub fn contains_map(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Map { .. }))
    }

    /// Replace `TyVar`s per `subst`. Subtrees without them are shared.
    pub fn substitute_vars(&mut self, ty: TyRef, subst: &FxHashMap<u32, TyRef>) -> TyRef {
        let mut cache = FxHashMap::default();
        self.substitute_vars_cached(ty, subst, &mut cache)
    }

    fn substitute_vars_cached(
        &mut self,
        ty: TyRef,
        subst: &FxHashMap<u32, TyRef>,
        cache: &mut FxHashMap<TyRef, TyRef>,
    ) -> TyRef {
        if let Some(&done) = cache.get(&ty) {
            return done;
        }

        let node = self[ty].clone();
        let result = match node {
            OutputTy::TyVar(var) => subst.get(&var).copied().unwrap_or(ty),
            OutputTy::Extern(_) => ty,
            node => {
                let new_node = crate::stack::with_stack(|| {
                    node.map_children(&mut |child| self.substitute_vars_cached(child, subst, cache))
                });
                if new_node == node {
                    ty
                } else {
                    self.intern(new_node)
                }
            }
        };
        cache.insert(ty, result);
        result
    }

    /// Returns true if this type contains a Named wrapper.
    pub fn contains_named(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Named(..)))
    }

    /// Unwrap Named wrappers to get at the structural type.
    pub fn unwrap_named(&self, ty: TyRef) -> TyRef {
        match &self[ty] {
            OutputTy::Named(_, inner) => self.unwrap_named(*inner),
            // Extern types may have Named at their root — but unwrapping
            // would cross arena boundaries. Return as-is; callers that need
            // to inspect the structure should match on Extern explicitly.
            _ => ty,
        }
    }

    /// Recursively flatten, deduplicate, and sort Union/Intersection members
    /// for order-insensitive comparison.
    pub fn normalize_set_ops(&mut self, ty: TyRef) -> TyRef {
        if matches!(self[ty], OutputTy::Extern(_)) {
            return ty;
        }
        let mut cache = FxHashMap::default();
        self.normalize_set_ops_cached(ty, &mut cache)
    }

    fn normalize_set_ops_cached(
        &mut self,
        ty: TyRef,
        cache: &mut FxHashMap<TyRef, TyRef>,
    ) -> TyRef {
        if let Some(&cached) = cache.get(&ty) {
            return cached;
        }

        // Clone only what's needed: members vec for Union/Intersection (to release
        // the borrow before calling &mut self methods), full node only for the
        // fallback case that needs map_children.
        let result = match &self[ty] {
            OutputTy::Union(members) => {
                let members = members.clone();
                let mut flat = Vec::new();
                self.flatten_set_op_cached(&members, &mut flat, cache, true);
                flat.sort_by(|a, b| self[*a].cmp(&self[*b]));
                flat.dedup();
                if flat.len() == 1 {
                    flat[0]
                } else {
                    self.intern(OutputTy::Union(flat))
                }
            }
            OutputTy::Intersection(members) => {
                let members = members.clone();
                let mut flat = Vec::new();
                self.flatten_set_op_cached(&members, &mut flat, cache, false);
                flat.sort_by(|a, b| self[*a].cmp(&self[*b]));
                flat.dedup();
                if flat.len() == 1 {
                    flat[0]
                } else {
                    self.intern(OutputTy::Intersection(flat))
                }
            }
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Top
            | OutputTy::Bottom => ty,
            _ => {
                let node = self[ty].clone();
                let new_node =
                    node.map_children(&mut |child| self.normalize_set_ops_cached(child, cache));
                self.intern(new_node)
            }
        };
        cache.insert(ty, result);
        result
    }

    fn flatten_set_op_cached(
        &mut self,
        members: &[TyRef],
        out: &mut Vec<TyRef>,
        cache: &mut FxHashMap<TyRef, TyRef>,
        is_union: bool,
    ) {
        for &m in members {
            let normalized = self.normalize_set_ops_cached(m, cache);
            let node = self[normalized].clone();
            let should_flatten = if is_union {
                matches!(node, OutputTy::Union(_))
            } else {
                matches!(node, OutputTy::Intersection(_))
            };
            if should_flatten {
                match node {
                    OutputTy::Union(inner) | OutputTy::Intersection(inner) => {
                        out.extend(inner);
                    }
                    _ => unreachable!(),
                }
            } else {
                out.push(normalized);
            }
        }
    }

    // ==========================================================================
    // Internal helpers
    // ==========================================================================

    /// Returns true if any node in this type tree matches `pred`.
    /// Short-circuits on first hit. Uses a visited set for DAG safety.
    fn any_node_matches(&self, ty: TyRef, pred: &impl Fn(&OutputTy) -> bool) -> bool {
        let mut visited = FxHashSet::default();
        self.any_node_matches_inner(ty, pred, &mut visited)
    }

    fn any_node_matches_inner(
        &self,
        ty: TyRef,
        pred: &impl Fn(&OutputTy) -> bool,
        visited: &mut FxHashSet<TyRef>,
    ) -> bool {
        let node = &self[ty];
        if let OutputTy::Extern(owned) = node {
            return owned.arena.any_node_matches(owned.root, pred);
        }
        if pred(node) {
            return true;
        }
        node.try_for_each_child(&mut |child| {
            if visited.insert(child) && self.any_node_matches_inner(child, pred, visited) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        })
        .is_break()
    }

    // ==========================================================================
    // Compact — extract reachable subtree into a new arena
    // ==========================================================================

    /// Deep-copy a type and its reachable subtree into a new compact arena.
    pub fn compact(&self, root: TyRef) -> (TypeArena, TyRef) {
        let mut new_arena = TypeArena::new();
        let mut mapping: FxHashMap<TyRef, TyRef> = FxHashMap::default();
        let new_root = compact_inner(self, root, &mut new_arena, &mut mapping);
        (new_arena, new_root)
    }

    // ==========================================================================
    // Truncated display helpers
    // ==========================================================================

    fn write_truncated(
        &self,
        ty: TyRef,
        buf: &mut String,
        state: &mut TruncState<'_>,
        depth: usize,
    ) {
        if state.budget_exceeded {
            return;
        }

        let node = self[ty].clone();
        crate::stack::with_stack(|| match &node {
            OutputTy::Extern(owned) => {
                let inner = VarScope::new(state.vars.extern_base(self), owned.root);
                let outer = std::mem::replace(&mut state.vars, inner);
                owned.arena.write_truncated(owned.root, buf, state, depth);
                state.vars = outer;
            }
            OutputTy::TyVar(x) => {
                let name = state.vars.name(*x);
                state.push(buf, &name);
            }
            OutputTy::Primitive(p) => {
                state.push(buf, &format!("{p}"));
            }
            OutputTy::StrLit(text) => {
                state.push(buf, &quote_str_lit(text));
            }
            OutputTy::Bottom => {
                state.push(buf, "never");
            }
            OutputTy::Top => {
                state.push(buf, "any");
            }
            OutputTy::Named(name, _) => {
                state.push(buf, name);
            }
            OutputTy::List(inner) => {
                if state.at_depth_limit(depth) {
                    state.push(buf, "[...]");
                } else {
                    state.push(buf, "[");
                    if !state.budget_exceeded {
                        self.write_truncated(*inner, buf, state, depth + 1);
                    }
                    if !state.budget_exceeded {
                        state.push(buf, "]");
                    }
                }
            }
            OutputTy::Lambda { param, body } => {
                if state.at_depth_limit(depth) {
                    state.push(buf, "... -> ...");
                } else {
                    if needs_parens_in_lambda_param(self.shown(*param)) {
                        state.push(buf, "(");
                        if !state.budget_exceeded {
                            self.write_truncated(*param, buf, state, depth + 1);
                        }
                        if !state.budget_exceeded {
                            state.push(buf, ")");
                        }
                    } else {
                        self.write_truncated(*param, buf, state, depth + 1);
                    }
                    if !state.budget_exceeded {
                        state.push(buf, " -> ");
                    }

                    let (shown, close) = match &self[*body] {
                        OutputTy::Pred(asserted) => {
                            let parens = needs_parens_in_pred(self.shown(*asserted));
                            let open = if parens { "(" } else { "" };
                            if !state.budget_exceeded {
                                let subject = self.pred_subject(*param);
                                state.push(buf, &format!("{subject} is {open}"));
                            }
                            (*asserted, if parens { ")" } else { "" })
                        }
                        _ => (*body, ""),
                    };
                    if !state.budget_exceeded {
                        self.write_truncated(shown, buf, state, depth + 1);
                    }
                    if !state.budget_exceeded {
                        state.push(buf, close);
                    }
                }
            }
            // Outside a lambda body a predicate is just a bool.
            OutputTy::Pred(_) => {
                state.push(buf, &format!("{}", PrimitiveTy::Bool));
            }
            OutputTy::Map { src, mapper, mods } => {
                let keyword = mods.keyword().unwrap_or("Map");
                if state.at_depth_limit(depth) {
                    state.push(buf, &format!("{keyword}(...)"));
                    return;
                }
                state.push(buf, &format!("{keyword}("));
                if !state.budget_exceeded {
                    self.write_truncated(*src, buf, state, depth + 1);
                }
                // `Partial`/`Required` have an implied identity mapper.
                if mods.keyword().is_some() {
                    if !state.budget_exceeded {
                        state.push(buf, ")");
                    }
                    return;
                }
                if !state.budget_exceeded {
                    state.push(buf, ", ");
                }
                if !state.budget_exceeded {
                    self.write_truncated(*mapper, buf, state, depth + 1);
                }
                if !state.budget_exceeded {
                    state.push(buf, ")");
                }
            }
            OutputTy::KeyOp(op) => {
                let keyword = op.keyword();
                if state.at_depth_limit(depth) {
                    state.push(buf, &format!("{keyword}(...)"));
                    return;
                }
                state.push(buf, &format!("{keyword}("));
                for (i, &arg) in op.args().enumerate() {
                    if i > 0 && !state.budget_exceeded {
                        state.push(buf, ", ");
                    }
                    if !state.budget_exceeded {
                        self.write_truncated(arg, buf, state, depth + 1);
                    }
                }
                if let Some(keys) = op.key_set() {
                    if !state.budget_exceeded {
                        state.push(buf, &format!(", {}", crate::display_key_set(keys)));
                    }
                }
                if !state.budget_exceeded {
                    state.push(buf, ")");
                }
            }
            OutputTy::AttrSet(attr) => {
                if state.at_depth_limit(depth) {
                    let total =
                        attr.fields.len() + attr.dyn_ty.is_some() as usize + attr.open as usize;
                    state.push(buf, &format!("{{ ... {total} fields ... }}"));
                } else {
                    state.push(buf, "{ ");
                    let max_f = state.config.max_fields;
                    let mut count = 0;
                    let total_fields = attr.fields.len();
                    for (k, &v) in attr.fields.iter() {
                        if state.budget_exceeded {
                            return;
                        }
                        if max_f > 0 && count >= max_f {
                            let remaining = total_fields - count
                                + attr.dyn_ty.is_some() as usize
                                + attr.open as usize;
                            state.push(buf, &format!("... ({remaining} more)"));
                            state.push(buf, " }");
                            return;
                        }
                        if count > 0 {
                            state.push(buf, ", ");
                        }
                        let opt = if attr.is_optional(k) { "?" } else { "" };
                        state.push(buf, &format!("{k}{opt}: "));
                        if !state.budget_exceeded {
                            self.write_truncated(v, buf, state, depth + 1);
                        }
                        if let Some(default) = attr.shown_default(k) {
                            state.push(buf, " = ");
                            if !state.budget_exceeded {
                                self.write_truncated(default, buf, state, depth + 1);
                            }
                        }
                        count += 1;
                    }
                    if let Some(dyn_ty) = attr.dyn_ty {
                        if !state.budget_exceeded {
                            if count > 0 {
                                state.push(buf, ", ");
                            }
                            state.push(buf, "_: ");
                            if !state.budget_exceeded {
                                self.write_truncated(dyn_ty, buf, state, depth + 1);
                            }
                        }
                    }
                    if attr.open && !state.budget_exceeded {
                        if count > 0 || attr.dyn_ty.is_some() {
                            state.push(buf, ", ");
                        }
                        state.push(buf, "...");
                    }
                    if !state.budget_exceeded {
                        state.push(buf, " }");
                    }
                }
            }
            OutputTy::Union(members) => {
                self.write_members_truncated(members, " | ", depth, buf, state, |arena, m| {
                    needs_parens_in_union_member(arena.shown(m))
                });
            }
            OutputTy::Intersection(members) => {
                self.write_members_truncated(members, " & ", depth, buf, state, |arena, m| {
                    needs_parens_in_intersection_member(arena.shown(m))
                });
            }
            OutputTy::Neg(inner) => {
                if needs_parens_in_neg(self.shown(*inner)) {
                    state.push(buf, "~(");
                    if !state.budget_exceeded {
                        self.write_truncated(*inner, buf, state, depth);
                    }
                    if !state.budget_exceeded {
                        state.push(buf, ")");
                    }
                } else {
                    state.push(buf, "~");
                    if !state.budget_exceeded {
                        self.write_truncated(*inner, buf, state, depth);
                    }
                }
            }
        });
    }

    fn write_members_truncated(
        &self,
        members: &[TyRef],
        separator: &str,
        depth: usize,
        buf: &mut String,
        state: &mut TruncState<'_>,
        needs_parens: impl Fn(&TypeArena, TyRef) -> bool,
    ) {
        if state.at_depth_limit(depth) {
            state.push(buf, "...");
            return;
        }
        let max_m = state.config.max_members;
        for (i, &m) in members.iter().enumerate() {
            if state.budget_exceeded {
                return;
            }
            if max_m > 0 && i >= max_m {
                let remaining = members.len() - i;
                state.push(buf, &format!("{separator}... ({remaining} more)"));
                return;
            }
            if i > 0 {
                state.push(buf, separator);
            }
            if needs_parens(self, m) {
                state.push(buf, "(");
                if !state.budget_exceeded {
                    self.write_truncated(m, buf, state, depth + 1);
                }
                if !state.budget_exceeded {
                    state.push(buf, ")");
                }
            } else {
                self.write_truncated(m, buf, state, depth + 1);
            }
        }
    }
}

impl fmt::Debug for TypeArena {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TypeArena({} entries)", self.inner.len())
    }
}

impl Default for TypeArena {
    fn default() -> Self {
        Self::new()
    }
}

impl Index<TyRef> for TypeArena {
    type Output = OutputTy;
    fn index(&self, idx: TyRef) -> &OutputTy {
        &self.inner[idx]
    }
}

// ==============================================================================
// Compact helper (free function to avoid borrow issues)
// ==============================================================================

fn compact_inner(
    source: &TypeArena,
    ty: TyRef,
    target: &mut TypeArena,
    mapping: &mut FxHashMap<TyRef, TyRef>,
) -> TyRef {
    if let Some(&mapped) = mapping.get(&ty) {
        return mapped;
    }
    let node = source[ty].clone();
    // Extern nodes are preserved as-is: re-intern the Extern into the target
    // arena, keeping the Arc reference to the external arena alive.
    if matches!(node, OutputTy::Extern(_)) {
        let new_ref = target.intern(node);
        mapping.insert(ty, new_ref);
        return new_ref;
    }
    let new_node = node.map_children(&mut |child| {
        crate::stack::with_stack(|| compact_inner(source, child, target, mapping))
    });
    let new_ref = target.intern(new_node);
    mapping.insert(ty, new_ref);
    new_ref
}

/// Import a type and its reachable subtree from a source arena into a target arena.
/// Used when canonicalizing Frozen types from imported file arenas.
pub fn import_from_arena(
    target: &mut TypeArena,
    source: &TypeArena,
    ty: TyRef,
    cache: &mut FxHashMap<TyRef, TyRef>,
) -> TyRef {
    if let Some(&cached) = cache.get(&ty) {
        return cached;
    }
    let node = source[ty].clone();
    let new_node = node.map_children(&mut |child| {
        crate::stack::with_stack(|| import_from_arena(target, source, child, cache))
    });
    let result = target.intern(new_node);
    cache.insert(ty, result);
    result
}

/// Like [`import_from_arena`], but for a detached `OutputTy` node whose
/// children reference `source`. Interns the node into `target` after
/// importing its children.
pub fn import_node_from_arena(
    target: &mut TypeArena,
    source: &TypeArena,
    node: OutputTy,
    cache: &mut FxHashMap<TyRef, TyRef>,
) -> TyRef {
    let new_node = node.map_children(&mut |child| import_from_arena(target, source, child, cache));
    target.intern(new_node)
}

// ==============================================================================
// OwnedTy — arena + index bundle for cross-file boundaries
// ==============================================================================

/// A self-contained type: the arena that owns the type nodes + a root index.
/// Used at cross-file boundaries (FileSignature, Frozen, import_types).
/// Cheap to clone (Arc refcount bump + Copy index).
#[derive(Clone)]
pub struct OwnedTy {
    pub arena: Arc<TypeArena>,
    pub root: TyRef,
}

/// Whether free-variable collection descends into `Extern` nodes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ExternVars {
    Include,
    Skip,
}

impl OwnedTy {
    pub fn new(arena: Arc<TypeArena>, root: TyRef) -> Self {
        Self { arena, root }
    }

    /// Access the root OutputTy node.
    pub fn get(&self) -> &OutputTy {
        self.arena.get(self.root)
    }

    /// Create a compacted copy (small arena with only reachable subtree).
    pub fn compact(&self) -> OwnedTy {
        let (new_arena, new_root) = self.arena.compact(self.root);
        OwnedTy {
            arena: Arc::new(new_arena),
            root: new_root,
        }
    }

    /// Display with truncation config.
    pub fn display_truncated(&self, config: &DisplayConfig) -> String {
        self.arena.display_truncated(self.root, config)
    }

    /// Copy with vars renamed `a`, `b`, ... in order of first appearance, so
    /// displays don't expose inference-internal var indices.
    /// An `Extern` root (a frozen import or context arg) is normalized as
    /// the node it stands for.
    pub fn normalized(&self) -> OwnedTy {
        let src = self.through_externs();
        if !src.arena.needs_var_normalization(src.root) {
            return self.clone();
        }

        let mut arena = TypeArena::new();
        let mut cache = FxHashMap::default();
        let local = import_from_arena(&mut arena, &src.arena, src.root, &mut cache);
        let root = arena.normalize_vars(local);
        OwnedTy::new(Arc::new(arena), root)
    }

    /// The node `Extern` roots stand for.
    pub fn through_externs(&self) -> OwnedTy {
        let mut owned = self;
        while let OutputTy::Extern(inner) = owned.get() {
            owned = inner;
        }
        owned.clone()
    }

    /// Points into a [`Signature`]: canonical already, with its own vars.
    fn in_signature(&self) -> bool {
        self.arena.form == ArenaForm::Signature
    }
}

impl fmt::Debug for OwnedTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "OwnedTy({:?})", self.root)
    }
}

/// Identity-based equality: same arena (by Arc pointer) and same root index.
/// This is correct for inference — two Frozen types from the same import with
/// the same root are identical. Cross-arena comparison uses structurally_eq.
impl PartialEq for OwnedTy {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.arena, &other.arena) && self.root == other.root
    }
}

impl Eq for OwnedTy {}

impl std::hash::Hash for OwnedTy {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (Arc::as_ptr(&self.arena) as usize).hash(state);
        self.root.hash(state);
    }
}

impl PartialOrd for OwnedTy {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OwnedTy {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let ptr_a = Arc::as_ptr(&self.arena) as usize;
        let ptr_b = Arc::as_ptr(&other.arena) as usize;
        ptr_a.cmp(&ptr_b).then_with(|| self.root.cmp(&other.root))
    }
}

impl OwnedTy {
    /// Structural cross-arena equality: compares two types from potentially
    /// different arenas by recursively comparing their OutputTy nodes.
    ///
    /// Unlike `PartialEq` (which is identity-based via `Arc::ptr_eq`), this
    /// compares the actual type structure. Two independently-constructed types
    /// with the same shape compare as equal.
    ///
    /// Used for convergence checks in fixpoint iteration and LSP signature
    /// change detection.
    pub fn structurally_eq(&self, other: &Self) -> bool {
        // Fast path: same arena and same root → identical.
        if Arc::ptr_eq(&self.arena, &other.arena) && self.root == other.root {
            return true;
        }
        structurally_eq_inner(
            &self.arena,
            self.root,
            &other.arena,
            other.root,
            ExternEq::Transparent,
            &mut FxHashSet::default(),
        )
    }
}

/// How [`structurally_eq_inner`] compares `Extern`s.
#[derive(Clone, Copy)]
enum ExternEq {
    /// Every `Extern` is the type it points to.
    Transparent,
    /// An `Extern` into a [`Signature`] is a var scope of its own, so it only
    /// equals another such `Extern`.
    Scoped,
}

impl ExternEq {
    fn scopes(self, owned: &OwnedTy) -> bool {
        matches!(self, Self::Scoped) && owned.in_signature()
    }
}

/// Recursive structural equality with cycle detection.
///
/// The `visited` set tracks node pairs already compared to break cycles
/// (e.g. recursive types via Extern). If we encounter a pair we've already
/// seen, we assume equality — any structural difference would have been
/// caught on a different path through the type. Nodes are keyed by arena
/// too: following an `Extern` switches arenas, where bare indices collide.
fn structurally_eq_inner(
    a_arena: &TypeArena,
    a: TyRef,
    b_arena: &TypeArena,
    b: TyRef,
    externs: ExternEq,
    visited: &mut FxHashSet<(NodeKey, NodeKey)>,
) -> bool {
    if !visited.insert((node_key(a_arena, a), node_key(b_arena, b))) {
        return true; // cycle — assume equal
    }
    let a_node = &a_arena[a];
    let b_node = &b_arena[b];
    match (a_node, b_node) {
        (OutputTy::TyVar(x), OutputTy::TyVar(y)) => x == y,
        (OutputTy::Primitive(x), OutputTy::Primitive(y)) => x == y,
        (OutputTy::StrLit(x), OutputTy::StrLit(y)) => x == y,
        (OutputTy::Bottom, OutputTy::Bottom) | (OutputTy::Top, OutputTy::Top) => true,
        (OutputTy::List(a_inner), OutputTy::List(b_inner)) => {
            structurally_eq_inner(a_arena, *a_inner, b_arena, *b_inner, externs, visited)
        }
        (
            OutputTy::Lambda {
                param: ap,
                body: ab,
            },
            OutputTy::Lambda {
                param: bp,
                body: bb,
            },
        ) => {
            structurally_eq_inner(a_arena, *ap, b_arena, *bp, externs, visited)
                && structurally_eq_inner(a_arena, *ab, b_arena, *bb, externs, visited)
        }
        (OutputTy::AttrSet(a_attr), OutputTy::AttrSet(b_attr)) => {
            a_attr.open == b_attr.open
                && a_attr.optional_fields() == b_attr.optional_fields()
                && a_attr.fields.len() == b_attr.fields.len()
                && a_attr.fields.keys().eq(b_attr.fields.keys())
                && a_attr
                    .fields
                    .values()
                    .zip(b_attr.fields.values())
                    .all(|(av, bv)| {
                        structurally_eq_inner(a_arena, *av, b_arena, *bv, externs, visited)
                    })
                && match (a_attr.dyn_ty, b_attr.dyn_ty) {
                    (Some(ad), Some(bd)) => {
                        structurally_eq_inner(a_arena, ad, b_arena, bd, externs, visited)
                    }
                    (None, None) => true,
                    _ => false,
                }
                && a_attr
                    .defaults()
                    .map(|(k, _)| k)
                    .eq(b_attr.defaults().map(|(k, _)| k))
                && a_attr
                    .defaults()
                    .map(|(_, v)| v)
                    .zip(b_attr.defaults().map(|(_, v)| v))
                    .all(|(av, bv)| {
                        structurally_eq_inner(a_arena, *av, b_arena, *bv, externs, visited)
                    })
        }
        (OutputTy::Union(am), OutputTy::Union(bm))
        | (OutputTy::Intersection(am), OutputTy::Intersection(bm)) => {
            am.len() == bm.len()
                && am
                    .iter()
                    .zip(bm.iter())
                    .all(|(a, b)| structurally_eq_inner(a_arena, *a, b_arena, *b, externs, visited))
        }
        (OutputTy::Named(an, ai), OutputTy::Named(bn, bi)) => {
            an == bn && structurally_eq_inner(a_arena, *ai, b_arena, *bi, externs, visited)
        }
        (OutputTy::Neg(ai), OutputTy::Neg(bi)) | (OutputTy::Pred(ai), OutputTy::Pred(bi)) => {
            structurally_eq_inner(a_arena, *ai, b_arena, *bi, externs, visited)
        }
        (
            OutputTy::Map {
                src: a_src,
                mapper: a_mapper,
                mods: a_mods,
            },
            OutputTy::Map {
                src: b_src,
                mapper: b_mapper,
                mods: b_mods,
            },
        ) => {
            a_mods == b_mods
                && structurally_eq_inner(a_arena, *a_src, b_arena, *b_src, externs, visited)
                && structurally_eq_inner(a_arena, *a_mapper, b_arena, *b_mapper, externs, visited)
        }
        (OutputTy::KeyOp(a_op), OutputTy::KeyOp(b_op)) => {
            std::mem::discriminant(a_op) == std::mem::discriminant(b_op)
                && a_op.key_set() == b_op.key_set()
                && a_op
                    .args()
                    .zip(b_op.args())
                    .all(|(a, b)| structurally_eq_inner(a_arena, *a, b_arena, *b, externs, visited))
        }
        (OutputTy::Extern(a_owned), _) if !externs.scopes(a_owned) => {
            structurally_eq_inner(&a_owned.arena, a_owned.root, b_arena, b, externs, visited)
        }
        (_, OutputTy::Extern(b_owned)) if !externs.scopes(b_owned) => {
            structurally_eq_inner(a_arena, a, &b_owned.arena, b_owned.root, externs, visited)
        }
        (OutputTy::Extern(a_owned), OutputTy::Extern(b_owned)) => structurally_eq_inner(
            &a_owned.arena,
            a_owned.root,
            &b_owned.arena,
            b_owned.root,
            externs,
            visited,
        ),
        _ => false,
    }
}

impl fmt::Display for OwnedTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.arena.display(self.root))
    }
}

// ==============================================================================
// Signature — OwnedTy with structural Eq/Hash
// ==============================================================================

/// An [`OwnedTy`] in canonical form, compared by structure instead of
/// identity: `Eq` is [`OwnedTy::structurally_eq`], `Hash` agrees with it.
/// For cache keys and change detection (e.g. salsa backdating), where two
/// independent inferences of the same type must compare equal.
///
/// Inference orders union/intersection members by allocation order, so an
/// edit elsewhere in a file can permute them (and, through first-appearance
/// numbering, rename vars). [`Signature::new`] removes both: set-op members
/// sorted by structure, vars renumbered.
///
/// `Extern`s into other signatures (imports) are kept, not copied, and are
/// var scopes of their own: inference instantiates them fresh at each use.
/// Other `Extern`s are inlined.
#[derive(Clone, Debug)]
pub struct Signature(OwnedTy);

/// Bound on tie-breaking rounds in [`Signature::new`]; ties settle after one
/// round in practice.
const MAX_TIE_ROUNDS: usize = 4;

impl Signature {
    pub fn new(ty: &OwnedTy) -> Self {
        let ty = ty.through_externs();
        if ty.in_signature() {
            return Self(ty);
        }

        let mut current = canonical_round(&ty, SetOpOrder::Shape);

        // Members tied on shape differ only in vars; now that vars are
        // numbered, order those ties too. Renumbering can reorder them again,
        // so repeat until stable.
        // TODO: vars colour refinement cannot tell apart without being
        // interchangeable (rare, regular structures) can still settle
        // differently per input order; fixing that needs canonical labeling.
        for _ in 0..MAX_TIE_ROUNDS {
            let next = canonical_round(&current, SetOpOrder::ShapeThenVars);
            let settled = next.structurally_eq(&current);
            current = next;
            if settled {
                break;
            }
        }

        // Stored for every file in the import closure, and never grown.
        let (mut arena, root) = current.arena.compact(current.root);
        arena.drop_index();
        arena.form = ArenaForm::Signature;
        Self(OwnedTy::new(Arc::new(arena), root))
    }

    pub fn ty(&self) -> &OwnedTy {
        &self.0
    }
}

impl PartialEq for Signature {
    fn eq(&self, other: &Self) -> bool {
        let (a, b) = (&self.0, &other.0);
        if Arc::ptr_eq(&a.arena, &b.arena) && a.root == b.root {
            return true;
        }

        let mut visited = FxHashSet::default();
        structurally_eq_inner(
            &a.arena,
            a.root,
            &b.arena,
            b.root,
            ExternEq::Scoped,
            &mut visited,
        )
    }
}

impl Eq for Signature {}

impl std::hash::Hash for Signature {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let mut memo = FxHashMap::default();
        structural_hash(&self.0.arena, self.0.root, VarHash::ByIndex, &mut memo).hash(state);
    }
}

impl fmt::Display for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Sort key for union/intersection members in [`canonical_pass`].
#[derive(Clone, Copy)]
enum SetOpOrder {
    /// Structure with vars by color; ties keep their input order.
    Shape,
    /// Structure with vars by color, then preorder var indices.
    ShapeThenVars,
}

/// One [`canonical_pass`] into a fresh arena, then first-appearance var
/// numbering.
fn canonical_round(ty: &OwnedTy, order: SetOpOrder) -> OwnedTy {
    let mut arena = TypeArena::new();
    let root = canonical_pass(&ty.arena, ty.root, &mut arena, order);
    let root = renumber_vars(&mut arena, root);
    OwnedTy::new(Arc::new(arena), root)
}

/// Number vars by first appearance from 0. Unlike
/// [`TypeArena::normalize_vars`], vars inside `Extern`s are not counted:
/// kept imports have their own.
fn renumber_vars(arena: &mut TypeArena, root: TyRef) -> TyRef {
    let mut vars = Vec::new();
    first_vars(arena, root, &mut vars, &mut FxHashSet::default());
    if vars.is_empty() {
        return root;
    }

    let subs: Substitutions = vars
        .iter()
        .enumerate()
        .map(|(i, &var)| (var, i as u32))
        .collect();
    arena.normalize_inner_cached(root, &subs, &mut FxHashMap::default())
}

/// Copy `ty` into `target`, inlining non-signature `Extern`s and sorting set-op members
/// by `order`. Duplicate members are dropped (`a | a` is `a`). Children are
/// rebuilt first, so nested set ops are already sorted when their parent's
/// members are keyed.
fn canonical_pass(
    source: &TypeArena,
    ty: TyRef,
    target: &mut TypeArena,
    order: SetOpOrder,
) -> TyRef {
    let mut state = CanonState {
        target,
        order,
        root: (source, ty),
        colors: None,
        copied: FxHashMap::default(),
        shape: FxHashMap::default(),
        var_orders: FxHashMap::default(),
        by_index: FxHashMap::default(),
    };
    state.copy(source, ty)
}

struct CanonState<'a> {
    target: &'a mut TypeArena,
    order: SetOpOrder,
    /// The type being copied, for its colors.
    root: (&'a TypeArena, TyRef),
    /// Copying keeps var indices, so colors from the source apply. Computed
    /// at the first set op: only their members are sorted by color.
    colors: Option<VarColors>,
    copied: FxHashMap<NodeKey, TyRef>,
    shape: FxHashMap<NodeKey, u64>,
    /// Memos over `target`, whose only `Extern`s are into signatures.
    var_orders: FxHashMap<TyRef, Arc<[u32]>>,
    by_index: FxHashMap<NodeKey, u64>,
}

impl CanonState<'_> {
    fn copy(&mut self, source: &TypeArena, ty: TyRef) -> TyRef {
        let key = node_key(source, ty);
        if let Some(&copied) = self.copied.get(&key) {
            return copied;
        }

        let result = match &source[ty] {
            OutputTy::Extern(owned) if owned.in_signature() => {
                self.target.intern(OutputTy::Extern(owned.clone()))
            }
            OutputTy::Extern(owned) => self.copy(&owned.arena, owned.root),
            node => {
                let new_node = node.clone().map_children(&mut |child| {
                    crate::stack::with_stack(|| self.copy(source, child))
                });
                self.intern_sorted(new_node)
            }
        };

        self.copied.insert(key, result);
        result
    }

    fn intern_sorted(&mut self, mut node: OutputTy) -> TyRef {
        let (OutputTy::Union(members) | OutputTy::Intersection(members)) = &mut node else {
            return self.target.intern(node);
        };

        // Var keys cost a walk of the member, so only shape ties pay for them.
        let mut keyed: Vec<(u64, TyRef)> = members
            .iter()
            .map(|&member| (self.shape_key(member), member))
            .collect();
        keyed.sort_by_key(|&(shape, _)| shape);
        if let SetOpOrder::ShapeThenVars = self.order {
            let tied_runs = keyed.chunk_by_mut(|a, b| a.0 == b.0);
            for tied in tied_runs.filter(|run| run.len() > 1) {
                tied.sort_by_cached_key(|&(_, member)| self.var_key(member));
            }
        }

        let mut seen = FxHashSet::default();
        *members = keyed
            .into_iter()
            .map(|(_, member)| member)
            .filter(|member| seen.insert(*member))
            .collect();
        if let [single] = members[..] {
            return single;
        }

        self.target.intern(node)
    }

    /// Structure with vars by color.
    fn shape_key(&mut self, member: TyRef) -> u64 {
        let (source, root) = self.root;
        let colors = self.colors.get_or_insert_with(|| var_colors(source, root));
        structural_hash(
            self.target,
            member,
            VarHash::Colored(colors),
            &mut self.shape,
        )
    }

    /// Tie-break for equal shapes: var order, then a by-index hash for
    /// members whose vars repeat differently (`a -> b -> a` vs `a -> b -> b`).
    fn var_key(&mut self, member: TyRef) -> (Arc<[u32]>, u64) {
        let vars = var_order(self.target, member, &mut self.var_orders);
        let by_index = structural_hash(self.target, member, VarHash::ByIndex, &mut self.by_index);
        (vars, by_index)
    }
}

/// Append `ty`'s vars not yet in `vars`, in first-appearance preorder,
/// skipping `Extern`s. Linear: a revisited node's vars are already in, and
/// hash-consing gives each var one node.
fn first_vars(arena: &TypeArena, ty: TyRef, vars: &mut Vec<u32>, visited: &mut FxHashSet<TyRef>) {
    if !visited.insert(ty) {
        return;
    }

    match &arena[ty] {
        OutputTy::TyVar(var) => vars.push(*var),
        node => node.for_each_child(&mut |child| {
            crate::stack::with_stack(|| first_vars(arena, child, vars, visited));
        }),
    }
}

/// Distinct var indices of `ty` in first-appearance preorder, the order
/// var numbering follows. Memoized per node: exported types share subterms
/// heavily, and walking them as trees is exponential in nesting depth.
/// `Extern`s are leaves: their vars are their own.
fn var_order(arena: &TypeArena, ty: TyRef, memo: &mut FxHashMap<TyRef, Arc<[u32]>>) -> Arc<[u32]> {
    if let Some(order) = memo.get(&ty) {
        return Arc::clone(order);
    }

    let order: Arc<[u32]> = match &arena[ty] {
        OutputTy::TyVar(var) => Arc::from([*var]),
        node => {
            let mut out = Vec::new();
            let mut seen = FxHashSet::default();
            node.for_each_child(&mut |child| {
                let child_order = crate::stack::with_stack(|| var_order(arena, child, memo));
                out.extend(child_order.iter().filter(|var| seen.insert(**var)));
            });
            out.into()
        }
    };

    memo.insert(ty, Arc::clone(&order));
    order
}

/// How [`structural_hash`] treats type variables.
#[derive(Clone, Copy)]
enum VarHash<'a> {
    /// Vars hash by [`var_colors`]: blind to numbering and member order.
    Colored(&'a VarColors),
    /// Vars hash by index, agreeing with `structurally_eq`.
    ByIndex,
}

/// Var index → color, see [`var_colors`].
type VarColors = FxHashMap<u32, u64>;

/// Color each var by colour refinement over the type graph, blind to var
/// numbering and set-op member order. Every node starts with its own label
/// (kind and payload; all vars alike), then repeatedly folds in the colors of
/// its children and parents, each with its edge label (lambda side, field
/// name), until no class splits. So `a` and `b` in `[a] | [b] | (null -> [a])`
/// differ: only `[a]` is a lambda body. Vars it cannot tell apart are left to
/// [`SetOpOrder::ShapeThenVars`].
fn var_colors(arena: &TypeArena, root: TyRef) -> VarColors {
    let graph = ColorGraph::build(arena, root);
    let colors = graph.refine();
    graph
        .vars
        .iter()
        .map(|(&var, &node)| (var, colors[node]))
        .collect()
}

/// The type as a graph for [`var_colors`]: a node per var (by index) and per
/// distinct subterm, set-op members unordered, so `a | b` and `b | a` are one
/// node. Non-signature `Extern`s are transparent; signature ones are leaves.
#[derive(Default)]
struct ColorGraph {
    labels: Vec<u64>,
    /// Children with edge labels.
    children: Vec<Vec<(u64, usize)>>,
    vars: FxHashMap<u32, usize>,
    /// Node ids by label and children, hashed by `graph_node_hash`.
    interned: HashTable<usize>,
    built: FxHashMap<NodeKey, usize>,
}

impl ColorGraph {
    fn build(arena: &TypeArena, root: TyRef) -> Self {
        let mut graph = Self::default();
        graph.node(arena, root);
        graph
    }

    fn node(&mut self, arena: &TypeArena, ty: TyRef) -> usize {
        let key = node_key(arena, ty);
        if let Some(&id) = self.built.get(&key) {
            return id;
        }

        let node = &arena[ty];
        let id = match node {
            OutputTy::Extern(owned) if !owned.in_signature() => self.node(&owned.arena, owned.root),
            OutputTy::TyVar(var) => match self.vars.get(var) {
                Some(&id) => id,
                None => {
                    let id = self.add(node_label(node), Vec::new());
                    self.vars.insert(*var, id);
                    id
                }
            },
            _ => {
                let mut children: Vec<(u64, usize)> = edges(node)
                    .into_iter()
                    .map(|(edge, child)| {
                        (edge, crate::stack::with_stack(|| self.node(arena, child)))
                    })
                    .collect();
                if matches!(node, OutputTy::Union(_) | OutputTy::Intersection(_)) {
                    children.sort_unstable();
                }
                self.intern(node_label(node), children)
            }
        };

        self.built.insert(key, id);
        id
    }

    fn intern(&mut self, label: u64, children: Vec<(u64, usize)>) -> usize {
        let hash = graph_node_hash(label, &children);
        let (labels, nodes) = (&self.labels, &self.children);
        if let Some(&id) = self
            .interned
            .find(hash, |&id| labels[id] == label && nodes[id] == children)
        {
            return id;
        }

        let id = self.add(label, children);
        let (labels, nodes) = (&self.labels, &self.children);
        self.interned
            .insert_unique(hash, id, |&id| graph_node_hash(labels[id], &nodes[id]));
        id
    }

    fn add(&mut self, label: u64, children: Vec<(u64, usize)>) -> usize {
        self.labels.push(label);
        self.children.push(children);
        self.labels.len() - 1
    }

    /// Colour refinement until no class splits, or every var has a class of
    /// its own (only var colors are used). Each round that changes anything
    /// splits a class, so there are at most as many as nodes.
    fn refine(&self) -> Vec<u64> {
        use std::hash::{Hash, Hasher};

        let mut parents: Vec<Vec<(u64, usize)>> = vec![Vec::new(); self.labels.len()];
        for (parent, children) in self.children.iter().enumerate() {
            for &(edge, child) in children {
                parents[child].push((edge, parent));
            }
        }

        let mut colors = self.labels.clone();
        let mut classes = count_classes(&colors);
        let mut seen: Vec<(u64, u64)> = Vec::new();
        for _ in 0..self.labels.len() {
            if self.vars_apart(&colors) {
                break;
            }

            let mut refined = Vec::with_capacity(colors.len());
            for node in 0..colors.len() {
                let mut hasher = rustc_hash::FxHasher::default();
                colors[node].hash(&mut hasher);
                for links in [&self.children[node], &parents[node]] {
                    seen.clear();
                    seen.extend(links.iter().map(|&(edge, n)| (edge, colors[n])));
                    seen.sort_unstable();
                    seen.hash(&mut hasher);
                }
                refined.push(hasher.finish());
            }

            let refined_classes = count_classes(&refined);
            if refined_classes == classes {
                break;
            }
            colors = refined;
            classes = refined_classes;
        }
        colors
    }

    fn vars_apart(&self, colors: &[u64]) -> bool {
        let distinct: FxHashSet<u64> = self.vars.values().map(|&node| colors[node]).collect();
        distinct.len() == self.vars.len()
    }
}

fn graph_node_hash(label: u64, children: &[(u64, usize)]) -> u64 {
    use std::hash::{Hash, Hasher};

    let mut hasher = rustc_hash::FxHasher::default();
    label.hash(&mut hasher);
    children.hash(&mut hasher);
    hasher.finish()
}

fn count_classes(colors: &[u64]) -> usize {
    colors.iter().collect::<FxHashSet<_>>().len()
}

/// A node's kind and payload for [`ColorGraph`], without its children and
/// blind to var indices. Signature `Extern`s (imports) are all alike: hashing
/// their targets would cost a walk of every import per signature.
fn node_label(node: &OutputTy) -> u64 {
    use std::hash::{Hash, Hasher};

    let mut hasher = rustc_hash::FxHasher::default();
    std::mem::discriminant(node).hash(&mut hasher);
    match node {
        OutputTy::Primitive(prim) => prim.hash(&mut hasher),
        OutputTy::StrLit(text) => text.hash(&mut hasher),
        OutputTy::Named(name, _) => name.hash(&mut hasher),
        OutputTy::AttrSet(attr) => {
            attr.open.hash(&mut hasher);
            attr.optional_fields().hash(&mut hasher);
        }
        OutputTy::Map { mods, .. } => mods.hash(&mut hasher),
        OutputTy::KeyOp(op) => {
            op.keyword().hash(&mut hasher);
            op.key_set().hash(&mut hasher);
        }
        _ => {}
    }
    hasher.finish()
}

/// A node's children with edge labels: lambda side, field name, and so on.
/// Set-op members and other single-role children share one label.
fn edges(node: &OutputTy) -> Vec<(u64, TyRef)> {
    use std::hash::{Hash, Hasher};

    let label = |label: &dyn Fn(&mut rustc_hash::FxHasher)| {
        let mut hasher = rustc_hash::FxHasher::default();
        label(&mut hasher);
        hasher.finish()
    };
    let mut edges = Vec::new();
    match node {
        OutputTy::Lambda { param, body }
        | OutputTy::Map {
            src: param,
            mapper: body,
            ..
        } => {
            edges.push((label(&|h| 0u8.hash(h)), *param));
            edges.push((label(&|h| 1u8.hash(h)), *body));
        }
        OutputTy::AttrSet(attr) => {
            for (name, &field) in &attr.fields {
                edges.push((label(&|h| Some(name).hash(h)), field));
            }
            if let Some(dyn_ty) = attr.dyn_ty {
                edges.push((label(&|h| None::<&smol_str::SmolStr>.hash(h)), dyn_ty));
            }
            for (name, &default) in attr.defaults() {
                edges.push((label(&|h| (name, "default").hash(h)), default));
            }
        }
        OutputTy::KeyOp(op) => {
            for (i, &arg) in op.args().enumerate() {
                edges.push((label(&|h| i.hash(h)), arg));
            }
        }
        _ => {
            let unlabeled = label(&|_| {});
            node.for_each_child(&mut |child| edges.push((unlabeled, child)));
        }
    }
    edges
}

/// A node identified across arenas: its arena's address plus its index.
type NodeKey = (usize, TyRef);

fn node_key(arena: &TypeArena, ty: TyRef) -> NodeKey {
    (arena as *const TypeArena as usize, ty)
}

/// Structural hash; with [`VarHash::ByIndex`] it agrees with
/// [`structurally_eq_inner`] under [`ExternEq::Scoped`]. An `Extern` into a
/// signature hashes its tag and its target by index (its vars are its own),
/// other `Extern`s are transparent; everything else hashes its tag, payload
/// and child hashes. Arena graphs are DAGs (children are
/// interned before parents, and `Extern` only points at finished arenas), so
/// memoizing per node bounds the work without needing cycle handling. `memo`
/// must only ever be used with one `vars` mode.
fn structural_hash(
    arena: &TypeArena,
    ty: TyRef,
    vars: VarHash,
    memo: &mut FxHashMap<NodeKey, u64>,
) -> u64 {
    use std::hash::{Hash, Hasher};

    let key = node_key(arena, ty);
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }

    let node = &arena[ty];
    let mut hasher = rustc_hash::FxHasher::default();
    std::mem::discriminant(node).hash(&mut hasher);
    if let OutputTy::Extern(owned) = node {
        let result = if owned.in_signature() {
            structural_hash(&owned.arena, owned.root, VarHash::ByIndex, memo).hash(&mut hasher);
            hasher.finish()
        } else {
            structural_hash(&owned.arena, owned.root, vars, memo)
        };
        memo.insert(key, result);
        return result;
    }

    match node {
        OutputTy::TyVar(var) => match vars {
            VarHash::Colored(colors) => colors.get(var).hash(&mut hasher),
            VarHash::ByIndex => var.hash(&mut hasher),
        },
        OutputTy::Primitive(prim) => prim.hash(&mut hasher),
        OutputTy::StrLit(text) => text.hash(&mut hasher),
        OutputTy::Named(name, _) => name.hash(&mut hasher),
        OutputTy::AttrSet(attr) => {
            attr.open.hash(&mut hasher);
            attr.optional_fields().hash(&mut hasher);
            attr.fields.keys().for_each(|name| name.hash(&mut hasher));
            attr.dyn_ty.is_some().hash(&mut hasher);
            attr.defaults()
                .map(|(k, _)| k)
                .for_each(|name| name.hash(&mut hasher));
        }
        OutputTy::Union(members) | OutputTy::Intersection(members) => {
            members.len().hash(&mut hasher);
        }
        _ => {}
    }

    // Children in `for_each_child` order (attrset fields, dyn_ty, defaults),
    // matching the pairing `structurally_eq_inner` compares.
    let mut children = Vec::new();
    node.for_each_child(&mut |child| children.push(child));
    let mut child_hash =
        |child| crate::stack::with_stack(|| structural_hash(arena, child, vars, memo));
    // Colors are blind to member order, so set-op members hash as a multiset.
    if let (VarHash::Colored(_), OutputTy::Union(_) | OutputTy::Intersection(_)) = (vars, node) {
        let mut member_hashes: Vec<u64> = children.into_iter().map(child_hash).collect();
        member_hashes.sort_unstable();
        member_hashes.hash(&mut hasher);
    } else {
        for child in children {
            child_hash(child).hash(&mut hasher);
        }
    }

    let result = hasher.finish();
    memo.insert(key, result);
    result
}

// Salsa query values must be shareable across threads.
const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<Signature>();
};

// ==============================================================================
// TypeDisplay — Display wrapper that carries arena context
// ==============================================================================

pub struct TypeDisplay<'a> {
    arena: &'a TypeArena,
    ty: TyRef,
}

impl fmt::Display for TypeDisplay<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_ty(self.arena, self.ty, &VarScope::new(0, self.ty), f)
    }
}

/// Variable names for one arena of a display. An `Extern` keeps its own
/// numbering, so its variables are named from one past the highest
/// variable of the type around it: the two never share a name.
struct VarScope {
    base: u32,
    root: TyRef,
    span: OnceCell<u32>,
}

impl VarScope {
    fn new(base: u32, root: TyRef) -> Self {
        Self {
            base,
            root,
            span: OnceCell::new(),
        }
    }

    fn name(&self, var: u32) -> String {
        if var == UNKNOWN_TYVAR {
            return tyvar_name(var);
        }
        tyvar_name(var.saturating_add(self.base))
    }

    /// Where the variable names of an `Extern` inside `arena` start.
    fn extern_base(&self, arena: &TypeArena) -> u32 {
        let span = *self.span.get_or_init(|| arena.var_span(self.root));
        self.base.saturating_add(span)
    }
}

/// A child of the type being displayed, in its display's `VarScope`.
struct ScopedDisplay<'a> {
    arena: &'a TypeArena,
    ty: TyRef,
    vars: &'a VarScope,
}

impl fmt::Display for ScopedDisplay<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_ty(self.arena, self.ty, self.vars, f)
    }
}

fn write_ty(
    arena: &TypeArena,
    ty: TyRef,
    vars: &VarScope,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    let child = |ty| ScopedDisplay { arena, ty, vars };
    crate::stack::with_stack(|| match &arena[ty] {
        OutputTy::Extern(owned) => {
            let inner = VarScope::new(vars.extern_base(arena), owned.root);
            write_ty(&owned.arena, owned.root, &inner, f)
        }
        OutputTy::TyVar(x) => write!(f, "{}", vars.name(*x)),
        OutputTy::Primitive(p) => write!(f, "{p}"),
        OutputTy::StrLit(text) => write!(f, "{}", quote_str_lit(text)),
        OutputTy::List(inner) => {
            write!(f, "[{}]", child(*inner))
        }
        OutputTy::Lambda { param, body } => {
            if needs_parens_in_lambda_param(arena.shown(*param)) {
                write!(f, "({}) -> ", child(*param))?;
            } else {
                write!(f, "{} -> ", child(*param))?;
            }

            let OutputTy::Pred(asserted) = &arena[*body] else {
                return write!(f, "{}", child(*body));
            };
            let subject = arena.pred_subject(*param);
            if needs_parens_in_pred(arena.shown(*asserted)) {
                write!(f, "{subject} is ({})", child(*asserted))
            } else {
                write!(f, "{subject} is {}", child(*asserted))
            }
        }
        // Outside a lambda body a predicate is just a bool.
        OutputTy::Pred(_) => write!(f, "{}", PrimitiveTy::Bool),
        OutputTy::AttrSet(attr) => write_attrset_display(arena, attr, vars, f),
        OutputTy::Union(members) => {
            for (i, &m) in members.iter().enumerate() {
                if i > 0 {
                    write!(f, " | ")?;
                }
                if needs_parens_in_union_member(arena.shown(m)) {
                    write!(f, "({})", child(m))?;
                } else {
                    write!(f, "{}", child(m))?;
                }
            }
            Ok(())
        }
        OutputTy::Intersection(members) => {
            for (i, &m) in members.iter().enumerate() {
                if i > 0 {
                    write!(f, " & ")?;
                }
                if needs_parens_in_intersection_member(arena.shown(m)) {
                    write!(f, "({})", child(m))?;
                } else {
                    write!(f, "{}", child(m))?;
                }
            }
            Ok(())
        }
        OutputTy::Named(name, _) => write!(f, "{name}"),
        OutputTy::Neg(inner) => {
            if needs_parens_in_neg(arena.shown(*inner)) {
                write!(f, "~({})", child(*inner))
            } else {
                write!(f, "~{}", child(*inner))
            }
        }
        OutputTy::Bottom => write!(f, "never"),
        OutputTy::Top => write!(f, "any"),
        OutputTy::Map { src, mapper, mods } => match mods.keyword() {
            Some(keyword) => write!(f, "{keyword}({})", child(*src)),
            None => write!(f, "Map({}, {})", child(*src), child(*mapper)),
        },
        OutputTy::KeyOp(op) => {
            write!(f, "{}(", op.keyword())?;
            for (i, &arg) in op.args().enumerate() {
                if i > 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}", child(arg))?;
            }
            if let Some(keys) = op.key_set() {
                write!(f, ", {}", crate::display_key_set(keys))?;
            }
            write!(f, ")")
        }
    })
}

fn write_attrset_display(
    arena: &TypeArena,
    attr: &AttrSetTy<TyRef>,
    vars: &VarScope,
    f: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    let child = |ty| ScopedDisplay { arena, ty, vars };
    write!(f, "{{ ")?;
    let mut first = true;
    for (k, &v) in attr.fields.iter() {
        if !first {
            write!(f, ", ")?;
        }
        first = false;
        let opt = if attr.is_optional(k) { "?" } else { "" };
        write!(f, "{k}{opt}: {}", child(v))?;
        if let Some(default) = attr.shown_default(k) {
            write!(f, " = {}", child(default))?;
        }
    }
    if let Some(dyn_ty) = attr.dyn_ty {
        if !first {
            write!(f, ", ")?;
        }
        first = false;
        write!(f, "_: {}", child(dyn_ty))?;
    }
    if attr.open {
        if !first {
            write!(f, ", ")?;
        }
        write!(f, "...")?;
    }
    write!(f, " }}")
}

// ==============================================================================
// TruncState — truncation budget tracking
// ==============================================================================

struct TruncState<'a> {
    config: &'a DisplayConfig,
    bytes_written: usize,
    budget_exceeded: bool,
    vars: VarScope,
}

impl TruncState<'_> {
    fn at_depth_limit(&self, depth: usize) -> bool {
        self.config.max_depth > 0 && depth >= self.config.max_depth
    }

    fn push(&mut self, buf: &mut String, s: &str) -> bool {
        if self.budget_exceeded {
            return false;
        }
        let max = self.config.max_chars;
        if max > 0 && self.bytes_written + s.len() > max {
            // Floor the byte budget to a char boundary — slicing mid-codepoint
            // panics.
            let mut remaining = max.saturating_sub(self.bytes_written);
            while remaining > 0 && !s.is_char_boundary(remaining) {
                remaining -= 1;
            }
            if remaining > 0 {
                buf.push_str(&s[..remaining]);
            }
            buf.push_str("...");
            self.bytes_written = max;
            self.budget_exceeded = true;
            return false;
        }
        buf.push_str(s);
        self.bytes_written += s.len();
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arc_ty;

    /// Build a simple OwnedTy from a closure that populates an arena.
    fn make_owned(f: impl FnOnce(&mut TypeArena) -> TyRef) -> OwnedTy {
        let mut arena = TypeArena::new();
        let root = f(&mut arena);
        OwnedTy::new(Arc::new(arena), root)
    }

    fn prim(prim: PrimitiveTy) -> OwnedTy {
        make_owned(|a| a.intern(OutputTy::Primitive(prim)))
    }

    /// Imports follow type nesting, which machine-generated Nix makes deep
    /// (hackage-packages.nix); they must not overflow a small stack.
    #[test]
    fn deep_import_does_not_overflow() {
        const DEPTH: usize = 20_000;
        const SMALL_STACK: usize = 256 * 1024;

        let mut source = TypeArena::new();
        let mut ty = source.intern(OutputTy::Primitive(PrimitiveTy::Int));
        for _ in 0..DEPTH {
            ty = source.intern(OutputTy::List(ty));
        }

        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(move || {
                let mut target = TypeArena::new();
                import_from_arena(&mut target, &source, ty, &mut FxHashMap::default());
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// `int -> Extern(ext)`: both `int` nodes land at index 0, as does `ext`'s
    /// root in its own arena.
    fn int_to_extern(ext: OwnedTy) -> OwnedTy {
        make_owned(|a| {
            let param = a.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let body = a.intern(OutputTy::Extern(ext));
            a.intern(OutputTy::Lambda { param, body })
        })
    }

    #[test]
    fn intern_after_drop_index_dedups() {
        let mut arena = TypeArena::new();
        let int = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
        arena.drop_index();
        assert_eq!(arena.intern(OutputTy::Primitive(PrimitiveTy::Int)), int);
        assert_eq!(arena.len(), 1);
    }

    /// Visited pairs keyed by index alone collide across arenas: comparing
    /// the `Extern` roots revisited `(0, 0)` from the params and assumed equal.
    #[test]
    fn structurally_eq_extern_index_collision() {
        let a = int_to_extern(prim(PrimitiveTy::String));
        let b = int_to_extern(prim(PrimitiveTy::Int));
        assert!(!a.structurally_eq(&b), "{a} vs {b}");
        assert_ne!(Signature::new(&a), Signature::new(&b));
    }

    fn raw_signature(raw: &crate::raw_ty::RawTy) -> Signature {
        let mut arena = TypeArena::new();
        let root = crate::raw_ty::intern_raw(&mut arena, raw);
        Signature::new(&OwnedTy::new(Arc::new(arena), root))
    }

    /// Counterexamples hegel shrank to: member order and duplicates.
    #[test]
    fn signature_ignores_member_order() {
        use crate::raw_ty::RawTy::{List, TyVar, Union};

        let var = |v| Box::new(TyVar(v));
        let pairs = [
            (
                Union(vec![TyVar(1), TyVar(1), TyVar(2)]),
                Union(vec![TyVar(2), TyVar(1), TyVar(1)]),
            ),
            (
                Union(vec![TyVar(1), TyVar(2), List(var(1))]),
                Union(vec![TyVar(2), TyVar(1), List(var(1))]),
            ),
        ];
        for (a, b) in pairs {
            assert_eq!(raw_signature(&a), raw_signature(&b), "{a:?} vs {b:?}");
        }
    }

    #[test]
    fn signature_extern_is_transparent() {
        let direct = prim(PrimitiveTy::Int);
        let wrapped = make_owned(|a| a.intern(OutputTy::Extern(prim(PrimitiveTy::Int))));
        let hash = |sig: &Signature| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(sig, &mut hasher);
            std::hash::Hasher::finish(&hasher)
        };
        let (direct, wrapped) = (Signature::new(&direct), Signature::new(&wrapped));
        assert_eq!(direct, wrapped);
        assert_eq!(hash(&direct), hash(&wrapped));
    }

    /// `a -> a`, with `a` numbered `var`.
    fn identity(var: u32) -> OwnedTy {
        make_owned(|a| {
            let var = a.intern(OutputTy::TyVar(var));
            a.intern(OutputTy::Lambda {
                param: var,
                body: var,
            })
        })
    }

    /// `{ local: <local>, imported: Extern(<imported>) }`.
    fn with_import(local: OwnedTy, imported: &Signature) -> OwnedTy {
        make_owned(|a| {
            let local = a.intern(OutputTy::Extern(local));
            let imported = a.intern(OutputTy::Extern(imported.ty().clone()));
            let fields = [("local".into(), local), ("imported".into(), imported)];
            a.intern(OutputTy::AttrSet(crate::AttrSetTy::from_fields(
                fields.into_iter().collect(),
            )))
        })
    }

    /// Re-exporting an import keeps a reference to its signature instead of a
    /// copy: on nixpkgs, copies were most of the stored signature nodes.
    #[test]
    fn signature_shares_imported_signatures() {
        const FIELDS: usize = 1000;

        let imported = Signature::new(&make_owned(|a| {
            let fields = (0..FIELDS as u32)
                .map(|i| {
                    let var = a.intern(OutputTy::TyVar(i));
                    let field = a.intern(OutputTy::List(var));
                    (format!("field{i}").into(), field)
                })
                .collect();
            a.intern(OutputTy::AttrSet(crate::AttrSetTy::from_fields(fields)))
        }));

        let host = Signature::new(&int_to_extern(imported.ty().clone()));
        assert!(
            host.ty().arena.len() < FIELDS,
            "copied {} nodes",
            host.ty().arena.len()
        );
    }

    /// An imported type's vars are its own: inference instantiates it fresh
    /// at each use, so they never alias the importer's vars.
    #[test]
    fn signature_import_vars_scoped() {
        let imported = Signature::new(&identity(0));
        let collide = Signature::new(&with_import(identity(0), &imported));
        let apart = Signature::new(&with_import(identity(7), &imported));
        assert_eq!(collide, apart);
        assert_eq!(hash_of(&collide), hash_of(&apart));

        // `a -> ∀b. b` is not `a -> a`.
        let scoped = Signature::new(&int_to_extern(Signature::new(&identity(0)).ty().clone()));
        let shared = Signature::new(&make_owned(|a| {
            let int = a.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let var = a.intern(OutputTy::TyVar(0));
            let id = a.intern(OutputTy::Lambda {
                param: var,
                body: var,
            });
            a.intern(OutputTy::Lambda {
                param: int,
                body: id,
            })
        }));
        assert_ne!(scoped, shared);
    }

    fn hash_of(sig: &Signature) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        sig.hash(&mut hasher);
        hasher.finish()
    }

    /// Exported types share subterms heavily (inlined imports). Tie-breaking
    /// walked set-op members as trees, so each level of sharing tripled the
    /// work: this hung for hours instead of finishing instantly.
    #[test]
    fn signature_shared_dag_linear() {
        const DEPTH: usize = 24;

        let sig_ty = make_owned(|a| {
            let (x, y) = (a.intern(OutputTy::TyVar(0)), a.intern(OutputTy::TyVar(1)));
            let mut ty = a.intern(OutputTy::Union(vec![x, y]));
            for _ in 0..DEPTH {
                let lambda = a.intern(OutputTy::Lambda {
                    param: ty,
                    body: ty,
                });
                let list = a.intern(OutputTy::List(ty));
                ty = a.intern(OutputTy::Union(vec![lambda, list]));
            }
            ty
        });

        let sig = Signature::new(&sig_ty);
        assert_eq!(sig, Signature::new(sig.ty()));
    }

    /// Truncation cuts at a byte budget; a multibyte field name straddling the
    /// cut must not panic on a non-char-boundary slice.
    #[test]
    fn truncated_display_multibyte_no_panic() {
        let mut arena = TypeArena::new();
        let int = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
        let fields: std::collections::BTreeMap<smol_str::SmolStr, TyRef> = (0..30)
            .map(|i| (smol_str::SmolStr::from(format!("héllø_wörld_{i}")), int))
            .collect();
        let attrs = arena.intern(OutputTy::AttrSet(crate::AttrSetTy {
            fields,
            extras: Default::default(),
            dyn_ty: None,
            open: false,
        }));

        // Sweep budgets so some cut lands mid-codepoint.
        for max_chars in 1..200 {
            let config = DisplayConfig {
                max_chars,
                ..DisplayConfig::inlay()
            };
            let _ = arena.display_truncated(attrs, &config);
        }
    }

    #[test]
    fn same_primitive_different_arenas() {
        let a = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        let b = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        assert!(!Arc::ptr_eq(&a.arena, &b.arena), "sanity: different arenas");
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn different_primitives() {
        let a = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        let b = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::String)));
        assert!(!a.structurally_eq(&b));
    }

    #[test]
    fn same_arena_fast_path() {
        let a = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        // Same arena and root — identity fast path.
        assert!(a.structurally_eq(&a));
    }

    #[test]
    fn lambda_structural_eq() {
        let a = make_owned(|arena| {
            let p = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let b = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
            arena.intern(OutputTy::Lambda { param: p, body: b })
        });
        let b = make_owned(|arena| {
            let p = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let b = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
            arena.intern(OutputTy::Lambda { param: p, body: b })
        });
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn lambda_different_body() {
        let a = make_owned(|arena| {
            let p = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let b = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
            arena.intern(OutputTy::Lambda { param: p, body: b })
        });
        let b = make_owned(|arena| {
            let p = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let b = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::Lambda { param: p, body: b })
        });
        assert!(!a.structurally_eq(&b));
    }

    #[test]
    fn attrset_structural_eq() {
        let a = make_owned(|arena| arc_ty!(arena, { "x" : Int, "y" : String }));
        let b = make_owned(|arena| arc_ty!(arena, { "x" : Int, "y" : String }));
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn attrset_different_fields() {
        let a = make_owned(|arena| arc_ty!(arena, { "x" : Int }));
        let b = make_owned(|arena| arc_ty!(arena, { "y" : Int }));
        assert!(!a.structurally_eq(&b));
    }

    #[test]
    fn union_structural_eq() {
        let a = make_owned(|arena| {
            let members = vec![arc_ty!(arena, Int), arc_ty!(arena, String)];
            arena.intern(OutputTy::Union(members))
        });
        let b = make_owned(|arena| {
            let members = vec![arc_ty!(arena, Int), arc_ty!(arena, String)];
            arena.intern(OutputTy::Union(members))
        });
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn top_bottom_eq() {
        let a = make_owned(|arena| arena.intern(OutputTy::Top));
        let b = make_owned(|arena| arena.intern(OutputTy::Top));
        assert!(a.structurally_eq(&b));

        let c = make_owned(|arena| arena.intern(OutputTy::Bottom));
        let d = make_owned(|arena| arena.intern(OutputTy::Bottom));
        assert!(c.structurally_eq(&d));
        assert!(!a.structurally_eq(&c));
    }

    #[test]
    fn named_structural_eq() {
        let a = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::Named("Foo".into(), inner))
        });
        let b = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::Named("Foo".into(), inner))
        });
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn named_different_name() {
        let a = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::Named("Foo".into(), inner))
        });
        let b = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::Named("Bar".into(), inner))
        });
        assert!(!a.structurally_eq(&b));
    }

    /// `var -> Pred(asserted)` over the given param.
    fn predicate_over(arena: &mut TypeArena, param: TyRef, asserted: TyRef) -> TyRef {
        let body = arena.intern(OutputTy::Pred(asserted));
        arena.intern(OutputTy::Lambda { param, body })
    }

    #[test]
    fn pred_displays_with_param_var_as_subject() {
        let owned = make_owned(|arena| {
            let param = arena.intern(OutputTy::TyVar(0));
            let string = arena.intern(OutputTy::Primitive(PrimitiveTy::String));
            predicate_over(arena, param, string)
        });

        assert_eq!(owned.to_string(), "a -> a is string");
        assert_eq!(
            owned
                .arena
                .display_truncated(owned.root, &DisplayConfig::cli()),
            "a -> a is string"
        );
    }

    #[test]
    fn pred_displays_anonymous_subject_for_concrete_param() {
        let owned = make_owned(|arena| {
            let param = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let asserted_param = arena.intern(OutputTy::TyVar(0));
            let asserted_body = arena.intern(OutputTy::TyVar(1));
            let asserted = arena.intern(OutputTy::Lambda {
                param: asserted_param,
                body: asserted_body,
            });
            predicate_over(arena, param, asserted)
        });

        assert_eq!(owned.to_string(), "int -> _ is (a -> b)");
    }

    #[test]
    fn pred_outside_lambda_body_displays_as_bool() {
        let owned = make_owned(|arena| {
            let null = arena.intern(OutputTy::Primitive(PrimitiveTy::Null));
            let pred = arena.intern(OutputTy::Pred(null));
            arena.intern(OutputTy::List(pred))
        });

        assert_eq!(owned.to_string(), "[bool]");
    }

    #[test]
    fn neg_structural_eq() {
        let a = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Null));
            arena.intern(OutputTy::Neg(inner))
        });
        let b = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Null));
            arena.intern(OutputTy::Neg(inner))
        });
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn list_structural_eq() {
        let a = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::List(inner))
        });
        let b = make_owned(|arena| {
            let inner = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
            arena.intern(OutputTy::List(inner))
        });
        assert!(a.structurally_eq(&b));
    }

    #[test]
    fn tyvar_structural_eq() {
        let a = make_owned(|arena| arena.intern(OutputTy::TyVar(0)));
        let b = make_owned(|arena| arena.intern(OutputTy::TyVar(0)));
        assert!(a.structurally_eq(&b));

        let c = make_owned(|arena| arena.intern(OutputTy::TyVar(1)));
        assert!(!a.structurally_eq(&c));
    }

    #[test]
    fn extern_unwraps_transparently() {
        // Build an inner OwnedTy, then wrap it in Extern in another arena.
        // Structural eq should see through the Extern wrapper.
        let inner = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        let wrapped = make_owned(|arena| arena.intern(OutputTy::Extern(inner.clone())));
        let plain = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        assert!(wrapped.structurally_eq(&plain));
        assert!(plain.structurally_eq(&wrapped));
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::hegel_gen::{raw_tys, shuffle_set_ops};
    use crate::raw_ty::intern_raw;

    const DEPTH: u32 = 4;

    fn interned(tc: &hegel::TestCase) -> (TypeArena, TyRef) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, &raw);
        (arena, root)
    }

    /// Check the set-op normal form: flat, sorted, deduplicated, no singletons.
    fn assert_set_op_normal_form(arena: &TypeArena, ty: TyRef) {
        let node = &arena[ty];
        if let OutputTy::Union(members) | OutputTy::Intersection(members) = node {
            let is_union = matches!(node, OutputTy::Union(_));
            assert!(
                members.len() >= 2,
                "singleton set op: {}",
                arena.display(ty)
            );
            for pair in members.windows(2) {
                assert!(
                    arena[pair[0]] < arena[pair[1]],
                    "unsorted or duplicate members in {}",
                    arena.display(ty)
                );
            }
            for m in members {
                let nested = match &arena[*m] {
                    OutputTy::Union(_) => is_union,
                    OutputTy::Intersection(_) => !is_union,
                    _ => false,
                };
                assert!(!nested, "nested same-kind set op in {}", arena.display(ty));
            }
        }
        let mut children = Vec::new();
        node.map_children(&mut |c| {
            children.push(c);
            c
        });
        for child in children {
            assert_set_op_normal_form(arena, child);
        }
    }

    #[hegel::test]
    fn normalize_set_ops_idempotent(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let once = arena.normalize_set_ops(ty);
        let twice = arena.normalize_set_ops(once);
        assert_eq!(once, twice);
    }

    #[hegel::test]
    fn normalize_set_ops_is_normal_form(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let result = arena.normalize_set_ops(ty);
        assert_set_op_normal_form(&arena, result);
    }

    /// Member order in the source type must not affect the normalized result.
    #[hegel::test]
    fn normalize_set_ops_permutation_invariant(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut shuffled = raw.clone();
        shuffle_set_ops(&tc, &mut shuffled);

        let mut arena = TypeArena::new();
        let a = intern_raw(&mut arena, &raw);
        let b = intern_raw(&mut arena, &shuffled);
        let a = arena.normalize_set_ops(a);
        let b = arena.normalize_set_ops(b);
        assert_eq!(a, b, "{} vs {}", arena.display(a), arena.display(b));
    }

    #[hegel::test]
    fn normalize_vars_idempotent(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let once = arena.normalize_vars(ty);
        let twice = arena.normalize_vars(once);
        assert_eq!(once, twice);
    }

    #[hegel::test]
    fn normalize_vars_numbers_from_zero(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let result = arena.normalize_vars(ty);
        let vars = arena.free_type_vars(result);
        let expected: Vec<u32> = (0..vars.len() as u32).collect();
        assert_eq!(vars, expected);
    }

    /// An `Extern`'s variables live in its own arena: they must not shift the
    /// numbering of the local variables next to it.
    #[hegel::test]
    fn normalize_vars_ignores_extern_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH));
        let external = tc.draw(raw_tys(DEPTH));

        let mut ext_arena = TypeArena::new();
        let ext_root = intern_raw(&mut ext_arena, &external);
        let ext_root = ext_arena.normalize_vars(ext_root);
        let ext = OwnedTy::new(Arc::new(ext_arena), ext_root);

        let mut alone = TypeArena::new();
        let expected = intern_raw(&mut alone, &local);
        let expected = alone.normalize_vars(expected);

        let mut arena = TypeArena::new();
        let param = arena.intern(OutputTy::Extern(ext));
        let body = intern_raw(&mut arena, &local);
        let root = arena.intern(OutputTy::Lambda { param, body });
        let root = arena.normalize_vars(root);
        let OutputTy::Lambda { body, .. } = arena[root] else {
            panic!("normalize_vars changed the root's shape");
        };

        assert_eq!(
            arena.display(body).to_string(),
            alone.display(expected).to_string()
        );
    }

    /// An `Extern`'s variables display after the local ones, as if it were
    /// inlined with its variables shifted: the names never overlap.
    #[hegel::test]
    fn display_names_extern_vars_after_local_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH)).normalize_vars();
        let external = tc.draw(raw_tys(DEPTH)).normalize_vars();

        let mut ext_arena = TypeArena::new();
        let ext_root = intern_raw(&mut ext_arena, &external);
        let ext = OwnedTy::new(Arc::new(ext_arena), ext_root);

        let mut arena = TypeArena::new();
        let param = arena.intern(OutputTy::Extern(ext));
        let body = intern_raw(&mut arena, &local);
        let root = arena.intern(OutputTy::Lambda { param, body });

        let local_vars = local.free_type_vars().len();
        let shifted = match local_vars {
            0 => external.clone(),
            n => external.offset_free_vars(&mut (n - 1)),
        };
        let mut inlined = TypeArena::new();
        let param = intern_raw(&mut inlined, &shifted);
        let body = intern_raw(&mut inlined, &local);
        let expected = inlined.intern(OutputTy::Lambda { param, body });

        // Non-zero limits take the truncating renderer; these never truncate.
        let unlimited = DisplayConfig {
            max_fields: usize::MAX,
            max_members: usize::MAX,
            max_depth: usize::MAX,
            max_chars: usize::MAX,
        };
        assert_eq!(
            arena.display(root).to_string(),
            inlined.display(expected).to_string()
        );
        assert_eq!(
            arena.display_truncated(root, &unlimited),
            inlined.display_truncated(expected, &unlimited)
        );
    }

    /// Renaming variables in the raw tree (injectively) must not change the
    /// normalized form.
    #[hegel::test]
    fn normalize_vars_alpha_invariant(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let offset = tc.draw(hegel::generators::integers::<u32>().max_value(1000));
        let mut num = offset as usize;
        let renamed = raw.offset_free_vars(&mut num);

        let mut arena = TypeArena::new();
        let a = intern_raw(&mut arena, &raw);
        let b = intern_raw(&mut arena, &renamed);
        let a = arena.normalize_vars(a);
        let b = arena.normalize_vars(b);
        assert_eq!(a, b, "{} vs {}", arena.display(a), arena.display(b));
    }

    #[hegel::test]
    fn compact_preserves_structure(tc: hegel::TestCase) {
        let (arena, ty) = interned(&tc);
        let (small, root) = arena.compact(ty);
        assert!(small.len() <= arena.len());
        let before = OwnedTy::new(Arc::new(arena), ty);
        let after = OwnedTy::new(Arc::new(small), root);
        assert!(before.structurally_eq(&after));
    }

    fn owned(raw: &crate::raw_ty::RawTy) -> OwnedTy {
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, raw);
        OwnedTy::new(Arc::new(arena), root)
    }

    fn signature(tc: &hegel::TestCase) -> Signature {
        Signature::new(&owned(&tc.draw(raw_tys(DEPTH))))
    }

    fn hash_of(sig: &Signature) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        sig.hash(&mut hasher);
        hasher.finish()
    }

    fn assert_same(a: &Signature, b: &Signature) {
        assert_eq!(a, b, "{a} vs {b}");
        assert_eq!(hash_of(a), hash_of(b), "{a} vs {b}");
    }

    /// `structurally_eq` across distinct arenas (the identity fast path off).
    #[hegel::test]
    fn structurally_eq_reflexive(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        assert!(owned(&raw).structurally_eq(&owned(&raw)));
    }

    #[hegel::test]
    fn signature_reflexive(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        assert_same(&Signature::new(&owned(&raw)), &Signature::new(&owned(&raw)));
    }

    #[hegel::test]
    fn signature_symmetric(tc: hegel::TestCase) {
        let a = signature(&tc);
        let b = signature(&tc);
        assert_eq!(a == b, b == a, "{a} vs {b}");
    }

    #[hegel::test]
    fn signature_eq_implies_equal_hash(tc: hegel::TestCase) {
        let a = signature(&tc);
        let b = signature(&tc);
        if a == b {
            assert_eq!(hash_of(&a), hash_of(&b), "{a} vs {b}");
        }
    }

    #[hegel::test]
    fn signature_new_idempotent(tc: hegel::TestCase) {
        let sig = signature(&tc);
        assert_same(&Signature::new(sig.ty()), &sig);
    }

    /// Hiding the type behind `Extern` changes neither equality nor hash.
    #[hegel::test]
    fn signature_extern_transparent(tc: hegel::TestCase) {
        let inner = owned(&tc.draw(raw_tys(DEPTH)));
        let mut arena = TypeArena::new();
        let root = arena.intern(OutputTy::Extern(inner.clone()));
        let wrapped = OwnedTy::new(Arc::new(arena), root);
        assert_same(&Signature::new(&inner), &Signature::new(&wrapped));
    }

    #[hegel::test]
    fn signature_compact_eq(tc: hegel::TestCase) {
        let ty = owned(&tc.draw(raw_tys(DEPTH)));
        assert_same(&Signature::new(&ty), &Signature::new(&ty.compact()));
    }

    /// Inference orders set-op members by allocation; that must not leak.
    #[hegel::test]
    fn signature_permutation_invariant(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut shuffled = raw.clone();
        shuffle_set_ops(&tc, &mut shuffled);
        assert_same(
            &Signature::new(&owned(&raw)),
            &Signature::new(&owned(&shuffled)),
        );
    }

    use crate::raw_ty::RawTy;

    /// Each pair is one type with its set-op members in two orders.
    fn assert_order_invariant(a: RawTy, b: RawTy) {
        assert_same(&Signature::new(&owned(&a)), &Signature::new(&owned(&b)));
    }

    fn var(n: u32) -> RawTy {
        RawTy::TyVar(n)
    }

    fn prim(p: PrimitiveTy) -> RawTy {
        RawTy::Primitive(p)
    }

    fn lambda(param: RawTy, body: RawTy) -> RawTy {
        RawTy::Lambda {
            param: Box::new(param),
            body: Box::new(body),
        }
    }

    fn list(inner: RawTy) -> RawTy {
        RawTy::List(Box::new(inner))
    }

    /// `(null -> a) | (bool -> b) | null | (null | a | b)`: `a` and `b`
    /// occur in the same kinds of places; only the lambdas around them tell
    /// them apart.
    #[test]
    fn signature_orders_vars_told_apart_by_their_context() {
        let null = || prim(PrimitiveTy::Null);
        let ty = |inner: [RawTy; 3]| {
            RawTy::Union(vec![
                lambda(null(), var(1)),
                lambda(prim(PrimitiveTy::Bool), var(2)),
                null(),
                RawTy::Union(inner.to_vec()),
            ])
        };
        assert_order_invariant(ty([null(), var(1), var(2)]), ty([var(2), var(1), null()]));
    }

    /// `([x] | [y]) -> x -> y -> z`: `x` and `y` differ only by which
    /// curried param they are.
    #[test]
    fn signature_orders_tied_members_by_later_use() {
        let ty = |swap: bool| {
            let mut members = vec![list(var(1)), list(var(2))];
            if swap {
                members.reverse();
            }
            lambda(
                RawTy::Union(members),
                lambda(var(1), lambda(var(2), var(3))),
            )
        };
        assert_order_invariant(ty(false), ty(true));
    }

    /// `[a] | [b] | (null -> [a])`: only `[a]` is also a lambda body, two
    /// levels above `a`.
    #[test]
    fn signature_orders_vars_told_apart_by_distant_context() {
        let ty = |swap: bool| {
            let (first, second) = if swap { (2, 1) } else { (1, 2) };
            RawTy::Union(vec![
                list(var(first)),
                list(var(second)),
                lambda(prim(PrimitiveTy::Null), list(var(1))),
            ])
        };
        assert_order_invariant(ty(false), ty(true));
    }

    /// `{ x: a | b, y: [a] } | [b]`: `a | b` ties `a` and `b`; their lists
    /// sit in different places.
    #[test]
    fn signature_orders_vars_told_apart_by_their_lists() {
        let ty = |swap: bool| {
            let members = if swap {
                vec![var(2), var(1)]
            } else {
                vec![var(1), var(2)]
            };
            let fields = [("x", RawTy::Union(members)), ("y", list(var(1)))]
                .into_iter()
                .map(|(name, ty)| (name.into(), ty))
                .collect();
            RawTy::Union(vec![RawTy::AttrSet(fields), list(var(2))])
        };
        assert_order_invariant(ty(false), ty(true));
    }

    /// Nested intersections whose members tie `a` and `b`.
    #[test]
    fn signature_orders_nested_set_op_members() {
        let null = || prim(PrimitiveTy::Null);
        assert_order_invariant(
            RawTy::Intersection(vec![
                RawTy::Intersection(vec![var(1), null(), prim(PrimitiveTy::Bool), var(2)]),
                var(1),
                RawTy::Intersection(vec![null(), var(2)]),
            ]),
            RawTy::Intersection(vec![
                RawTy::Intersection(vec![null(), var(2)]),
                var(1),
                RawTy::Intersection(vec![var(2), prim(PrimitiveTy::Bool), null(), var(1)]),
            ]),
        );
    }

    #[hegel::test]
    fn signature_alpha_invariant(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let offset = tc.draw(hegel::generators::integers::<u32>().max_value(1000));
        let mut num = offset as usize;
        let renamed = raw.offset_free_vars(&mut num);
        assert_same(
            &Signature::new(&owned(&raw)),
            &Signature::new(&owned(&renamed)),
        );
    }

    /// `local | Extern(imported)`: the union sorts a shared import against
    /// local members.
    fn union_with_import(local: &crate::raw_ty::RawTy, imported: &Signature) -> OwnedTy {
        let mut arena = TypeArena::new();
        let local = intern_raw(&mut arena, local);
        let imported = arena.intern(OutputTy::Extern(imported.ty().clone()));
        let root = arena.intern(OutputTy::Union(vec![local, imported]));
        OwnedTy::new(Arc::new(arena), root)
    }

    /// Renaming the importer's vars can't collide with or reorder the
    /// import's, which live in their own scope.
    #[hegel::test]
    fn signature_import_alpha_invariant(tc: hegel::TestCase) {
        let imported = signature(&tc);
        let raw = tc.draw(raw_tys(DEPTH));
        let offset = tc.draw(hegel::generators::integers::<u32>().max_value(1000));
        let mut num = offset as usize;
        let renamed = raw.offset_free_vars(&mut num);
        assert_same(
            &Signature::new(&union_with_import(&raw, &imported)),
            &Signature::new(&union_with_import(&renamed, &imported)),
        );
    }

    #[hegel::test]
    fn signature_import_permutation_invariant(tc: hegel::TestCase) {
        let imported = signature(&tc);
        let raw = tc.draw(raw_tys(DEPTH));
        let mut shuffled = raw.clone();
        shuffle_set_ops(&tc, &mut shuffled);
        assert_same(
            &Signature::new(&union_with_import(&raw, &imported)),
            &Signature::new(&union_with_import(&shuffled, &imported)),
        );
    }

    #[hegel::test]
    fn signature_import_idempotent(tc: hegel::TestCase) {
        let imported = signature(&tc);
        let sig = Signature::new(&union_with_import(&tc.draw(raw_tys(DEPTH)), &imported));
        assert_same(&Signature::new(sig.ty()), &sig);
    }

    #[hegel::test]
    fn intern_is_hash_consed(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut arena = TypeArena::new();
        let a = intern_raw(&mut arena, &raw);
        let len = arena.len();
        let b = intern_raw(&mut arena, &raw);
        assert_eq!(a, b);
        assert_eq!(arena.len(), len, "re-interning allocated new nodes");
    }
}
