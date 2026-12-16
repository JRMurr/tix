// ==============================================================================
// TypeArena — arena-interned OutputTy storage with hash-consing
// ==============================================================================
//
// Replaces Arc<OutputTy>-based TyRef with arena-indexed TyRef (4-byte Idx).
// Each unique OutputTy is stored once; structurally identical types share the
// same index. This eliminates per-node allocation overhead, enables O(1)
// equality via index comparison, and improves cache locality.

use std::fmt;
use std::ops::{ControlFlow, Index};
use std::sync::Arc;

use crate::arc_ty::{DisplayConfig, UNKNOWN_TYVAR};
use crate::{AttrSetTy, OutputTy, SchemeRef, Substitutions, OWN_SLOT};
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
}

/// Where a var occurs under a node: positively, negatively or both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Occurs {
    pub positive: bool,
    pub negative: bool,
}

fn node_hash(node: &OutputTy) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(node)
}

impl TypeArena {
    pub fn new() -> Self {
        Self {
            inner: Arena::new(),
            index: HashTable::new(),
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

    /// Render the type with truncation limits applied.
    pub fn display_truncated(&self, ty: TyRef, config: &DisplayConfig) -> String {
        crate::display::Writer::render(self, ty, config)
    }

    // ==========================================================================
    // Traversal / query methods (moved from impl OutputTy)
    // ==========================================================================

    /// Returns true if this type or any child contains a TyVar.
    pub fn has_type_vars(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::TyVar(_)))
    }

    /// Normalize all ty vars to start from 0 instead of the original indices.
    /// `Import` nodes keep their own (already normalized) numbering.
    pub fn normalize_vars(&mut self, ty: TyRef) -> TyRef {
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
        if matches!(self[ty], OutputTy::TyVar(_)) {
            return true;
        }
        !self.local_free_type_vars(ty).is_empty()
    }

    /// Like `normalize_vars`, but displays `?` when the entire type is a bare
    /// type variable (meaning "unconstrained / unknown").
    pub fn normalize_replacing_unknown(&mut self, ty: TyRef) -> TyRef {
        if matches!(self[ty], OutputTy::TyVar(_)) {
            return self.intern(OutputTy::TyVar(UNKNOWN_TYVAR));
        }
        self.normalize_vars(ty)
    }

    /// Collect free type variables in order of first appearance, deduplicated.
    pub fn free_type_vars(&self, ty: TyRef) -> Vec<u32> {
        self.free_type_vars_with(ty, ImportVars::Include)
    }

    /// Like `free_type_vars`, but without the variables of `Import` nodes:
    /// those are numbered in their own arena.
    pub(crate) fn local_free_type_vars(&self, ty: TyRef) -> Vec<u32> {
        self.free_type_vars_with(ty, ImportVars::Skip)
    }

    fn free_type_vars_with(&self, ty: TyRef, imports: ImportVars) -> Vec<u32> {
        let mut result = Vec::new();
        let mut seen = FxHashSet::default();
        let mut visited = FxHashSet::default();
        self.collect_free_type_vars(ty, imports, &mut result, &mut seen, &mut visited);
        result
    }

    fn collect_free_type_vars(
        &self,
        ty: TyRef,
        imports: ImportVars,
        result: &mut Vec<u32>,
        seen: &mut FxHashSet<u32>,
        visited: &mut FxHashSet<TyRef>,
    ) {
        if let (OutputTy::Import(target, _), ImportVars::Include) = (&self[ty], imports) {
            for v in target.arena().free_type_vars(target.node) {
                if seen.insert(v) {
                    result.push(v);
                }
            }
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
                    self.collect_free_type_vars(child, imports, result, seen, visited);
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
                ImportVars::Include,
                &mut result,
                &mut seen,
                &mut visited,
            );
        }
        if let Some(dyn_ty) = attr.dyn_ty {
            self.collect_free_type_vars(
                dyn_ty,
                ImportVars::Include,
                &mut result,
                &mut seen,
                &mut visited,
            );
        }
        for &v in attr.defaults().map(|(_, v)| v) {
            self.collect_free_type_vars(
                v,
                ImportVars::Include,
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
    pub fn contains_neg(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Neg(_)))
    }

    /// Returns true if this type is or contains Top or Bottom.
    pub fn contains_top_or_bottom(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Top | OutputTy::Bottom))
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
            | OutputTy::Rec(_)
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
            OutputTy::Import(..) => ty,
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
            // An `Import` may have Named at its root — but unwrapping
            // would cross arena boundaries. Return as-is; callers that need
            // to inspect the structure should match on Import explicitly.
            _ => ty,
        }
    }

    /// Recursively flatten, deduplicate, and sort Union/Intersection members
    /// for order-insensitive comparison.
    pub fn normalize_set_ops(&mut self, ty: TyRef) -> TyRef {
        if matches!(self[ty], OutputTy::Import(..)) {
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
            | OutputTy::Rec(_)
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
    /// The vars a `Map` mapper (`k -> a -> T`) binds: its params.
    pub(crate) fn mapper_params(&self, mapper: TyRef) -> impl Iterator<Item = u32> + '_ {
        let key = match self[mapper] {
            OutputTy::Lambda { param, body } => Some((param, body)),
            _ => None,
        };
        let field = key.and_then(|(_, body)| match self[body] {
            OutputTy::Lambda { param, .. } => Some(param),
            _ => None,
        });
        [key.map(|(param, _)| param), field]
            .into_iter()
            .flatten()
            .filter_map(|param| match self[param] {
                OutputTy::TyVar(var) => Some(var),
                _ => None,
            })
    }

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
        if let OutputTy::Import(target, _) = node {
            if target.arena().any_node_matches(target.node, pred) {
                return true;
            }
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
    // An Import keeps the Arc to its scheme.
    let node = source[ty].clone();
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

/// Whether free-variable collection descends into `Import` nodes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ImportVars {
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
    /// An `Import` root (a frozen import or context arg) is normalized as
    /// the node it stands for.
    pub fn normalized(&self) -> OwnedTy {
        let src = self.through_imports();
        if !src.arena.needs_var_normalization(src.root) {
            return src;
        }

        let mut arena = TypeArena::new();
        let mut cache = FxHashMap::default();
        let local = import_from_arena(&mut arena, &src.arena, src.root, &mut cache);
        let root = arena.normalize_vars(local);
        OwnedTy::new(Arc::new(arena), root)
    }

    /// The node an `Import` root stands for.
    pub fn through_imports(&self) -> OwnedTy {
        match self.get() {
            OutputTy::Import(target, _) => target.through_imports().owned(),
            _ => self.clone(),
        }
    }

    /// A copy with every `Import` occurrence copied in, its vars renamed
    /// apart, as displayed.
    pub fn inline_imports(&self) -> OwnedTy {
        let vars = self.arena.local_free_type_vars(self.root);
        let mut inliner = Inliner {
            target: TypeArena::new(),
            scopes: 0,
            slots: FxHashMap::default(),
            vars: FxHashMap::default(),
            done: FxHashMap::default(),
            import_free: FxHashMap::default(),
            next_var: vars.into_iter().max().map_or(0, |max| max + 1),
        };
        let root = inliner.copy(&self.arena, 0, self.root);
        OwnedTy::new(Arc::new(inliner.target), root)
    }
}

/// Copies imports into one arena: each `Import` occurrence is a var scope,
/// shared by the `Import`s of its slot.
struct Inliner {
    target: TypeArena,
    /// Scopes handed out so far; 0 is the root's.
    scopes: u32,
    /// Scopes by enclosing scope and slot.
    slots: FxHashMap<(u32, u32), u32>,
    /// Copies by scope and node.
    done: FxHashMap<(u32, TyRef), TyRef>,
    /// New ids of imported vars by scope.
    vars: FxHashMap<(u32, u32), u32>,
    /// Whether a node has no `Import` under it, by arena and node.
    import_free: FxHashMap<NodeKey, bool>,
    next_var: u32,
}

impl Inliner {
    /// Memoized only without `Import`s under it: each occurrence of one is
    /// its own scope, so shared nodes holding one are copied per occurrence.
    fn copy(&mut self, arena: &TypeArena, scope: u32, ty: TyRef) -> TyRef {
        if let Some(&done) = self.done.get(&(scope, ty)) {
            return done;
        }
        let copy = crate::stack::with_stack(|| self.copy_node(arena, scope, ty));
        if self.import_free(arena, ty) {
            self.done.insert((scope, ty), copy);
        }
        copy
    }

    fn scope(&mut self, parent: u32, slot: u32) -> u32 {
        let fresh = self.scopes + 1;
        if slot != OWN_SLOT {
            if let Some(&scope) = self.slots.get(&(parent, slot)) {
                return scope;
            }
            self.slots.insert((parent, slot), fresh);
        }
        self.scopes = fresh;
        fresh
    }

    fn import_free(&mut self, arena: &TypeArena, ty: TyRef) -> bool {
        let key = node_key(arena, ty);
        if let Some(&done) = self.import_free.get(&key) {
            return done;
        }
        let free = match &arena[ty] {
            OutputTy::Import(..) => false,
            node => {
                let mut children = Vec::new();
                node.for_each_child(&mut |child| children.push(child));
                children
                    .into_iter()
                    .all(|child| crate::stack::with_stack(|| self.import_free(arena, child)))
            }
        };
        self.import_free.insert(key, free);
        free
    }

    fn copy_node(&mut self, arena: &TypeArena, scope: u32, ty: TyRef) -> TyRef {
        match &arena[ty] {
            OutputTy::Import(target, slot) => {
                let inner = self.scope(scope, *slot);
                self.copy(target.arena(), inner, target.node)
            }
            OutputTy::TyVar(var) if scope != 0 => {
                let next = &mut self.next_var;
                let var = *self.vars.entry((scope, *var)).or_insert_with(|| {
                    *next += 1;
                    *next - 1
                });
                self.target.intern(OutputTy::TyVar(var))
            }
            node => {
                let node = node.map_children(&mut |child| self.copy(arena, scope, child));
                self.target.intern(node)
            }
        }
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
            &mut FxHashSet::default(),
        )
    }
}

/// A node identified across arenas: its arena's address plus its index.
pub(crate) type NodeKey = (usize, TyRef);

pub(crate) fn node_key(arena: &TypeArena, ty: TyRef) -> NodeKey {
    (arena as *const TypeArena as usize, ty)
}

/// Whether an `Import` is a var scope of its own in a
/// [`Scheme`](crate::Scheme), not the type it points to: it shares vars, or
/// points into another file's scheme.
pub(crate) fn scopes_in_scheme(target: &SchemeRef, slot: u32) -> bool {
    slot != OWN_SLOT || target.scheme.is_canonical()
}

/// Recursive structural equality with cycle detection.
///
/// The `visited` set tracks node pairs already compared to break cycles
/// (e.g. recursive types via Import). If we encounter a pair we've already
/// seen, we assume equality — any structural difference would have been
/// caught on a different path through the type. Nodes are keyed by arena
/// too: following an `Import` switches arenas, where bare indices collide.
pub(crate) fn structurally_eq_inner(
    a_arena: &TypeArena,
    a: TyRef,
    b_arena: &TypeArena,
    b: TyRef,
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
        (OutputTy::StrLit(x), OutputTy::StrLit(y)) | (OutputTy::Rec(x), OutputTy::Rec(y)) => x == y,
        (OutputTy::Bottom, OutputTy::Bottom) | (OutputTy::Top, OutputTy::Top) => true,
        (OutputTy::List(a_inner), OutputTy::List(b_inner)) => {
            structurally_eq_inner(a_arena, *a_inner, b_arena, *b_inner, visited)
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
            structurally_eq_inner(a_arena, *ap, b_arena, *bp, visited)
                && structurally_eq_inner(a_arena, *ab, b_arena, *bb, visited)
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
                    .all(|(av, bv)| structurally_eq_inner(a_arena, *av, b_arena, *bv, visited))
                && match (a_attr.dyn_ty, b_attr.dyn_ty) {
                    (Some(ad), Some(bd)) => {
                        structurally_eq_inner(a_arena, ad, b_arena, bd, visited)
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
                    .all(|(av, bv)| structurally_eq_inner(a_arena, *av, b_arena, *bv, visited))
        }
        (OutputTy::Union(am), OutputTy::Union(bm))
        | (OutputTy::Intersection(am), OutputTy::Intersection(bm)) => {
            am.len() == bm.len()
                && am
                    .iter()
                    .zip(bm.iter())
                    .all(|(a, b)| structurally_eq_inner(a_arena, *a, b_arena, *b, visited))
        }
        (OutputTy::Named(an, ai), OutputTy::Named(bn, bi)) => {
            an == bn && structurally_eq_inner(a_arena, *ai, b_arena, *bi, visited)
        }
        (OutputTy::Neg(ai), OutputTy::Neg(bi)) | (OutputTy::Pred(ai), OutputTy::Pred(bi)) => {
            structurally_eq_inner(a_arena, *ai, b_arena, *bi, visited)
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
                && structurally_eq_inner(a_arena, *a_src, b_arena, *b_src, visited)
                && structurally_eq_inner(a_arena, *a_mapper, b_arena, *b_mapper, visited)
        }
        (OutputTy::KeyOp(a_op), OutputTy::KeyOp(b_op)) => {
            std::mem::discriminant(a_op) == std::mem::discriminant(b_op)
                && a_op.key_set() == b_op.key_set()
                && a_op
                    .args()
                    .zip(b_op.args())
                    .all(|(a, b)| structurally_eq_inner(a_arena, *a, b_arena, *b, visited))
        }
        (OutputTy::Import(a_target, OWN_SLOT), _) => {
            structurally_eq_inner(a_target.arena(), a_target.node, b_arena, b, visited)
        }
        (_, OutputTy::Import(b_target, OWN_SLOT)) => {
            structurally_eq_inner(a_arena, a, b_target.arena(), b_target.node, visited)
        }
        (OutputTy::Import(a_target, a_slot), OutputTy::Import(b_target, b_slot)) => {
            a_slot == b_slot
                && structurally_eq_inner(
                    a_target.arena(),
                    a_target.node,
                    b_target.arena(),
                    b_target.node,
                    visited,
                )
        }
        _ => false,
    }
}

impl fmt::Display for OwnedTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.arena.display(self.root))
    }
}

// ==============================================================================
// TypeDisplay — Display wrapper that carries arena context
// ==============================================================================

pub struct TypeDisplay<'a> {
    arena: &'a TypeArena,
    ty: TyRef,
}

impl fmt::Display for TypeDisplay<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = crate::display::Writer::render(self.arena, self.ty, &DisplayConfig::full());
        f.write_str(&text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arc_ty;
    use crate::PrimitiveTy;
    use crate::{Scheme, SchemeRef};

    /// Build a simple OwnedTy from a closure that populates an arena.
    fn make_owned(f: impl FnOnce(&mut TypeArena) -> TyRef) -> OwnedTy {
        let mut arena = TypeArena::new();
        let root = f(&mut arena);
        OwnedTy::new(Arc::new(arena), root)
    }

    fn prim(prim: PrimitiveTy) -> OwnedTy {
        make_owned(|a| a.intern(OutputTy::Primitive(prim)))
    }

    /// An `Import` of a shared slot is a part of that slot's instance, a
    /// node of its scheme: resolving a reference stops there, so all parts
    /// of one instance stay in one scheme. One of its own slot is passed.
    #[test]
    fn through_imports_stops_at_shared_slot() {
        let int: SchemeRef = prim(PrimitiveTy::Int).into();
        let shared = make_owned(|a| a.intern(OutputTy::Import(int.clone(), 0)));
        let own = make_owned(|a| a.intern(OutputTy::Import(int.clone(), OWN_SLOT)));

        let shared = SchemeRef::from(shared);
        assert!(Arc::ptr_eq(
            &shared.through_imports().scheme,
            &shared.scheme
        ));
        let own = SchemeRef::from(own);
        assert!(Arc::ptr_eq(&own.through_imports().scheme, &int.scheme));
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

    /// `int -> Import(ext)`: both `int` nodes land at index 0, as does `ext`'s
    /// root in its own arena.
    fn int_to_import(ext: impl Into<SchemeRef>) -> OwnedTy {
        make_owned(|a| {
            let param = a.intern(OutputTy::Primitive(PrimitiveTy::Int));
            let body = a.intern(OutputTy::Import(ext.into(), OWN_SLOT));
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
    /// the `Import` roots revisited `(0, 0)` from the params and assumed equal.
    #[test]
    fn structurally_eq_import_index_collision() {
        let a = int_to_import(prim(PrimitiveTy::String));
        let b = int_to_import(prim(PrimitiveTy::Int));
        assert!(!a.structurally_eq(&b), "{a} vs {b}");
        assert_ne!(Scheme::new(&a), Scheme::new(&b));
    }

    fn raw_signature(raw: &crate::raw_ty::RawTy) -> Arc<Scheme> {
        let mut arena = TypeArena::new();
        let root = crate::raw_ty::intern_raw(&mut arena, raw);
        Scheme::new(&OwnedTy::new(Arc::new(arena), root))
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
    fn signature_import_is_transparent() {
        let direct = prim(PrimitiveTy::Int);
        let wrapped = make_owned(|a| {
            a.intern(OutputTy::Import(
                SchemeRef::from(prim(PrimitiveTy::Int)),
                OWN_SLOT,
            ))
        });
        let hash = |sig: &Scheme| {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            std::hash::Hash::hash(sig, &mut hasher);
            std::hash::Hasher::finish(&hasher)
        };
        let (direct, wrapped) = (Scheme::new(&direct), Scheme::new(&wrapped));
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

    /// `{ local: <local>, imported: Import(<imported>) }`.
    fn with_import(local: OwnedTy, imported: &Arc<Scheme>) -> OwnedTy {
        make_owned(|a| {
            let local = a.intern(OutputTy::Import(SchemeRef::from(local), OWN_SLOT));
            let imported = a.intern(OutputTy::Import(imported.root(), OWN_SLOT));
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

        let imported = Scheme::new(&make_owned(|a| {
            let fields = (0..FIELDS as u32)
                .map(|i| {
                    let var = a.intern(OutputTy::TyVar(i));
                    let field = a.intern(OutputTy::List(var));
                    (format!("field{i}").into(), field)
                })
                .collect();
            a.intern(OutputTy::AttrSet(crate::AttrSetTy::from_fields(fields)))
        }));

        let host = Scheme::new(&int_to_import(imported.root()));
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
        let imported = Scheme::new(&identity(0));
        let collide = Scheme::new(&with_import(identity(0), &imported));
        let apart = Scheme::new(&with_import(identity(7), &imported));
        assert_eq!(collide, apart);
        assert_eq!(hash_of(&collide), hash_of(&apart));

        // `a -> ∀b. b` is not `a -> a`.
        let scoped = Scheme::new(&int_to_import(Scheme::new(&identity(0)).root()));
        let shared = Scheme::new(&make_owned(|a| {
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

    fn hash_of(sig: &Scheme) -> u64 {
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

        let sig = Scheme::new(&sig_ty);
        assert_eq!(sig, Scheme::new(sig.ty()));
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
    fn import_unwraps_transparently() {
        // Build an inner OwnedTy, then wrap it in Import in another arena.
        // Structural eq should see through the Import wrapper.
        let inner = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        let wrapped = make_owned(|arena| {
            arena.intern(OutputTy::Import(SchemeRef::from(inner.clone()), OWN_SLOT))
        });
        let plain = make_owned(|arena| arena.intern(OutputTy::Primitive(PrimitiveTy::Int)));
        assert!(wrapped.structurally_eq(&plain));
        assert!(plain.structurally_eq(&wrapped));
    }

    fn id_lambda() -> OwnedTy {
        make_owned(|a| {
            let v = a.intern(OutputTy::TyVar(0));
            a.intern(OutputTy::Lambda { param: v, body: v })
        })
    }

    fn int_to_int() -> OwnedTy {
        make_owned(|a| {
            let int = a.intern(OutputTy::Primitive(PrimitiveTy::Int));
            a.intern(OutputTy::Lambda {
                param: int,
                body: int,
            })
        })
    }

    /// A local var and an `Import`'s stay apart when normalized.
    #[test]
    fn normalized_keeps_import_vars_apart() {
        let ty = make_owned(|a| {
            let param = a.intern(OutputTy::TyVar(7));
            let body = a.intern(OutputTy::Import(SchemeRef::from(id_lambda()), OWN_SLOT));
            a.intern(OutputTy::Lambda { param, body })
        });
        assert_eq!(ty.normalized().to_string(), "a -> b -> b");
    }

    /// An `Import` displays like its node inlined: precedence included.
    #[test]
    fn import_display_matches_inline() {
        let param_import = make_owned(|a| {
            let param = a.intern(OutputTy::Import(SchemeRef::from(int_to_int()), OWN_SLOT));
            let string = a.intern(OutputTy::Primitive(PrimitiveTy::String));
            a.intern(OutputTy::Lambda {
                param,
                body: string,
            })
        });
        assert_eq!(param_import.to_string(), "(int -> int) -> string");

        let union = make_owned(|a| {
            let lambda = a.intern(OutputTy::Import(SchemeRef::from(int_to_int()), OWN_SLOT));
            let null = a.intern(OutputTy::Primitive(PrimitiveTy::Null));
            a.intern(OutputTy::Union(vec![lambda, null]))
        });
        assert_eq!(union.to_string(), "(int -> int) | null");
    }

    /// The signature of a signature's child is renumbered like a copy's.
    #[test]
    fn signature_of_child_matches_copy() {
        let sig = Scheme::new(&make_owned(|a| {
            let a_var = a.intern(OutputTy::TyVar(0));
            let b_var = a.intern(OutputTy::TyVar(1));
            let inner = a.intern(OutputTy::Lambda {
                param: b_var,
                body: b_var,
            });
            a.intern(OutputTy::Lambda {
                param: a_var,
                body: inner,
            })
        }));
        let OutputTy::Lambda { body, .. } = sig.ty().get().clone() else {
            unreachable!()
        };
        let child = OwnedTy::new(sig.ty().arena.clone(), body);
        assert_eq!(Scheme::new(&child), Scheme::new(&child.compact()));
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::hegel_gen::{raw_tys, shuffle_set_ops};
    use crate::raw_ty::intern_raw;
    use crate::PrimitiveTy;
    use crate::Scheme;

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

    /// An `Import`'s variables live in its own arena: they must not shift the
    /// numbering of the local variables next to it.
    #[hegel::test]
    fn normalize_vars_ignores_import_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH));
        let importal = tc.draw(raw_tys(DEPTH));

        let mut ext_arena = TypeArena::new();
        let ext_root = intern_raw(&mut ext_arena, &importal);
        let ext_root = ext_arena.normalize_vars(ext_root);
        let ext = OwnedTy::new(Arc::new(ext_arena), ext_root);

        let mut alone = TypeArena::new();
        let expected = intern_raw(&mut alone, &local);
        let expected = alone.normalize_vars(expected);

        let mut arena = TypeArena::new();
        let param = arena.intern(OutputTy::Import(SchemeRef::from(ext), OWN_SLOT));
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

    /// An `Import`'s variables display after the local ones, as if it were
    /// inlined with its variables shifted: the names never overlap.
    #[hegel::test]
    fn display_names_import_vars_after_local_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH)).normalize_vars();
        let importal = tc.draw(raw_tys(DEPTH)).normalize_vars();

        let mut ext_arena = TypeArena::new();
        let ext_root = intern_raw(&mut ext_arena, &importal);
        let ext = OwnedTy::new(Arc::new(ext_arena), ext_root);

        let mut arena = TypeArena::new();
        let param = arena.intern(OutputTy::Import(SchemeRef::from(ext), OWN_SLOT));
        let body = intern_raw(&mut arena, &local);
        let root = arena.intern(OutputTy::Lambda { param, body });

        let local_vars = local.free_type_vars().len();
        let shifted = match local_vars {
            0 => importal.clone(),
            n => importal.offset_free_vars(&mut (n - 1)),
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

    fn signature(tc: &hegel::TestCase) -> Arc<Scheme> {
        Scheme::new(&owned(&tc.draw(raw_tys(DEPTH))))
    }

    fn hash_of(sig: &Scheme) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        sig.hash(&mut hasher);
        hasher.finish()
    }

    fn assert_same(a: &Scheme, b: &Scheme) {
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
        assert_same(&Scheme::new(&owned(&raw)), &Scheme::new(&owned(&raw)));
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
        assert_same(&Scheme::new(sig.ty()), &sig);
    }

    /// Hiding the type behind `Import` changes neither equality nor hash.
    #[hegel::test]
    fn signature_import_transparent(tc: hegel::TestCase) {
        let inner = owned(&tc.draw(raw_tys(DEPTH)));
        let mut arena = TypeArena::new();
        let root = arena.intern(OutputTy::Import(SchemeRef::from(inner.clone()), OWN_SLOT));
        let wrapped = OwnedTy::new(Arc::new(arena), root);
        assert_same(&Scheme::new(&inner), &Scheme::new(&wrapped));
    }

    #[hegel::test]
    fn signature_compact_eq(tc: hegel::TestCase) {
        let ty = owned(&tc.draw(raw_tys(DEPTH)));
        assert_same(&Scheme::new(&ty), &Scheme::new(&ty.compact()));
    }

    /// Inference orders set-op members by allocation; that must not leak.
    #[hegel::test]
    fn signature_permutation_invariant(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut shuffled = raw.clone();
        shuffle_set_ops(&tc, &mut shuffled);
        assert_same(&Scheme::new(&owned(&raw)), &Scheme::new(&owned(&shuffled)));
    }

    use crate::raw_ty::RawTy;

    /// Each pair is one type with its set-op members in two orders.
    fn assert_order_invariant(a: RawTy, b: RawTy) {
        assert_same(&Scheme::new(&owned(&a)), &Scheme::new(&owned(&b)));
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
        assert_same(&Scheme::new(&owned(&raw)), &Scheme::new(&owned(&renamed)));
    }

    /// `local | Import(imported)`: the union sorts a shared import against
    /// local members.
    fn union_with_import(local: &crate::raw_ty::RawTy, imported: &Arc<Scheme>) -> OwnedTy {
        let mut arena = TypeArena::new();
        let local = intern_raw(&mut arena, local);
        let imported = arena.intern(OutputTy::Import(imported.root(), OWN_SLOT));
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
            &Scheme::new(&union_with_import(&raw, &imported)),
            &Scheme::new(&union_with_import(&renamed, &imported)),
        );
    }

    #[hegel::test]
    fn signature_import_permutation_invariant(tc: hegel::TestCase) {
        let imported = signature(&tc);
        let raw = tc.draw(raw_tys(DEPTH));
        let mut shuffled = raw.clone();
        shuffle_set_ops(&tc, &mut shuffled);
        assert_same(
            &Scheme::new(&union_with_import(&raw, &imported)),
            &Scheme::new(&union_with_import(&shuffled, &imported)),
        );
    }

    #[hegel::test]
    fn signature_import_idempotent(tc: hegel::TestCase) {
        let imported = signature(&tc);
        let sig = Scheme::new(&union_with_import(&tc.draw(raw_tys(DEPTH)), &imported));
        assert_same(&Scheme::new(sig.ty()), &sig);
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
