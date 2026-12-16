// ==============================================================================
// TypeArena — arena-interned OutputTy storage with hash-consing
// ==============================================================================
//
// Replaces Arc<OutputTy>-based TyRef with arena-indexed TyRef (4-byte Idx).
// Each unique OutputTy is stored once; structurally identical types share the
// same index. This eliminates per-node allocation overhead, enables O(1)
// equality via index comparison, and improves cache locality.

use std::fmt;
use std::hash::Hash;
use std::ops::{ControlFlow, Index};
use std::sync::Arc;

use crate::arc_ty::{DisplayConfig, UNKNOWN_TYVAR};
use crate::{OutputTy, Substitutions};
use hashbrown::HashTable;
use la_arena::{Arena, Idx};
use rustc_hash::{FxHashMap, FxHashSet};
use std::hash::BuildHasher;

/// Compact 4-byte index into a TypeArena. Copy, no atomic refcounting.
pub type TyRef = Idx<OutputTy>;

/// A node of a hash-consed type graph: its children are indices into the
/// arena holding it.
pub trait TyNode: Clone + Eq + Hash {
    /// Visit every direct child, stopping at the first `Break`. Order:
    /// param before body; fields, dyn field, then defaults; members in order.
    fn try_for_each_child(
        &self,
        f: &mut impl FnMut(Idx<Self>) -> ControlFlow<()>,
    ) -> ControlFlow<()>;

    fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut Idx<Self>));

    /// The type variable this node is.
    fn var(&self) -> Option<u32>;

    fn of_var(var: u32) -> Self;

    /// The aliased type, for a `Named` node.
    fn named_inner(&self) -> Option<Idx<Self>>;

    /// Visit every direct child for read-only inspection.
    fn for_each_child(&self, f: &mut impl FnMut(Idx<Self>)) {
        let _ = self.try_for_each_child(&mut |child| {
            f(child);
            ControlFlow::Continue(())
        });
    }

    /// The node with every direct child replaced by `f`'s result.
    fn map_children(&self, f: &mut impl FnMut(Idx<Self>) -> Idx<Self>) -> Self {
        let mut out = self.clone();
        out.for_each_child_mut(&mut |child| *child = f(*child));
        out
    }
}

// ==============================================================================
// NodeArena
// ==============================================================================

/// Arena-allocated type storage with hash-consing.
///
/// All nodes are stored in a contiguous Vec (via la_arena::Arena).
/// The `index` ensures structurally identical nodes get the same index.
#[derive(Clone)]
pub struct NodeArena<N> {
    inner: Arena<N>,
    /// Hash-consing: structurally identical types get the same index. Holds
    /// each node's hash and index, not a copy of the node: an attrset node
    /// owns its field map, and copying those doubled an arena's size.
    index: HashTable<(u64, Idx<N>)>,
}

/// Display types.
pub type TypeArena = NodeArena<OutputTy>;

/// Where a var occurs under a node: positively, negatively or both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Occurs {
    pub positive: bool,
    pub negative: bool,
}

fn node_hash<N: Hash>(node: &N) -> u64 {
    rustc_hash::FxBuildHasher.hash_one(node)
}

impl<N: TyNode> NodeArena<N> {
    pub fn new() -> Self {
        Self {
            inner: Arena::new(),
            index: HashTable::new(),
        }
    }

    /// Intern a type node. Returns existing index if structurally identical
    /// node already exists, otherwise allocates and returns new index.
    pub fn intern(&mut self, node: N) -> Idx<N> {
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
    pub fn get(&self, ty: Idx<N>) -> &N {
        &self.inner[ty]
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// One past the largest var of any node.
    pub fn vars_end(&self) -> u32 {
        let vars = self.inner.values().filter_map(TyNode::var);
        vars.max().map_or(0, |max| max.saturating_add(1))
    }

    /// Returns true if this type or any child contains a TyVar.
    pub fn has_type_vars(&self, ty: Idx<N>) -> bool {
        self.any_node_matches(ty, &|node| node.var().is_some())
    }

    /// Normalize all ty vars to start from 0 instead of the original indices.
    pub fn normalize_vars(&mut self, ty: Idx<N>) -> Idx<N> {
        let free_vars = self.free_type_vars(ty);

        // Concrete types with no TyVar nodes are already normalized.
        if free_vars.is_empty() {
            return ty;
        }

        let subs: Substitutions = free_vars
            .iter()
            .enumerate()
            .map(|(i, var)| (*var, i as u32))
            .collect();
        self.normalize_inner_cached(ty, &subs, &mut FxHashMap::default())
    }

    /// Rename vars per `subs`, memoized by node.
    pub(crate) fn normalize_inner_cached(
        &mut self,
        ty: Idx<N>,
        subs: &Substitutions,
        cache: &mut FxHashMap<Idx<N>, Idx<N>>,
    ) -> Idx<N> {
        if let Some(&cached) = cache.get(&ty) {
            return cached;
        }
        let node = self[ty].clone();
        let result = crate::stack::with_stack(|| {
            if let Some(var) = node.var() {
                return self.intern(N::of_var(subs[&var]));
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
    pub fn needs_var_normalization(&self, ty: Idx<N>) -> bool {
        self[ty].var().is_some() || !self.free_type_vars(ty).is_empty()
    }

    /// Like `normalize_vars`, but displays `?` when the entire type is a bare
    /// type variable (meaning "unconstrained / unknown").
    pub fn normalize_replacing_unknown(&mut self, ty: Idx<N>) -> Idx<N> {
        if self[ty].var().is_some() {
            return self.intern(N::of_var(UNKNOWN_TYVAR));
        }
        self.normalize_vars(ty)
    }

    /// Free type variables in order of first appearance, deduplicated.
    pub fn free_type_vars(&self, ty: Idx<N>) -> Vec<u32> {
        let mut walk = VarWalk {
            result: Vec::new(),
            seen: FxHashSet::default(),
            visited: FxHashSet::default(),
            hidden: Vec::new(),
        };
        walk.visit(self, ty);
        // A `Named` shows its name: the vars under it come last.
        let mut next = 0;
        while let Some(&inner) = walk.hidden.get(next) {
            walk.visit(self, inner);
            next += 1;
        }
        walk.result
    }

    /// Replace `TyVar`s per `subst`. Subtrees without them are shared.
    pub fn substitute_vars(&mut self, ty: Idx<N>, subst: &FxHashMap<u32, Idx<N>>) -> Idx<N> {
        let mut cache = FxHashMap::default();
        self.substitute_vars_cached(ty, subst, &mut cache)
    }

    fn substitute_vars_cached(
        &mut self,
        ty: Idx<N>,
        subst: &FxHashMap<u32, Idx<N>>,
        cache: &mut FxHashMap<Idx<N>, Idx<N>>,
    ) -> Idx<N> {
        if let Some(&done) = cache.get(&ty) {
            return done;
        }

        let node = self[ty].clone();
        let result = match node.var() {
            Some(var) => subst.get(&var).copied().unwrap_or(ty),
            None => {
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

    /// Unwrap Named wrappers to get at the structural type.
    pub fn unwrap_named(&self, ty: Idx<N>) -> Idx<N> {
        match self[ty].named_inner() {
            Some(inner) => self.unwrap_named(inner),
            None => ty,
        }
    }

    /// Returns true if any node in this type graph matches `pred`.
    /// Short-circuits on first hit. Uses a visited set for DAG safety.
    pub(crate) fn any_node_matches(&self, ty: Idx<N>, pred: &impl Fn(&N) -> bool) -> bool {
        let mut visited = FxHashSet::default();
        self.any_node_matches_inner(ty, pred, &mut visited)
    }

    fn any_node_matches_inner(
        &self,
        ty: Idx<N>,
        pred: &impl Fn(&N) -> bool,
        visited: &mut FxHashSet<Idx<N>>,
    ) -> bool {
        let node = &self[ty];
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

    /// Deep-copy a type and its reachable subtree into a new compact arena.
    pub fn compact(&self, root: Idx<N>) -> (Self, Idx<N>) {
        let mut new_arena = Self::new();
        let new_root = import_from_arena(&mut new_arena, self, root, &mut FxHashMap::default());
        (new_arena, new_root)
    }
}

impl<N> fmt::Debug for NodeArena<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "NodeArena({} entries)", self.inner.len())
    }
}

impl<N: TyNode> Default for NodeArena<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<N> Index<Idx<N>> for NodeArena<N> {
    type Output = N;
    fn index(&self, idx: Idx<N>) -> &N {
        &self.inner[idx]
    }
}

/// Import a type and its reachable subtree from a source arena into a target arena.
pub fn import_from_arena<N: TyNode>(
    target: &mut NodeArena<N>,
    source: &NodeArena<N>,
    ty: Idx<N>,
    cache: &mut FxHashMap<Idx<N>, Idx<N>>,
) -> Idx<N> {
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

/// Like [`import_from_arena`], but for a detached node whose children
/// reference `source`. Interns the node into `target` after importing its
/// children.
pub fn import_node_from_arena<N: TyNode>(
    target: &mut NodeArena<N>,
    source: &NodeArena<N>,
    node: N,
    cache: &mut FxHashMap<Idx<N>, Idx<N>>,
) -> Idx<N> {
    let new_node = node.map_children(&mut |child| import_from_arena(target, source, child, cache));
    target.intern(new_node)
}

impl TypeArena {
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

    /// Returns true if this type contains a Named wrapper.
    pub fn contains_named(&self, ty: TyRef) -> bool {
        self.any_node_matches(ty, &|node| matches!(node, OutputTy::Named(..)))
    }

    /// Recursively flatten, deduplicate, and sort Union/Intersection members
    /// for order-insensitive comparison.
    pub fn normalize_set_ops(&mut self, ty: TyRef) -> TyRef {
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
}

// ==============================================================================
// Owned — arena + index bundle
// ==============================================================================

/// A self-contained type: the arena that owns the type nodes + a root index.
/// Cheap to clone (Arc refcount bump + Copy index).
pub struct Owned<N> {
    pub arena: Arc<NodeArena<N>>,
    pub root: Idx<N>,
}

/// A display type.
pub type OwnedTy = Owned<OutputTy>;

impl<N> Clone for Owned<N> {
    fn clone(&self) -> Self {
        Self {
            arena: Arc::clone(&self.arena),
            root: self.root,
        }
    }
}

impl<N: TyNode> Owned<N> {
    pub fn new(arena: Arc<NodeArena<N>>, root: Idx<N>) -> Self {
        Self { arena, root }
    }

    /// Access the root node.
    pub fn get(&self) -> &N {
        self.arena.get(self.root)
    }

    /// `node` of the same arena.
    pub fn at(&self, node: Idx<N>) -> Self {
        Self::new(Arc::clone(&self.arena), node)
    }

    /// Create a compacted copy (small arena with only reachable subtree).
    pub fn compact(&self) -> Self {
        let (new_arena, new_root) = self.arena.compact(self.root);
        Self::new(Arc::new(new_arena), new_root)
    }

    /// Copy with vars renamed `a`, `b`, ... in order of first appearance, so
    /// displays don't expose inference-internal var indices.
    pub fn normalized(&self) -> Self {
        if !self.arena.needs_var_normalization(self.root) {
            return self.clone();
        }

        let mut arena = NodeArena::new();
        let local = import_from_arena(
            &mut arena,
            &self.arena,
            self.root,
            &mut FxHashMap::default(),
        );
        let root = arena.normalize_vars(local);
        Self::new(Arc::new(arena), root)
    }

    /// Structural cross-arena equality: compares two types from potentially
    /// different arenas by recursively comparing their nodes.
    ///
    /// Unlike `PartialEq` (which is identity-based via `Arc::ptr_eq`), this
    /// compares the actual type structure. Two independently-constructed types
    /// with the same shape compare as equal.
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

impl OwnedTy {
    /// Display with truncation config.
    pub fn display_truncated(&self, config: &DisplayConfig) -> String {
        self.arena.display_truncated(self.root, config)
    }
}

impl<N> fmt::Debug for Owned<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Owned({:?})", self.root)
    }
}

/// Identity-based equality: same arena (by Arc pointer) and same root index.
/// Cross-arena comparison uses structurally_eq.
impl<N> PartialEq for Owned<N> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.arena, &other.arena) && self.root == other.root
    }
}

impl<N> Eq for Owned<N> {}

impl<N> std::hash::Hash for Owned<N> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (Arc::as_ptr(&self.arena) as usize).hash(state);
        self.root.hash(state);
    }
}

/// A node identified across arenas: its arena's address plus its index.
pub(crate) type NodeKey<N> = (usize, Idx<N>);

pub(crate) fn node_key<N>(arena: &NodeArena<N>, ty: Idx<N>) -> NodeKey<N> {
    (arena as *const NodeArena<N> as usize, ty)
}

/// Recursive structural equality: equal nodes, children aside, with
/// pairwise equal children. Pairs already compared count as equal.
pub(crate) fn structurally_eq_inner<N: TyNode>(
    a_arena: &NodeArena<N>,
    a: Idx<N>,
    b_arena: &NodeArena<N>,
    b: Idx<N>,
    visited: &mut FxHashSet<(NodeKey<N>, NodeKey<N>)>,
) -> bool {
    if !visited.insert((node_key(a_arena, a), node_key(b_arena, b))) {
        return true;
    }
    let (a_node, b_node) = (&a_arena[a], &b_arena[b]);
    let mut a_children = Vec::new();
    let mut b_children = Vec::new();
    // Children replaced by one placeholder leave the node's own payload.
    let placeholder = Idx::from_raw(la_arena::RawIdx::from_u32(0));
    let a_shell = a_node.map_children(&mut |child| {
        a_children.push(child);
        placeholder
    });
    let b_shell = b_node.map_children(&mut |child| {
        b_children.push(child);
        placeholder
    });
    a_shell == b_shell
        && a_children.len() == b_children.len()
        && a_children.iter().zip(&b_children).all(|(&a, &b)| {
            crate::stack::with_stack(|| structurally_eq_inner(a_arena, a, b_arena, b, visited))
        })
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

/// State of [`NodeArena::free_type_vars`].
struct VarWalk<N> {
    result: Vec<u32>,
    seen: FxHashSet<u32>,
    visited: FxHashSet<Idx<N>>,
    /// Inners of `Named`s, visited after everything shown.
    hidden: Vec<Idx<N>>,
}

impl<N: TyNode> VarWalk<N> {
    fn visit(&mut self, arena: &NodeArena<N>, ty: Idx<N>) {
        if !self.visited.insert(ty) {
            return;
        }
        let node = &arena[ty];
        if let Some(var) = node.var() {
            if self.seen.insert(var) {
                self.result.push(var);
            }
            return;
        }
        if let Some(inner) = node.named_inner() {
            self.hidden.push(inner);
            return;
        }
        crate::stack::with_stack(|| node.for_each_child(&mut |child| self.visit(arena, child)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arc_ty;
    use crate::PrimitiveTy;

    /// Build a simple OwnedTy from a closure that populates an arena.
    fn make_owned(f: impl FnOnce(&mut TypeArena) -> TyRef) -> OwnedTy {
        let mut arena = TypeArena::new();
        let root = f(&mut arena);
        OwnedTy::new(Arc::new(arena), root)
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

    #[test]
    fn intern_after_drop_index_dedups() {
        let mut arena = TypeArena::new();
        let int = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
        arena.drop_index();
        assert_eq!(arena.intern(OutputTy::Primitive(PrimitiveTy::Int)), int);
        assert_eq!(arena.len(), 1);
    }

    /// Truncation cuts at a byte budget; a multibyte field name straddling the
    /// cut must not panic on a non-char-boundary slice.
    #[test]
    fn truncated_display_multibyte_no_panic() {
        let mut arena = TypeArena::new();
        let int = arena.intern(OutputTy::Primitive(PrimitiveTy::Int));
        let fields: crate::FieldMap<TyRef> = (0..30)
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

    /// `structurally_eq` across distinct arenas (the identity fast path off).
    #[hegel::test]
    fn structurally_eq_reflexive(tc: hegel::TestCase) {
        let raw = tc.draw(raw_tys(DEPTH));
        assert!(owned(&raw).structurally_eq(&owned(&raw)));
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
