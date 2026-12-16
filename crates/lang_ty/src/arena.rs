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
use crate::{AttrSetTy, ExternTy, OutputTy, Substitutions};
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
    occurrences: OccurrenceCache,
}

/// Where a var occurs under a node: positively, negatively or both.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Occurs {
    pub positive: bool,
    pub negative: bool,
}

/// [`TypeArena::occurrences`] by node. Arenas shared between files
/// (imports, context args) compute each once.
#[derive(Default)]
struct OccurrenceCache {
    by_node: std::sync::Mutex<FxHashMap<TyRef, Occurrences>>,
    mapper_locals: std::sync::Mutex<FxHashMap<TyRef, Arc<[u32]>>>,
}

/// Vars under a node, sorted, with where they occur.
pub type Occurrences = Arc<[(u32, Occurs)]>;

/// A copy starts empty: it may grow.
impl Clone for OccurrenceCache {
    fn clone(&self) -> Self {
        Self::default()
    }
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
            occurrences: OccurrenceCache::default(),
        }
    }

    /// `locals()`, the vars of `ty` local to a `Map` mapper, cached.
    pub fn mapper_locals(&self, ty: TyRef, locals: impl FnOnce() -> Vec<u32>) -> Arc<[u32]> {
        let cache = &self.occurrences.mapper_locals;
        if let Some(found) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&ty) {
            return found.clone();
        }
        let found: Arc<[u32]> = locals().into();
        let mut cache = cache.lock().unwrap_or_else(|e| e.into_inner());
        cache.entry(ty).or_insert(found).clone()
    }

    /// The vars under `ty`, sorted, with where they occur relative to it.
    /// An `Extern`'s args count at both polarities: their side is
    /// relative to the arena's root, not to `ty`. A `Map`'s key and field
    /// vars are bound by it: not listed.
    pub fn occurrences(&self, ty: TyRef) -> Occurrences {
        let mut cache = self
            .occurrences
            .by_node
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if let Some(done) = cache.get(&ty) {
            return done.clone();
        }

        let mut found: FxHashMap<u32, Occurs> = FxHashMap::default();
        let mut locals = FxHashSet::default();
        let mut visited = FxHashSet::default();
        let mut stack = vec![(ty, true)];
        while let Some((ty, positive)) = stack.pop() {
            if !visited.insert((ty, positive)) {
                continue;
            }
            match &self[ty] {
                OutputTy::TyVar(var) => {
                    let occurs = found.entry(*var).or_default();
                    occurs.positive |= positive;
                    occurs.negative |= !positive;
                }
                OutputTy::Lambda { param, body } => {
                    stack.extend([(*param, !positive), (*body, positive)]);
                }
                OutputTy::Neg(inner) => stack.push((*inner, !positive)),
                OutputTy::AttrSet(attr) => {
                    stack.extend(attr.fields.values().map(|&f| (f, positive)));
                    stack.extend(attr.dyn_ty.map(|d| (d, positive)));
                    attr.extras.map(|&d| stack.push((d, !positive)));
                }
                OutputTy::Map { src, mapper, .. } => {
                    locals.extend(self.mapper_params(*mapper));
                    stack.extend([(*src, positive), (*mapper, positive)]);
                }
                OutputTy::Extern(ext) => {
                    for arg in ext.args.iter() {
                        for side in [arg.pos, arg.neg] {
                            stack.extend([(side, true), (side, false)]);
                        }
                    }
                }
                node => node.for_each_child(&mut |child| stack.push((child, positive))),
            }
        }

        let mut found: Vec<_> = found
            .into_iter()
            .filter(|(var, _)| !locals.contains(var))
            .collect();
        found.sort_unstable_by_key(|&(var, _)| var);
        let found: Occurrences = found.into();
        cache.insert(ty, found.clone());
        found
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
    /// `Extern` nodes keep their own (already normalized) numbering.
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
        self.free_type_vars_with(ty, ExternVars::Include)
    }

    /// Like `free_type_vars`, but without the variables of `Extern` nodes:
    /// those are numbered in their own arena.
    pub(crate) fn local_free_type_vars(&self, ty: TyRef) -> Vec<u32> {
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
        // An `Extern`'s args are local; its own vars are in its arena.
        if let (OutputTy::Extern(ext), ExternVars::Include) = (&self[ty], externs) {
            for v in ext.ty.arena.free_type_vars(ext.ty.root) {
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
    /// The vars a `Map` mapper (`k -> a -> T`) binds: its params.
    fn mapper_params(&self, mapper: TyRef) -> impl Iterator<Item = u32> + '_ {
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

    /// Whether `ty` has an `Extern` that binds or shares vars. Doesn't look
    /// into `Extern`s.
    fn has_scoped_extern(&self, ty: TyRef) -> bool {
        let mut visited = FxHashSet::default();
        let mut stack = vec![ty];
        while let Some(ty) = stack.pop() {
            if !visited.insert(ty) {
                continue;
            }
            if matches!(&self[ty], OutputTy::Extern(ext) if !ext.is_whole()) {
                return true;
            }
            self[ty].for_each_child(&mut |child| stack.push(child));
        }
        false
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
        if let OutputTy::Extern(ext) = node {
            if ext.ty.arena.any_node_matches(ext.ty.root, pred) {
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
    // An Extern keeps the Arc to its arena; only its args are copied.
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
        let src = self.through_externs().inline_scoped();
        if !src.arena.needs_var_normalization(src.root) {
            return src;
        }

        let mut arena = TypeArena::new();
        let mut cache = FxHashMap::default();
        let local = import_from_arena(&mut arena, &src.arena, src.root, &mut cache);
        let root = arena.normalize_vars(local);
        OwnedTy::new(Arc::new(arena), root)
    }

    /// The node `Extern` roots without args stand for.
    pub fn through_externs(&self) -> OwnedTy {
        let mut owned = self;
        while let OutputTy::Extern(ext) = owned.get() {
            if !ext.args.is_empty() {
                break;
            }
            owned = &ext.ty;
        }
        owned.clone()
    }

    /// The node `Extern` roots stand for, dropping args: its shape, with
    /// its own vars in place of what they were bound to.
    pub fn through_all_externs(&self) -> OwnedTy {
        let mut owned = self;
        while let OutputTy::Extern(ext) = owned.get() {
            owned = &ext.ty;
        }
        owned.clone()
    }

    /// A copy with every `Extern` inlined: its args in place of their
    /// vars, its other vars renamed apart, one set per slot.
    pub fn inline_externs(&self) -> OwnedTy {
        self.inline(Inline::All)
    }

    /// `self`, with the `Extern`s that bind or share vars inlined, for
    /// display and navigation. Unchanged if it has none.
    pub fn inline_scoped(&self) -> OwnedTy {
        if !self.arena.has_scoped_extern(self.root) {
            return self.clone();
        }
        self.inline(Inline::Scoped)
    }

    fn inline(&self, mode: Inline) -> OwnedTy {
        let vars = self.arena.local_free_type_vars(self.root);
        let mut inliner = Inliner {
            target: TypeArena::new(),
            mode,
            scopes: FxHashMap::default(),
            vars: FxHashMap::default(),
            done: FxHashMap::default(),
            next_var: vars.into_iter().max().map_or(0, |max| max + 1),
        };
        let scope = InlineScope {
            arena: &self.arena,
            id: 0,
            ext: None,
        };
        let root = inliner.copy(&scope, self.root, true);
        OwnedTy::new(Arc::new(inliner.target), root)
    }

    /// Points into a [`Signature`]: canonical already, with its own vars.
    fn in_signature(&self) -> bool {
        self.arena.form == ArenaForm::Signature
    }
}

/// An arena being inlined, inside the `Extern` it stands for.
struct InlineScope<'a, 'p> {
    arena: &'a TypeArena,
    id: u32,
    ext: Option<(&'a ExternTy, &'p InlineScope<'a, 'p>)>,
}

/// Which `Extern`s [`OwnedTy::inline`] copies in.
#[derive(Clone, Copy)]
enum Inline {
    All,
    /// Those with args or a shared slot.
    Scoped,
}

struct Inliner {
    target: TypeArena,
    mode: Inline,
    /// Copies by scope, node and polarity.
    done: FxHashMap<(u32, TyRef, bool), TyRef>,
    /// Scope ids by parent scope and slot.
    scopes: FxHashMap<(u32, u32), u32>,
    /// New ids of `Extern` vars by scope.
    vars: FxHashMap<(u32, u32), u32>,
    next_var: u32,
}

impl Inliner {
    fn scope_id(&mut self, parent: u32, slot: u32) -> u32 {
        let fresh = self.scopes.len() as u32 + 1;
        if slot == ExternTy::OWN_SLOT {
            self.scopes.insert((fresh, slot), fresh);
            return fresh;
        }
        *self.scopes.entry((parent, slot)).or_insert(fresh)
    }

    fn copy(&mut self, scope: &InlineScope, ty: TyRef, positive: bool) -> TyRef {
        // Each occurrence of an `Extern` of its own slot is its own instance.
        let own =
            matches!(&scope.arena[ty], OutputTy::Extern(ext) if ext.slot == ExternTy::OWN_SLOT);
        let key = (scope.id, ty, positive);
        if let Some(&done) = self.done.get(&key).filter(|_| !own) {
            return done;
        }
        let copy = crate::stack::with_stack(|| self.copy_node(scope, ty, positive));
        self.done.insert(key, copy);
        copy
    }

    fn copy_node(&mut self, scope: &InlineScope, ty: TyRef, positive: bool) -> TyRef {
        match &scope.arena[ty] {
            OutputTy::Extern(ext) if matches!(self.mode, Inline::Scoped) && ext.is_whole() => {
                self.target.intern(OutputTy::Extern(ext.clone()))
            }
            OutputTy::Extern(ext) => {
                let id = self.scope_id(scope.id, ext.slot);
                let inner = InlineScope {
                    arena: &ext.ty.arena,
                    id,
                    ext: Some((ext, scope)),
                };
                self.copy(&inner, ext.ty.root, positive)
            }
            OutputTy::TyVar(var) => {
                let Some((ext, parent)) = scope.ext else {
                    return self.target.intern(OutputTy::TyVar(*var));
                };
                if let Some(arg) = ext.arg(*var) {
                    let arg = if positive { arg.pos } else { arg.neg };
                    return self.copy(parent, arg, positive);
                }
                let next = &mut self.next_var;
                let var = *self.vars.entry((scope.id, *var)).or_insert_with(|| {
                    *next += 1;
                    *next - 1
                });
                self.target.intern(OutputTy::TyVar(var))
            }
            OutputTy::Lambda { param, body } => {
                let param = self.copy(scope, *param, !positive);
                let body = self.copy(scope, *body, positive);
                self.target.intern(OutputTy::Lambda { param, body })
            }
            OutputTy::Neg(inner) => {
                let inner = self.copy(scope, *inner, !positive);
                self.target.intern(OutputTy::Neg(inner))
            }
            OutputTy::AttrSet(attr) => {
                let mut attr = attr.clone();
                for field in attr.fields.values_mut() {
                    *field = self.copy(scope, *field, positive);
                }
                attr.dyn_ty = attr.dyn_ty.map(|d| self.copy(scope, d, positive));
                // A default flows into its field, like an argument.
                attr.extras = attr.extras.map(|&d| self.copy(scope, d, !positive));
                self.target.intern(OutputTy::AttrSet(attr))
            }
            OutputTy::Union(members) => {
                let members = self.copy_members(scope, members, positive, Kind::Union);
                self.target.intern(OutputTy::Union(members))
            }
            OutputTy::Intersection(members) => {
                let members = self.copy_members(scope, members, positive, Kind::Inter);
                self.target.intern(OutputTy::Intersection(members))
            }
            node => {
                let node = node.map_children(&mut |child| self.copy(scope, child, positive));
                self.target.intern(node)
            }
        }
    }

    /// `members` copied, flattened where an arg was a set operation of
    /// the same kind, without duplicates.
    fn copy_members(
        &mut self,
        scope: &InlineScope,
        members: &[TyRef],
        positive: bool,
        kind: Kind,
    ) -> Vec<TyRef> {
        let mut copied = Vec::with_capacity(members.len());
        for &member in members {
            let member = self.copy(scope, member, positive);
            match (&self.target[member], kind) {
                (OutputTy::Union(inner), Kind::Union)
                | (OutputTy::Intersection(inner), Kind::Inter) => {
                    copied.extend(inner.iter().copied());
                }
                _ => copied.push(member),
            }
        }
        let mut seen = FxHashSet::default();
        copied.retain(|&member| seen.insert(member));
        copied
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Union,
    Inter,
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
    /// Whether `ext` is a var scope of its own, not the type it points to.
    fn scopes(self, ext: &ExternTy) -> bool {
        !ext.is_whole() || (matches!(self, Self::Scoped) && ext.ty.in_signature())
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
        (OutputTy::Extern(a_ext), _) if !externs.scopes(a_ext) => {
            structurally_eq_inner(&a_ext.ty.arena, a_ext.ty.root, b_arena, b, externs, visited)
        }
        (_, OutputTy::Extern(b_ext)) if !externs.scopes(b_ext) => {
            structurally_eq_inner(a_arena, a, &b_ext.ty.arena, b_ext.ty.root, externs, visited)
        }
        (OutputTy::Extern(a_ext), OutputTy::Extern(b_ext)) => {
            let mut eq = |a, b| structurally_eq_inner(a_arena, a, b_arena, b, externs, visited);
            a_ext.slot == b_ext.slot
                && a_ext.args.len() == b_ext.args.len()
                && a_ext
                    .args
                    .iter()
                    .zip(b_ext.args.iter())
                    .all(|(a, b)| a.var == b.var && eq(a.pos, b.pos) && eq(a.neg, b.neg))
                && structurally_eq_inner(
                    &a_ext.ty.arena,
                    a_ext.ty.root,
                    &b_ext.ty.arena,
                    b_ext.ty.root,
                    externs,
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

/// Whether `ty`'s vars are `0, 1, ...` in order of first appearance.
fn numbered_in_order(ty: &OwnedTy) -> bool {
    let vars = ty.arena.local_free_type_vars(ty.root);
    vars.iter().enumerate().all(|(i, &var)| var == i as u32)
}

impl Signature {
    pub fn new(ty: &OwnedTy) -> Self {
        let ty = ty.through_externs();
        // A signature's child keeps the signature's var numbers.
        if ty.in_signature() && numbered_in_order(&ty) {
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
    let root = renumber_slots(&mut arena, root);
    OwnedTy::new(Arc::new(arena), root)
}

/// Number `Extern` slots by first appearance from 0.
fn renumber_slots(arena: &mut TypeArena, root: TyRef) -> TyRef {
    let mut slots = FxHashMap::default();
    first_slots(arena, root, &mut slots, &mut FxHashSet::default());
    if slots.iter().all(|(old, new)| old == new) {
        return root;
    }
    renumber_slots_inner(arena, root, &slots, &mut FxHashMap::default())
}

fn first_slots(
    arena: &TypeArena,
    ty: TyRef,
    slots: &mut FxHashMap<u32, u32>,
    visited: &mut FxHashSet<TyRef>,
) {
    if !visited.insert(ty) {
        return;
    }
    let node = &arena[ty];
    if let OutputTy::Extern(ext) = node {
        if ext.slot != ExternTy::OWN_SLOT {
            let next = slots.len() as u32;
            slots.entry(ext.slot).or_insert(next);
        }
    }
    node.for_each_child(&mut |child| {
        crate::stack::with_stack(|| first_slots(arena, child, slots, visited));
    });
}

fn renumber_slots_inner(
    arena: &mut TypeArena,
    ty: TyRef,
    slots: &FxHashMap<u32, u32>,
    cache: &mut FxHashMap<TyRef, TyRef>,
) -> TyRef {
    if let Some(&done) = cache.get(&ty) {
        return done;
    }
    let mut node = arena[ty].clone().map_children(&mut |child| {
        crate::stack::with_stack(|| renumber_slots_inner(arena, child, slots, cache))
    });
    if let OutputTy::Extern(ext) = &mut node {
        if let Some(&slot) = slots.get(&ext.slot) {
            ext.slot = slot;
        }
    }
    let result = arena.intern(node);
    cache.insert(ty, result);
    result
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
            OutputTy::Extern(ext) if !ExternEq::Scoped.scopes(ext) => {
                self.copy(&ext.ty.arena, ext.ty.root)
            }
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
            OutputTy::Extern(ext) if !ExternEq::Scoped.scopes(ext) => {
                self.node(&ext.ty.arena, ext.ty.root)
            }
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
        OutputTy::Extern(ext) => {
            for arg in ext.args.iter() {
                edges.push((label(&|h| (arg.var, 0u8).hash(h)), arg.pos));
                edges.push((label(&|h| (arg.var, 1u8).hash(h)), arg.neg));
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
    if let OutputTy::Extern(ext) = node {
        if !ExternEq::Scoped.scopes(ext) {
            let result = structural_hash(&ext.ty.arena, ext.ty.root, vars, memo);
            memo.insert(key, result);
            return result;
        }
        structural_hash(&ext.ty.arena, ext.ty.root, VarHash::ByIndex, memo).hash(&mut hasher);
        if let VarHash::ByIndex = vars {
            ext.slot.hash(&mut hasher);
        }
        ext.args.iter().for_each(|arg| arg.var.hash(&mut hasher));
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
        let text = crate::display::Writer::render(self.arena, self.ty, &DisplayConfig::full());
        f.write_str(&text)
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
            let body = a.intern(OutputTy::Extern(ExternTy::whole(ext)));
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
        let wrapped =
            make_owned(|a| a.intern(OutputTy::Extern(ExternTy::whole(prim(PrimitiveTy::Int)))));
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
            let local = a.intern(OutputTy::Extern(ExternTy::whole(local)));
            let imported = a.intern(OutputTy::Extern(ExternTy::whole(imported.ty().clone())));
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
        let wrapped =
            make_owned(|arena| arena.intern(OutputTy::Extern(ExternTy::whole(inner.clone()))));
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

    /// A local var and an `Extern`'s stay apart when normalized.
    #[test]
    fn normalized_keeps_extern_vars_apart() {
        let ty = make_owned(|a| {
            let param = a.intern(OutputTy::TyVar(7));
            let body = a.intern(OutputTy::Extern(ExternTy::whole(id_lambda())));
            a.intern(OutputTy::Lambda { param, body })
        });
        assert_eq!(ty.normalized().to_string(), "a -> b -> b");
    }

    /// An `Extern` displays like its node inlined: precedence included.
    #[test]
    fn extern_display_matches_inline() {
        let param_extern = make_owned(|a| {
            let param = a.intern(OutputTy::Extern(ExternTy::whole(int_to_int())));
            let string = a.intern(OutputTy::Primitive(PrimitiveTy::String));
            a.intern(OutputTy::Lambda {
                param,
                body: string,
            })
        });
        assert_eq!(param_extern.to_string(), "(int -> int) -> string");

        let union = make_owned(|a| {
            let lambda = a.intern(OutputTy::Extern(ExternTy::whole(int_to_int())));
            let null = a.intern(OutputTy::Primitive(PrimitiveTy::Null));
            a.intern(OutputTy::Union(vec![lambda, null]))
        });
        assert_eq!(union.to_string(), "(int -> int) | null");
    }

    /// The signature of a signature's child is renumbered like a copy's.
    #[test]
    fn signature_of_child_matches_copy() {
        let sig = Signature::new(&make_owned(|a| {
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
        assert_eq!(Signature::new(&child), Signature::new(&child.compact()));
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::hegel_gen::{raw_tys, shuffle_set_ops};
    use crate::raw_ty::intern_raw;
    use crate::PrimitiveTy;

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
        let param = arena.intern(OutputTy::Extern(ExternTy::whole(ext)));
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
        let param = arena.intern(OutputTy::Extern(ExternTy::whole(ext)));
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
        let root = arena.intern(OutputTy::Extern(ExternTy::whole(inner.clone())));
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
        let imported = arena.intern(OutputTy::Extern(ExternTy::whole(imported.ty().clone())));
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
