//! A file's exported type, as importers see it: [`Scheme`].

use std::fmt;
use std::sync::{Arc, Mutex, OnceLock};

use hashbrown::HashTable;
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::arena::{node_key, scopes_in_scheme, NodeKey, Occurs};
use crate::{ExternTy, OutputTy, OwnedTy, Substitutions, TyRef, TypeArena};
// ==============================================================================
// Scheme — a canonical exported type, compared by fingerprint
// ==============================================================================

/// A file's exported type, as importers instantiate it, compared by a
/// 128-bit structural fingerprint instead of identity. For change detection
/// (salsa backdating), where two independent inferences of the same type
/// must compare equal.
///
/// Inference orders union/intersection members by allocation order, so an
/// edit elsewhere in a file can permute them (and, through first-appearance
/// numbering, rename vars). [`Scheme::new`] removes both: set-op members
/// sorted by structure, vars renumbered. [`Scheme::wrap`] keeps the type as
/// given and canonicalizes only for a fingerprint, when asked.
///
/// `Extern`s into other schemes (imports) are kept, not copied, and are var
/// scopes of their own: inference instantiates them fresh at each use.
pub struct Scheme {
    ty: OwnedTy,
    canonical: bool,
    fingerprint: OnceLock<u128>,
    /// [`Scheme::occurrences`] by node. Schemes shared between files
    /// (imports, context args) compute each once.
    occurrences: Mutex<FxHashMap<TyRef, Occurrences>>,
    mapper_locals: Mutex<FxHashMap<TyRef, Arc<[u32]>>>,
    /// [`Scheme::rec_binder`] by alias name.
    rec_binders: OnceLock<FxHashMap<SmolStr, Option<TyRef>>>,
}

/// The `Rec` names free under `ty`, memoized in `free`. Records each
/// `Named` that binds one in `binders`: `None` once two differ.
fn free_recs(
    arena: &TypeArena,
    ty: TyRef,
    free: &mut FxHashMap<TyRef, Vec<SmolStr>>,
    binders: &mut FxHashMap<SmolStr, Option<TyRef>>,
) -> Vec<SmolStr> {
    if let Some(done) = free.get(&ty) {
        return done.clone();
    }
    // Externs are other schemes: their back-edges are their own.
    let names: Vec<SmolStr> = crate::stack::with_stack(|| match &arena[ty] {
        OutputTy::Rec(name) => vec![name.clone()],
        OutputTy::Extern(_) => Vec::new(),
        OutputTy::Named(name, inner) => {
            // `Named(n, Rec(n))` stands for nothing: not a binder.
            let degenerate = matches!(&arena[*inner], OutputTy::Rec(rec) if rec == name);
            let inner = free_recs(arena, *inner, free, binders);
            if inner.contains(name) && !degenerate {
                binders
                    .entry(name.clone())
                    .and_modify(|found| {
                        if *found != Some(ty) {
                            *found = None;
                        }
                    })
                    .or_insert(Some(ty));
            }
            inner.iter().filter(|n| *n != name).cloned().collect()
        }
        node => {
            let mut names = Vec::new();
            node.for_each_child(&mut |child| {
                for name in free_recs(arena, child, free, binders).iter() {
                    if !names.contains(name) {
                        names.push(name.clone());
                    }
                }
            });
            names
        }
    });
    free.insert(ty, names.clone());
    names
}

/// Vars under a node, sorted, with where they occur.
pub type Occurrences = Arc<[(u32, Occurs)]>;

/// Bound on tie-breaking rounds in [`Scheme::new`]; ties settle after one
/// round in practice.
const MAX_TIE_ROUNDS: usize = 4;

impl Scheme {
    /// `ty` in canonical form.
    pub fn new(ty: &OwnedTy) -> Arc<Self> {
        let ty = canonical(ty);
        let fingerprint = fingerprint(&ty.arena, ty.root, &mut FxHashMap::default());
        Arc::new(Self::build(ty, true, OnceLock::from(fingerprint)))
    }

    /// `ty` as it is: for importers that never compare schemes.
    pub fn wrap(ty: OwnedTy) -> Arc<Self> {
        Arc::new(Self::build(ty, false, OnceLock::new()))
    }

    fn build(ty: OwnedTy, canonical: bool, fingerprint: OnceLock<u128>) -> Self {
        Self {
            ty,
            canonical,
            fingerprint,
            occurrences: Mutex::default(),
            mapper_locals: Mutex::default(),
            rec_binders: OnceLock::new(),
        }
    }

    pub fn ty(&self) -> &OwnedTy {
        &self.ty
    }

    pub fn arena(&self) -> &Arc<TypeArena> {
        &self.ty.arena
    }

    /// The whole type.
    pub fn root(self: &Arc<Self>) -> SchemeRef {
        SchemeRef::new(Arc::clone(self), self.ty.root)
    }

    pub(crate) fn is_canonical(&self) -> bool {
        self.canonical
    }

    /// Equal for equal schemes; unequal ones collide with probability 2^-128.
    pub fn fingerprint(&self) -> u128 {
        *self.fingerprint.get_or_init(|| {
            let ty = canonical(&self.ty);
            fingerprint(&ty.arena, ty.root, &mut FxHashMap::default())
        })
    }

    /// The `Named` node a `Rec(name)` of this scheme refers back to. `None`
    /// if no `Named` binds one, or several different ones do.
    pub fn rec_binder(&self, name: &str) -> Option<TyRef> {
        let binders = self.rec_binders.get_or_init(|| {
            let mut binders = FxHashMap::default();
            let mut free = FxHashMap::default();
            free_recs(&self.ty.arena, self.ty.root, &mut free, &mut binders);
            binders
        });
        binders.get(name).copied().flatten()
    }

    /// `locals()`, the vars of `ty` local to a `Map` mapper, cached.
    pub fn mapper_locals(&self, ty: TyRef, locals: impl FnOnce() -> Vec<u32>) -> Arc<[u32]> {
        let cache = &self.mapper_locals;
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
        let arena = &*self.ty.arena;
        let mut cache = self.occurrences.lock().unwrap_or_else(|e| e.into_inner());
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
            match &arena[ty] {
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
                    locals.extend(arena.mapper_params(*mapper));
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
}

/// A node of a [`Scheme`]. Identity-compared: same scheme, same node.
#[derive(Clone)]
pub struct SchemeRef {
    pub scheme: Arc<Scheme>,
    pub node: TyRef,
}

impl SchemeRef {
    pub fn new(scheme: Arc<Scheme>, node: TyRef) -> Self {
        Self { scheme, node }
    }

    pub fn arena(&self) -> &Arc<TypeArena> {
        self.scheme.arena()
    }

    pub fn get(&self) -> &OutputTy {
        &self.scheme.arena()[self.node]
    }

    /// Another node of the same scheme.
    pub fn at(&self, node: TyRef) -> Self {
        Self::new(Arc::clone(&self.scheme), node)
    }

    /// The node as an [`OwnedTy`] in the scheme's arena.
    pub fn owned(&self) -> OwnedTy {
        OwnedTy::new(Arc::clone(self.arena()), self.node)
    }

    /// The node `Extern`s without args stand for.
    pub fn through_externs(&self) -> Self {
        let mut current = self;
        while let OutputTy::Extern(ext) = current.get() {
            if !ext.args.is_empty() {
                break;
            }
            current = &ext.ty;
        }
        current.clone()
    }

    fn key(&self) -> (usize, TyRef) {
        (Arc::as_ptr(&self.scheme) as usize, self.node)
    }
}

/// A type as a scheme of its own.
impl From<OwnedTy> for SchemeRef {
    fn from(ty: OwnedTy) -> Self {
        let root = ty.root;
        Self::new(Scheme::wrap(ty), root)
    }
}

impl fmt::Debug for SchemeRef {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{:?}@{:x}",
            self.node,
            Arc::as_ptr(&self.scheme) as usize
        )
    }
}

impl PartialEq for SchemeRef {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for SchemeRef {}

impl std::hash::Hash for SchemeRef {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl PartialOrd for SchemeRef {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SchemeRef {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}

/// `ty` with set-op members sorted and vars numbered canonically.
fn canonical(ty: &OwnedTy) -> OwnedTy {
    let ty = ty.through_externs();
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
    OwnedTy::new(Arc::new(arena), root)
}

impl PartialEq for Scheme {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self, other) || self.fingerprint() == other.fingerprint()
    }
}

impl Eq for Scheme {}

impl std::hash::Hash for Scheme {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.fingerprint().hash(state);
    }
}

impl fmt::Debug for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Scheme({})", self.ty)
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.ty.fmt(f)
    }
}

/// Two independently seeded SipHashes of the same input: 128 bits.
struct Hasher128(std::hash::DefaultHasher, std::hash::DefaultHasher);

impl Hasher128 {
    fn new() -> Self {
        let mut second = std::hash::DefaultHasher::new();
        std::hash::Hasher::write_u64(&mut second, 0x9e37_79b9_7f4a_7c15);
        Self(std::hash::DefaultHasher::new(), second)
    }

    fn add(&mut self, value: impl std::hash::Hash) {
        value.hash(&mut self.0);
        value.hash(&mut self.1);
    }

    fn finish(&self) -> u128 {
        use std::hash::Hasher;
        (u128::from(self.0.finish()) << 64) | u128::from(self.1.finish())
    }
}

/// Merkle hash of `ty`: tag, payload and child fingerprints. Vars hash by
/// index. An `Extern` that [`scopes_in_scheme`] hashes its target, slot and
/// args; other `Extern`s are transparent. Memoized per node; arena
/// graphs are DAGs.
fn fingerprint(arena: &TypeArena, ty: TyRef, memo: &mut FxHashMap<NodeKey, u128>) -> u128 {
    let key = node_key(arena, ty);
    if let Some(&done) = memo.get(&key) {
        return done;
    }

    let node = &arena[ty];
    if let OutputTy::Extern(ext) = node {
        if !scopes_in_scheme(ext) {
            let result = fingerprint(ext.ty.arena(), ext.ty.node, memo);
            memo.insert(key, result);
            return result;
        }
    }

    let mut hasher = Hasher128::new();
    hasher.add(std::mem::discriminant(node));
    match node {
        OutputTy::TyVar(var) => hasher.add(var),
        OutputTy::Primitive(prim) => hasher.add(prim),
        OutputTy::StrLit(text) | OutputTy::Rec(text) => hasher.add(text),
        OutputTy::Named(name, _) => hasher.add(name),
        OutputTy::AttrSet(attr) => {
            hasher.add(attr.open);
            hasher.add(attr.optional_fields());
            attr.fields.keys().for_each(|name| hasher.add(name));
            hasher.add(attr.dyn_ty.is_some());
            attr.defaults().for_each(|(name, _)| hasher.add(name));
        }
        OutputTy::Union(members) | OutputTy::Intersection(members) => hasher.add(members.len()),
        OutputTy::Map { mods, .. } => hasher.add(mods),
        OutputTy::KeyOp(op) => hasher.add(op.key_set()),
        OutputTy::Extern(ext) => {
            // A canonical scheme's node indices are canonical too.
            if ext.ty.scheme.is_canonical() {
                hasher.add(ext.ty.scheme.fingerprint());
                hasher.add(ext.ty.node);
            } else {
                let target = ext.ty.arena();
                hasher.add(crate::stack::with_stack(|| {
                    fingerprint(target, ext.ty.node, memo)
                }));
            }
            hasher.add(ext.slot);
            ext.args.iter().for_each(|arg| hasher.add(arg.var));
        }
        _ => {}
    }

    let mut children = Vec::new();
    node.for_each_child(&mut |child| children.push(child));
    for child in children {
        hasher.add(crate::stack::with_stack(|| fingerprint(arena, child, memo)));
    }

    let result = hasher.finish();
    memo.insert(key, result);
    result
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
            OutputTy::Extern(ext) if !scopes_in_scheme(ext) => {
                self.copy(ext.ty.arena(), ext.ty.node)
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
            OutputTy::Extern(ext) if !scopes_in_scheme(ext) => {
                self.node(ext.ty.arena(), ext.ty.node)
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
        OutputTy::StrLit(text) | OutputTy::Rec(text) => text.hash(&mut hasher),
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

/// Structural hash, for sorting set-op members. An `Extern` that
/// [`scopes_in_scheme`] hashes its tag and its target by index (its vars are its own),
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
        if !scopes_in_scheme(ext) {
            let result = structural_hash(ext.ty.arena(), ext.ty.node, vars, memo);
            memo.insert(key, result);
            return result;
        }
        structural_hash(ext.ty.arena(), ext.ty.node, VarHash::ByIndex, memo).hash(&mut hasher);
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
        OutputTy::StrLit(text) | OutputTy::Rec(text) => text.hash(&mut hasher),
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
    assert_send_sync::<Scheme>();
};
