//! A file's exported type, as importers see it: [`Scheme`].

use std::fmt;
use std::sync::Arc;

use hashbrown::HashTable;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::{node_key, scopes_in_scheme, ArenaForm, NodeKey};
use crate::{ExternTy, OutputTy, OwnedTy, Substitutions, TyRef, TypeArena};
// ==============================================================================
// Scheme — a canonical exported type, compared by fingerprint
// ==============================================================================

/// A file's exported type in canonical form, compared by a 128-bit
/// structural fingerprint instead of identity. For change detection (salsa
/// backdating), where two independent inferences of the same type must
/// compare equal.
///
/// Inference orders union/intersection members by allocation order, so an
/// edit elsewhere in a file can permute them (and, through first-appearance
/// numbering, rename vars). [`Scheme::new`] removes both: set-op members
/// sorted by structure, vars renumbered.
///
/// `Extern`s into other schemes (imports) are kept, not copied, and are
/// var scopes of their own: inference instantiates them fresh at each use.
/// Other `Extern`s are inlined.
#[derive(Clone, Debug)]
pub struct Scheme {
    ty: OwnedTy,
    fingerprint: u128,
}

/// Bound on tie-breaking rounds in [`Scheme::new`]; ties settle after one
/// round in practice.
const MAX_TIE_ROUNDS: usize = 4;

/// Whether `ty`'s vars are `0, 1, ...` in order of first appearance.
fn numbered_in_order(ty: &OwnedTy) -> bool {
    let vars = ty.arena.local_free_type_vars(ty.root);
    vars.iter().enumerate().all(|(i, &var)| var == i as u32)
}

impl Scheme {
    pub fn new(ty: &OwnedTy) -> Self {
        let ty = canonical(ty);
        let fingerprint = fingerprint(&ty.arena, ty.root, &mut FxHashMap::default());
        Self { ty, fingerprint }
    }

    pub fn ty(&self) -> &OwnedTy {
        &self.ty
    }

    /// Equal for equal schemes; unequal ones collide with probability 2^-128.
    pub fn fingerprint(&self) -> u128 {
        self.fingerprint
    }
}

/// `ty` with set-op members sorted and vars numbered canonically.
fn canonical(ty: &OwnedTy) -> OwnedTy {
    let ty = ty.through_externs();
    // A scheme's child keeps the scheme's var numbers.
    if ty.in_signature() && numbered_in_order(&ty) {
        return ty;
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
    OwnedTy::new(Arc::new(arena), root)
}

impl PartialEq for Scheme {
    fn eq(&self, other: &Self) -> bool {
        self.fingerprint == other.fingerprint
    }
}

impl Eq for Scheme {}

impl std::hash::Hash for Scheme {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.fingerprint.hash(state);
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
            let result = fingerprint(&ext.ty.arena, ext.ty.root, memo);
            memo.insert(key, result);
            return result;
        }
    }

    let mut hasher = Hasher128::new();
    hasher.add(std::mem::discriminant(node));
    match node {
        OutputTy::TyVar(var) => hasher.add(var),
        OutputTy::Primitive(prim) => hasher.add(prim),
        OutputTy::StrLit(text) => hasher.add(text),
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
            let target = crate::stack::with_stack(|| fingerprint(&ext.ty.arena, ext.ty.root, memo));
            hasher.add(target);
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
            OutputTy::Extern(ext) if !scopes_in_scheme(ext) => {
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
    assert_send_sync::<Scheme>();
};
