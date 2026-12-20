//! A file's exported type, as importers see it: [`Scheme`], a graph of
//! [`SNode`]s.

use std::fmt;
use std::ops::ControlFlow;
use std::sync::{Arc, Mutex, OnceLock};

use derive_more::Debug;
use hashbrown::HashTable;
use la_arena::Idx;
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::arena::{node_key, NodeArena, NodeKey, Occurs, Owned, TyNode};
use crate::{AttrSetTy, KeyOp, MapMods, PrimitiveTy, Substitutions};

// ==============================================================================
// SNode — a node of a canonical type graph
// ==============================================================================

/// Where a literal string type comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LitOrigin {
    /// Written in a type (an annotation, a stub), a record key under `Map`,
    /// or a test whose result is shown (`~"a"`, `a -> a is "a"`). Displayed
    /// as written.
    Declared,
    /// The type of a string literal expression, or of `x` where `x == "a"`
    /// holds. Displayed as `string`.
    Value,
}

/// How a literal string type of [`LitOrigin::Value`] displays.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ValueLits {
    /// As `string`, the default: the exact text is rarely what a type says.
    Widened,
    /// As written, for diagnostics where the expected type is made of literals.
    Exact,
}

/// A node of a canonical type: what canonicalization makes of inference
/// types. A [`Scheme`] is a graph of them; display types
/// ([`OutputTy`](crate::OutputTy)) are rendered from them. Variants are
/// declared in `OutputTy`'s order, `Import` last: derived `Ord` sorts like it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SNode {
    #[debug("Bottom")]
    Bottom,

    #[debug("Top")]
    Top,

    #[debug("{_0:?}")]
    Primitive(PrimitiveTy),

    #[debug("TyVar({_0:?})")]
    TyVar(u32),

    #[debug("List({_0:?})")]
    List(SRef),

    #[debug("Lambda({param:?} -> {body:?})")]
    Lambda { param: SRef, body: SRef },

    #[debug("{_0:?}")]
    AttrSet(AttrSetTy<SRef>),

    #[debug("Union({_0:?})")]
    Union(Vec<SRef>),

    #[debug("Intersection({_0:?})")]
    Intersection(Vec<SRef>),

    /// A type alias name wrapping the fully expanded inner type.
    #[debug("Named({_0:?}, {_1:?})")]
    Named(SmolStr, SRef),

    #[debug("Neg({_0:?})")]
    Neg(SRef),

    /// `bool` that is `true` iff the enclosing `Lambda`'s argument is a `T`.
    #[debug("Pred({_0:?})")]
    Pred(SRef),

    /// Mapped type `Map(src, k -> a -> T)` whose `src` is not a record.
    /// Type variables only in `mapper` are its own (fresh per field).
    #[debug("Map({src:?}, {mapper:?}, {mods:?})")]
    Map {
        src: SRef,
        mapper: SRef,
        mods: MapMods,
    },

    #[debug("StrLit({_0:?}, {_1:?})")]
    StrLit(SmolStr, LitOrigin),

    /// Key operator whose arguments are not concrete.
    #[debug("{_0:?}")]
    KeyOp(KeyOp<SRef>),

    /// Arithmetic whose operands were unknown where it was generalized.
    #[debug("{_0:?}")]
    Op(crate::OpTy<SRef>),

    /// Back-edge of a recursive alias: the nearest enclosing `Named` of
    /// this name.
    #[debug("Rec({_0:?})")]
    Rec(SmolStr),

    /// A node of another scheme, zero-copy. `Import`s of one slot (per
    /// arena) share its variables; those of [`OWN_SLOT`] have their own.
    #[debug("Import({_0:?}, {_1})")]
    Import(SchemeRef, u32),
}

/// Index of an [`SNode`] in its arena.
pub type SRef = Idx<SNode>;

pub type SArena = NodeArena<SNode>;

/// The slot of an `Import` whose variables are its own.
pub const OWN_SLOT: u32 = u32::MAX;

impl TyNode for SNode {
    fn try_for_each_child(&self, f: &mut impl FnMut(SRef) -> ControlFlow<()>) -> ControlFlow<()> {
        match self {
            SNode::TyVar(_)
            | SNode::Primitive(_)
            | SNode::StrLit(..)
            | SNode::Rec(_)
            | SNode::Import(..)
            | SNode::Bottom
            | SNode::Top => ControlFlow::Continue(()),
            SNode::List(inner)
            | SNode::Named(_, inner)
            | SNode::Neg(inner)
            | SNode::Pred(inner) => f(*inner),
            SNode::Lambda { param: a, body: b }
            | SNode::Map {
                src: a, mapper: b, ..
            } => {
                f(*a)?;
                f(*b)
            }
            SNode::AttrSet(attr) => attr.try_for_each_child(&mut |&child| f(child)),
            SNode::Union(members) | SNode::Intersection(members) => {
                members.iter().try_for_each(|&m| f(m))
            }
            SNode::KeyOp(op) => op.args().try_for_each(|&arg| f(arg)),
            SNode::Op(op) => op.args.iter().try_for_each(|&arg| f(arg)),
        }
    }

    fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut SRef)) {
        match self {
            SNode::TyVar(_)
            | SNode::Primitive(_)
            | SNode::StrLit(..)
            | SNode::Rec(_)
            | SNode::Import(..)
            | SNode::Bottom
            | SNode::Top => {}
            SNode::List(inner)
            | SNode::Named(_, inner)
            | SNode::Neg(inner)
            | SNode::Pred(inner) => f(inner),
            SNode::Lambda { param: a, body: b }
            | SNode::Map {
                src: a, mapper: b, ..
            } => {
                f(a);
                f(b);
            }
            SNode::AttrSet(attr) => attr.for_each_child_mut(&mut |child| f(child)),
            SNode::Union(members) | SNode::Intersection(members) => members.iter_mut().for_each(f),
            SNode::KeyOp(op) => op.args_mut().for_each(f),
            SNode::Op(op) => op.args.iter_mut().for_each(f),
        }
    }

    fn var(&self) -> Option<u32> {
        match self {
            SNode::TyVar(var) => Some(*var),
            _ => None,
        }
    }

    fn of_var(var: u32) -> Self {
        SNode::TyVar(var)
    }

    fn named_inner(&self) -> Option<SRef> {
        match self {
            SNode::Named(_, inner) => Some(*inner),
            _ => None,
        }
    }
}

impl SArena {
    /// `ty` as a display type: imports inlined.
    pub fn display(&self, ty: SRef) -> crate::OwnedTy {
        crate::render(self, ty)
    }

    /// The vars a `Map` mapper (`k -> a -> T`) binds: its params.
    pub(crate) fn mapper_params(&self, mapper: SRef) -> impl Iterator<Item = u32> + '_ {
        let key = match self[mapper] {
            SNode::Lambda { param, body } => Some((param, body)),
            _ => None,
        };
        let field = key.and_then(|(_, body)| match self[body] {
            SNode::Lambda { param, .. } => Some(param),
            _ => None,
        });
        [key.map(|(param, _)| param), field]
            .into_iter()
            .flatten()
            .filter_map(|param| self[param].var())
    }

    /// Whether this type, through `Import`s, contains a node `pred` holds
    /// for.
    pub fn any_imported_node(&self, ty: SRef, pred: &impl Fn(&SNode) -> bool) -> bool {
        self.any_node_matches(ty, &|node| match node {
            SNode::Import(target, _) => target.arena().any_imported_node(target.node, pred),
            node => pred(node),
        })
    }

    /// Copy display type `ty` of `source` in.
    pub fn lift(&mut self, source: &crate::TypeArena, ty: crate::TyRef) -> SRef {
        let mut done = FxHashMap::default();
        self.lift_cached(source, ty, &mut done)
    }

    fn lift_cached(
        &mut self,
        source: &crate::TypeArena,
        ty: crate::TyRef,
        done: &mut FxHashMap<crate::TyRef, SRef>,
    ) -> SRef {
        use crate::OutputTy;

        if let Some(&lifted) = done.get(&ty) {
            return lifted;
        }
        let mut child = |child| crate::stack::with_stack(|| self.lift_cached(source, child, done));
        let node = match &source[ty] {
            OutputTy::TyVar(var) => SNode::TyVar(*var),
            OutputTy::Primitive(prim) => SNode::Primitive(*prim),
            OutputTy::StrLit(text) => SNode::StrLit(text.clone(), LitOrigin::Declared),
            OutputTy::Rec(name) => SNode::Rec(name.clone()),
            OutputTy::Bottom => SNode::Bottom,
            OutputTy::Top => SNode::Top,
            OutputTy::List(inner) => SNode::List(child(*inner)),
            OutputTy::Named(name, inner) => SNode::Named(name.clone(), child(*inner)),
            OutputTy::Neg(inner) => SNode::Neg(child(*inner)),
            OutputTy::Pred(inner) => SNode::Pred(child(*inner)),
            OutputTy::Lambda { param, body } => SNode::Lambda {
                param: child(*param),
                body: child(*body),
            },
            OutputTy::Map { src, mapper, mods } => SNode::Map {
                src: child(*src),
                mapper: child(*mapper),
                mods: *mods,
            },
            OutputTy::AttrSet(attr) => SNode::AttrSet(attr.map(child)),
            OutputTy::Union(members) => SNode::Union(members.iter().map(|&m| child(m)).collect()),
            OutputTy::Intersection(members) => {
                SNode::Intersection(members.iter().map(|&m| child(m)).collect())
            }
            OutputTy::KeyOp(op) => SNode::KeyOp(op.map(|&arg| child(arg))),
            OutputTy::Op(op) => SNode::Op(op.map(|&arg| child(arg))),
        };
        let lifted = self.intern(node);
        done.insert(ty, lifted);
        lifted
    }
}

/// Whether an `Import` is a var scope of its own in a [`Scheme`], not the
/// type it points to: it shares vars, or points into another file's scheme.
pub(crate) fn scopes_in_scheme(target: &SchemeRef, slot: u32) -> bool {
    slot != OWN_SLOT || target.scheme.is_canonical()
}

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
/// `Import`s of other schemes are kept, not copied, and are var
/// scopes of their own: inference instantiates them fresh at each use.
pub struct Scheme {
    ty: Owned<SNode>,
    canonical: bool,
    /// A let binding's type, not a file's: copied into exports, never
    /// referenced from them.
    local: bool,
    fingerprint: OnceLock<u128>,
    /// [`Scheme::occurrences`] by node. Schemes shared between files
    /// (imports, context args) compute each once.
    occurrences: Mutex<FxHashMap<SRef, Occurrences>>,
    mapper_locals: Mutex<FxHashMap<SRef, Arc<[u32]>>>,
    /// [`Scheme::rec_binder`] by alias name.
    rec_binders: OnceLock<FxHashMap<SmolStr, Option<SRef>>>,
    ops_by_var: OnceLock<FxHashMap<u32, Vec<SRef>>>,
}

/// The `Rec` names free under `ty`, memoized in `free`. Records each
/// `Named` that binds one in `binders`: `None` once two differ.
fn free_recs(
    arena: &SArena,
    ty: SRef,
    free: &mut FxHashMap<SRef, Vec<SmolStr>>,
    binders: &mut FxHashMap<SmolStr, Option<SRef>>,
) -> Vec<SmolStr> {
    if let Some(done) = free.get(&ty) {
        return done.clone();
    }
    // Imports are other schemes: their back-edges are their own.
    let names: Vec<SmolStr> = crate::stack::with_stack(|| match &arena[ty] {
        SNode::Rec(name) => vec![name.clone()],
        SNode::Import(..) => Vec::new(),
        SNode::Named(name, inner) => {
            // `Named(n, Rec(n))` stands for nothing: not a binder.
            let degenerate = matches!(&arena[*inner], SNode::Rec(rec) if rec == name);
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
    pub fn new(ty: &Owned<SNode>) -> Arc<Self> {
        let ty = canonical(ty);
        let fingerprint = fingerprint(&ty.arena, ty.root, &mut FxHashMap::default());
        Arc::new(Self::build(ty, true, OnceLock::from(fingerprint)))
    }

    /// `ty` as it is: for importers that never compare schemes.
    pub fn wrap(ty: Owned<SNode>) -> Arc<Self> {
        Arc::new(Self::build(ty, false, OnceLock::new()))
    }

    /// A let binding's type, as it is ([`Scheme::is_local`]).
    pub fn local(ty: Owned<SNode>) -> Arc<Self> {
        let mut scheme = Self::build(ty, false, OnceLock::new());
        scheme.local = true;
        Arc::new(scheme)
    }

    fn build(ty: Owned<SNode>, canonical: bool, fingerprint: OnceLock<u128>) -> Self {
        Self {
            ty,
            canonical,
            local: false,
            fingerprint,
            occurrences: Mutex::default(),
            mapper_locals: Mutex::default(),
            rec_binders: OnceLock::new(),
            ops_by_var: OnceLock::new(),
        }
    }

    pub fn ty(&self) -> &Owned<SNode> {
        &self.ty
    }

    pub fn arena(&self) -> &Arc<SArena> {
        &self.ty.arena
    }

    /// The whole type.
    pub fn root(self: &Arc<Self>) -> SchemeRef {
        SchemeRef::new(Arc::clone(self), self.ty.root)
    }

    pub fn is_canonical(&self) -> bool {
        self.canonical
    }

    pub fn is_local(&self) -> bool {
        self.local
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
    pub fn rec_binder(&self, name: &str) -> Option<SRef> {
        let binders = self.rec_binders.get_or_init(|| {
            let mut binders = FxHashMap::default();
            let mut free = FxHashMap::default();
            free_recs(&self.ty.arena, self.ty.root, &mut free, &mut binders);
            binders
        });
        binders.get(name).copied().flatten()
    }

    /// The operator nodes with var `var` in an operand, outside `Map`
    /// mappers (whose vars are per field).
    pub fn ops_over(&self, var: u32) -> &[SRef] {
        let ops = self.ops_by_var.get_or_init(|| {
            let arena = &*self.ty.arena;
            let mut ops: FxHashMap<u32, Vec<SRef>> = FxHashMap::default();
            let mut visited = FxHashSet::default();
            let mut stack = vec![self.ty.root];
            while let Some(ty) = stack.pop() {
                if !visited.insert(ty) {
                    continue;
                }
                match &arena[ty] {
                    SNode::Map { src, .. } => stack.push(*src),
                    SNode::Op(_) => {
                        for &(var, _) in self.occurrences(ty).iter() {
                            ops.entry(var).or_default().push(ty);
                        }
                        arena[ty].for_each_child(&mut |child| stack.push(child));
                    }
                    node => node.for_each_child(&mut |child| stack.push(child)),
                }
            }
            ops
        });
        ops.get(&var).map_or(&[], Vec::as_slice)
    }

    /// `locals()`, the vars of `ty` local to a `Map` mapper, cached.
    pub fn mapper_locals(&self, ty: SRef, locals: impl FnOnce() -> Vec<u32>) -> Arc<[u32]> {
        let cache = &self.mapper_locals;
        if let Some(found) = cache.lock().unwrap_or_else(|e| e.into_inner()).get(&ty) {
            return found.clone();
        }
        let found: Arc<[u32]> = locals().into();
        let mut cache = cache.lock().unwrap_or_else(|e| e.into_inner());
        cache.entry(ty).or_insert(found).clone()
    }

    /// The vars under `ty`, sorted, with where they occur relative to it.
    /// A `Map`'s key and field vars are bound by it: not listed.
    pub fn occurrences(&self, ty: SRef) -> Occurrences {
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
                SNode::TyVar(var) => {
                    let occurs = found.entry(*var).or_default();
                    occurs.positive |= positive;
                    occurs.negative |= !positive;
                }
                SNode::Lambda { param, body } => {
                    stack.extend([(*param, !positive), (*body, positive)]);
                }
                SNode::Neg(inner) => stack.push((*inner, !positive)),
                SNode::AttrSet(attr) => {
                    stack.extend(attr.fields.values().map(|&f| (f, positive)));
                    stack.extend(attr.dyn_ty.map(|d| (d, positive)));
                    attr.extras.map(|&d| stack.push((d, !positive)));
                }
                SNode::Map { src, mapper, .. } => {
                    locals.extend(arena.mapper_params(*mapper));
                    stack.extend([(*src, positive), (*mapper, positive)]);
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
    pub node: SRef,
}

impl SchemeRef {
    pub fn new(scheme: Arc<Scheme>, node: SRef) -> Self {
        Self { scheme, node }
    }

    pub fn arena(&self) -> &Arc<SArena> {
        self.scheme.arena()
    }

    pub fn get(&self) -> &SNode {
        &self.scheme.arena()[self.node]
    }

    /// Another node of the same scheme.
    pub fn at(&self, node: SRef) -> Self {
        Self::new(Arc::clone(&self.scheme), node)
    }

    /// The node as an [`Owned<SNode>`] in the scheme's arena.
    pub fn owned(&self) -> Owned<SNode> {
        Owned::new(Arc::clone(self.arena()), self.node)
    }

    /// The node `Import`s of their own slot stand for. One of a shared
    /// slot is a part of an instance, which it stays.
    pub fn through_imports(&self) -> Self {
        let mut current = self;
        while let SNode::Import(target, OWN_SLOT) = current.get() {
            current = target;
        }
        current.clone()
    }

    fn key(&self) -> (usize, SRef) {
        (Arc::as_ptr(&self.scheme) as usize, self.node)
    }
}

/// A type as a scheme of its own.
impl From<Owned<SNode>> for SchemeRef {
    fn from(ty: Owned<SNode>) -> Self {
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
fn canonical(ty: &Owned<SNode>) -> Owned<SNode> {
    let ty = match ty.get() {
        SNode::Import(target, _) => target.through_imports().owned(),
        _ => ty.clone(),
    };
    // Var colors don't depend on numbering or member order, so one
    // refinement serves every round, renumbered along.
    let (mut current, mut colors) = canonical_round(&ty, SetOpOrder::Shape, None);

    // Members tied on shape differ only in vars; now that vars are
    // numbered, order those ties too. Renumbering can reorder them again,
    // so repeat until stable.
    // TODO: vars colour refinement cannot tell apart without being
    // interchangeable (rare, regular structures) can still settle
    // differently per input order; fixing that needs canonical labeling.
    for _ in 0..MAX_TIE_ROUNDS {
        let next;
        (next, colors) = canonical_round(&current, SetOpOrder::ShapeThenVars, colors);
        let settled = next.structurally_eq(&current);
        current = next;
        if settled {
            break;
        }
    }

    // Stored for every file in the import closure, and never grown.
    let (mut arena, root) = current.arena.compact(current.root);
    arena.drop_index();
    Owned::new(Arc::new(arena), root)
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
        write!(f, "Scheme({self})")
    }
}

impl fmt::Display for Scheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.ty, f)
    }
}

/// As rendered: imports inlined.
impl fmt::Display for Owned<SNode> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&crate::render(&self.arena, self.root).normalized(), f)
    }
}

impl Owned<SNode> {
    /// As a display type, imports inlined.
    pub fn render(&self) -> crate::OwnedTy {
        crate::render(&self.arena, self.root)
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
/// index. An `Import` that [`scopes_in_scheme`] hashes its target and slot;
/// other `Import`s are transparent. Memoized per node; arena graphs are DAGs.
fn fingerprint(arena: &SArena, ty: SRef, memo: &mut FxHashMap<NodeKey<SNode>, u128>) -> u128 {
    let key = node_key(arena, ty);
    if let Some(&done) = memo.get(&key) {
        return done;
    }

    let node = &arena[ty];
    if let SNode::Import(target, slot) = node {
        if !scopes_in_scheme(target, *slot) {
            let result = fingerprint(target.arena(), target.node, memo);
            memo.insert(key, result);
            return result;
        }
    }

    let mut hasher = Hasher128::new();
    hasher.add(std::mem::discriminant(node));
    match node {
        SNode::TyVar(var) => hasher.add(var),
        SNode::Primitive(prim) => hasher.add(prim),
        SNode::StrLit(text, origin) => {
            hasher.add(text);
            hasher.add(origin);
        }
        SNode::Rec(text) => hasher.add(text),
        SNode::Named(name, _) => hasher.add(name),
        SNode::AttrSet(attr) => {
            hasher.add(attr.open);
            hasher.add(attr.optional_fields());
            attr.fields.keys().for_each(|name| hasher.add(name));
            hasher.add(attr.dyn_ty.is_some());
            attr.defaults().for_each(|(name, _)| hasher.add(name));
        }
        SNode::Union(members) | SNode::Intersection(members) => hasher.add(members.len()),
        SNode::Map { mods, .. } => hasher.add(mods),
        SNode::KeyOp(op) => hasher.add(op.key_set()),
        SNode::Op(op) => hasher.add(op.kind),
        SNode::Import(target, slot) => {
            // A canonical scheme's node indices are canonical too.
            if target.scheme.is_canonical() {
                hasher.add(target.scheme.fingerprint());
                hasher.add(target.node);
            } else {
                let arena = target.arena();
                hasher.add(crate::stack::with_stack(|| {
                    fingerprint(arena, target.node, memo)
                }));
            }
            hasher.add(slot);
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
/// numbering. `colors` are `ty`'s var colors if known; the result's come
/// back, if the pass needed them.
fn canonical_round(
    ty: &Owned<SNode>,
    order: SetOpOrder,
    colors: Option<VarColors>,
) -> (Owned<SNode>, Option<VarColors>) {
    let mut arena = SArena::new();
    let (root, colors) = canonical_pass(&ty.arena, ty.root, &mut arena, order, colors);
    let (root, subs) = renumber_vars(&mut arena, root);
    let colors = colors.map(|colors| {
        colors
            .into_iter()
            .filter_map(|(var, color)| Some((*subs.get(&var)?, color)))
            .collect()
    });
    let root = renumber_slots(&mut arena, root);
    (Owned::new(Arc::new(arena), root), colors)
}

/// Number `Import` slots by first appearance from 0.
fn renumber_slots(arena: &mut SArena, root: SRef) -> SRef {
    let mut slots = FxHashMap::default();
    first_slots(arena, root, &mut slots, &mut FxHashSet::default());
    if slots.iter().all(|(old, new)| old == new) {
        return root;
    }
    renumber_slots_inner(arena, root, &slots, &mut FxHashMap::default())
}

fn first_slots(
    arena: &SArena,
    ty: SRef,
    slots: &mut FxHashMap<u32, u32>,
    visited: &mut FxHashSet<SRef>,
) {
    if !visited.insert(ty) {
        return;
    }
    let node = &arena[ty];
    if let SNode::Import(_, slot) = node {
        if *slot != OWN_SLOT {
            let next = slots.len() as u32;
            slots.entry(*slot).or_insert(next);
        }
    }
    node.for_each_child(&mut |child| {
        crate::stack::with_stack(|| first_slots(arena, child, slots, visited));
    });
}

fn renumber_slots_inner(
    arena: &mut SArena,
    ty: SRef,
    slots: &FxHashMap<u32, u32>,
    cache: &mut FxHashMap<SRef, SRef>,
) -> SRef {
    if let Some(&done) = cache.get(&ty) {
        return done;
    }
    let mut node = arena[ty].clone().map_children(&mut |child| {
        crate::stack::with_stack(|| renumber_slots_inner(arena, child, slots, cache))
    });
    if let SNode::Import(_, slot) = &mut node {
        if let Some(&new) = slots.get(slot) {
            *slot = new;
        }
    }
    let result = arena.intern(node);
    cache.insert(ty, result);
    result
}

/// Number vars by first appearance from 0. Unlike
/// [`SArena::normalize_vars`], vars inside `Import`s are not counted:
/// kept imports have their own.
fn renumber_vars(arena: &mut SArena, root: SRef) -> (SRef, Substitutions) {
    let mut vars = Vec::new();
    first_vars(arena, root, &mut vars, &mut FxHashSet::default());
    if vars.is_empty() {
        return (root, Substitutions::default());
    }

    let subs: Substitutions = vars
        .iter()
        .enumerate()
        .map(|(i, &var)| (var, i as u32))
        .collect();
    let root = arena.normalize_inner_cached(root, &subs, &mut FxHashMap::default());
    (root, subs)
}

/// Copy `ty` into `target`, inlining non-signature `Import`s and sorting set-op members
/// by `order`. Duplicate members are dropped (`a | a` is `a`). Children are
/// rebuilt first, so nested set ops are already sorted when their parent's
/// members are keyed.
fn canonical_pass(
    source: &SArena,
    ty: SRef,
    target: &mut SArena,
    order: SetOpOrder,
    colors: Option<VarColors>,
) -> (SRef, Option<VarColors>) {
    let mut state = CanonState {
        target,
        order,
        root: (source, ty),
        colors,
        copied: FxHashMap::default(),
        shape: FxHashMap::default(),
        var_orders: FxHashMap::default(),
        by_index: FxHashMap::default(),
    };
    let root = state.copy(source, ty);
    (root, state.colors)
}

struct CanonState<'a> {
    target: &'a mut SArena,
    order: SetOpOrder,
    /// The type being copied, for its colors.
    root: (&'a SArena, SRef),
    /// Copying keeps var indices, so colors from the source apply. Computed
    /// at the first set op: only their members are sorted by color.
    colors: Option<VarColors>,
    copied: FxHashMap<NodeKey<SNode>, SRef>,
    shape: FxHashMap<NodeKey<SNode>, u64>,
    /// Memos over `target`, whose only `Import`s are into signatures.
    var_orders: FxHashMap<SRef, Arc<[u32]>>,
    by_index: FxHashMap<NodeKey<SNode>, u64>,
}

impl CanonState<'_> {
    fn copy(&mut self, source: &SArena, ty: SRef) -> SRef {
        let key = node_key(source, ty);
        if let Some(&copied) = self.copied.get(&key) {
            return copied;
        }

        let result = match &source[ty] {
            SNode::Import(target, slot) if !scopes_in_scheme(target, *slot) => {
                self.copy(target.arena(), target.node)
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

    fn intern_sorted(&mut self, mut node: SNode) -> SRef {
        let (SNode::Union(members) | SNode::Intersection(members)) = &mut node else {
            return self.target.intern(node);
        };

        // Var keys cost a walk of the member, so only shape ties pay for them.
        let mut keyed: Vec<(u64, SRef)> = members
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
    fn shape_key(&mut self, member: SRef) -> u64 {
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
    fn var_key(&mut self, member: SRef) -> (Arc<[u32]>, u64) {
        let vars = var_order(self.target, member, &mut self.var_orders);
        let by_index = structural_hash(self.target, member, VarHash::ByIndex, &mut self.by_index);
        (vars, by_index)
    }
}

/// Number the vars under `roots` by first appearance from 0, as one type:
/// the renumbered roots, and each old var's new number.
pub fn renumber_roots(arena: &mut SArena, roots: &[SRef]) -> (Vec<SRef>, Substitutions) {
    let mut vars = Vec::new();
    let mut visited = FxHashSet::default();
    for &root in roots {
        first_vars(arena, root, &mut vars, &mut visited);
    }
    let subs: Substitutions = vars
        .iter()
        .enumerate()
        .map(|(i, &var)| (var, i as u32))
        .collect();
    let mut cache = FxHashMap::default();
    let roots = roots
        .iter()
        .map(|&root| arena.normalize_inner_cached(root, &subs, &mut cache))
        .collect();
    (roots, subs)
}

/// Append `ty`'s vars not yet in `vars`, in first-appearance preorder,
/// skipping `Import`s. Linear: a revisited node's vars are already in, and
/// hash-consing gives each var one node.
fn first_vars(arena: &SArena, ty: SRef, vars: &mut Vec<u32>, visited: &mut FxHashSet<SRef>) {
    if !visited.insert(ty) {
        return;
    }

    match &arena[ty] {
        SNode::TyVar(var) => vars.push(*var),
        node => node.for_each_child(&mut |child| {
            crate::stack::with_stack(|| first_vars(arena, child, vars, visited));
        }),
    }
}

/// Distinct var indices of `ty` in first-appearance preorder, the order
/// var numbering follows. Memoized per node: exported types share subterms
/// heavily, and walking them as trees is exponential in nesting depth.
/// `Import`s are leaves: their vars are their own.
fn var_order(arena: &SArena, ty: SRef, memo: &mut FxHashMap<SRef, Arc<[u32]>>) -> Arc<[u32]> {
    if let Some(order) = memo.get(&ty) {
        return Arc::clone(order);
    }

    let order: Arc<[u32]> = match &arena[ty] {
        SNode::TyVar(var) => Arc::from([*var]),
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
fn var_colors(arena: &SArena, root: SRef) -> VarColors {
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
/// node. Non-signature `Import`s are transparent; signature ones are leaves.
#[derive(Default)]
struct ColorGraph {
    labels: Vec<u64>,
    /// Children with edge labels.
    children: Vec<Vec<(u64, usize)>>,
    vars: FxHashMap<u32, usize>,
    /// Node ids by label and children, hashed by `graph_node_hash`.
    interned: HashTable<usize>,
    built: FxHashMap<NodeKey<SNode>, usize>,
}

impl ColorGraph {
    fn build(arena: &SArena, root: SRef) -> Self {
        let mut graph = Self::default();
        graph.node(arena, root);
        graph
    }

    fn node(&mut self, arena: &SArena, ty: SRef) -> usize {
        let key = node_key(arena, ty);
        if let Some(&id) = self.built.get(&key) {
            return id;
        }

        let node = &arena[ty];
        let id = match node {
            SNode::Import(target, slot) if !scopes_in_scheme(target, *slot) => {
                self.node(target.arena(), target.node)
            }
            SNode::TyVar(var) => match self.vars.get(var) {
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
                if matches!(node, SNode::Union(_) | SNode::Intersection(_)) {
                    // As `canonical_pass` builds them: members are a set,
                    // and one member is the set op.
                    children.sort_unstable();
                    children.dedup();
                    if let [(_, single)] = children[..] {
                        self.built.insert(key, single);
                        return single;
                    }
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
        for _ in 0..self.labels.len() {
            if self.vars_apart(&colors) {
                break;
            }

            let mut refined = Vec::with_capacity(colors.len());
            for node in 0..colors.len() {
                let mut hasher = rustc_hash::FxHasher::default();
                colors[node].hash(&mut hasher);
                for links in [&self.children[node], &parents[node]] {
                    let links = links.iter().map(|&(edge, n)| (edge, colors[n]));
                    multiset_hash(links).hash(&mut hasher);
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

/// A hash of the multiset `items`, independent of their order. Sorting
/// instead costs a node of high degree (a set op of thousands of members)
/// a log factor in every round.
fn multiset_hash(items: impl Iterator<Item = (u64, u64)>) -> u64 {
    items.fold(0u64, |sum, (edge, color)| {
        sum.wrapping_add(mix(edge ^ mix(color)))
    })
}

/// The SplitMix64 finalizer: every input bit affects every output bit, so
/// sums of mixed values rarely collide.
fn mix(mut x: u64) -> u64 {
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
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
/// blind to var indices. Signature `Import`s are all alike: hashing
/// their targets would cost a walk of every import per signature.
fn node_label(node: &SNode) -> u64 {
    use std::hash::{Hash, Hasher};

    let mut hasher = rustc_hash::FxHasher::default();
    std::mem::discriminant(node).hash(&mut hasher);
    match node {
        SNode::Primitive(prim) => prim.hash(&mut hasher),
        SNode::StrLit(text, origin) => (text, origin).hash(&mut hasher),
        SNode::Rec(text) => text.hash(&mut hasher),
        SNode::Named(name, _) => name.hash(&mut hasher),
        SNode::AttrSet(attr) => {
            attr.open.hash(&mut hasher);
            attr.optional_fields().hash(&mut hasher);
        }
        SNode::Map { mods, .. } => mods.hash(&mut hasher),
        SNode::KeyOp(op) => {
            op.keyword().hash(&mut hasher);
            op.key_set().hash(&mut hasher);
        }
        SNode::Op(op) => op.kind.hash(&mut hasher),
        _ => {}
    }
    hasher.finish()
}

/// A node's children with edge labels: lambda side, field name, and so on.
/// Set-op members and other single-role children share one label.
fn edges(node: &SNode) -> Vec<(u64, SRef)> {
    use std::hash::{Hash, Hasher};

    let label = |label: &dyn Fn(&mut rustc_hash::FxHasher)| {
        let mut hasher = rustc_hash::FxHasher::default();
        label(&mut hasher);
        hasher.finish()
    };
    let mut edges = Vec::new();
    match node {
        SNode::Lambda { param, body }
        | SNode::Map {
            src: param,
            mapper: body,
            ..
        } => {
            edges.push((label(&|h| 0u8.hash(h)), *param));
            edges.push((label(&|h| 1u8.hash(h)), *body));
        }
        SNode::AttrSet(attr) => {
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
        SNode::KeyOp(op) => {
            for (i, &arg) in op.args().enumerate() {
                edges.push((label(&|h| i.hash(h)), arg));
            }
        }
        SNode::Op(op) => {
            for (i, &arg) in op.args.iter().enumerate() {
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

/// Structural hash, for sorting set-op members. An `Import` that
/// [`scopes_in_scheme`] hashes its tag and its target by index (its vars are its own),
/// other `Import`s are transparent; everything else hashes its tag, payload
/// and child hashes. Arena graphs are DAGs (children are
/// interned before parents, and `Import` only points at finished arenas), so
/// memoizing per node bounds the work without needing cycle handling. `memo`
/// must only ever be used with one `vars` mode.
fn structural_hash(
    arena: &SArena,
    ty: SRef,
    vars: VarHash,
    memo: &mut FxHashMap<NodeKey<SNode>, u64>,
) -> u64 {
    use std::hash::{Hash, Hasher};

    let key = node_key(arena, ty);
    if let Some(&cached) = memo.get(&key) {
        return cached;
    }

    let node = &arena[ty];
    let mut hasher = rustc_hash::FxHasher::default();
    std::mem::discriminant(node).hash(&mut hasher);
    if let SNode::Import(target, slot) = node {
        if !scopes_in_scheme(target, *slot) {
            let result = structural_hash(target.arena(), target.node, vars, memo);
            memo.insert(key, result);
            return result;
        }
        structural_hash(target.arena(), target.node, VarHash::ByIndex, memo).hash(&mut hasher);
        if let VarHash::ByIndex = vars {
            slot.hash(&mut hasher);
        }
    }

    match node {
        SNode::TyVar(var) => match vars {
            VarHash::Colored(colors) => colors.get(var).hash(&mut hasher),
            VarHash::ByIndex => var.hash(&mut hasher),
        },
        SNode::Primitive(prim) => prim.hash(&mut hasher),
        SNode::StrLit(text, origin) => (text, origin).hash(&mut hasher),
        SNode::Rec(text) => text.hash(&mut hasher),
        SNode::Named(name, _) => name.hash(&mut hasher),
        SNode::AttrSet(attr) => {
            attr.open.hash(&mut hasher);
            attr.optional_fields().hash(&mut hasher);
            attr.fields.keys().for_each(|name| name.hash(&mut hasher));
            attr.dyn_ty.is_some().hash(&mut hasher);
            attr.defaults()
                .map(|(k, _)| k)
                .for_each(|name| name.hash(&mut hasher));
        }
        SNode::Union(members) | SNode::Intersection(members) => {
            members.len().hash(&mut hasher);
        }
        SNode::Map { mods, .. } => mods.hash(&mut hasher),
        SNode::KeyOp(op) => {
            op.keyword().hash(&mut hasher);
            op.key_set().hash(&mut hasher);
        }
        SNode::Op(op) => op.kind.hash(&mut hasher),
        _ => {}
    }

    // Children in `for_each_child` order (attrset fields, dyn_ty, defaults),
    // matching the pairing `structurally_eq_inner` compares.
    let mut children = Vec::new();
    node.for_each_child(&mut |child| children.push(child));
    let mut child_hash =
        |child| crate::stack::with_stack(|| structural_hash(arena, child, vars, memo));
    // Colors are blind to member order, so set-op members hash as a multiset.
    if let (VarHash::Colored(_), SNode::Union(_) | SNode::Intersection(_)) = (vars, node) {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a simple Owned<SNode> from a closure that populates an arena.
    fn make_owned(f: impl FnOnce(&mut SArena) -> SRef) -> Owned<SNode> {
        let mut arena = SArena::new();
        let root = f(&mut arena);
        Owned::new(Arc::new(arena), root)
    }

    fn prim(prim: PrimitiveTy) -> Owned<SNode> {
        make_owned(|a| a.intern(SNode::Primitive(prim)))
    }

    /// An `Import` of a shared slot is a part of that slot's instance, a
    /// node of its scheme: resolving a reference stops there, so all parts
    /// of one instance stay in one scheme. One of its own slot is passed.
    #[test]
    fn through_imports_stops_at_shared_slot() {
        let int: SchemeRef = prim(PrimitiveTy::Int).into();
        let shared = make_owned(|a| a.intern(SNode::Import(int.clone(), 0)));
        let own = make_owned(|a| a.intern(SNode::Import(int.clone(), OWN_SLOT)));

        let shared = SchemeRef::from(shared);
        assert!(Arc::ptr_eq(
            &shared.through_imports().scheme,
            &shared.scheme
        ));
        let own = SchemeRef::from(own);
        assert!(Arc::ptr_eq(&own.through_imports().scheme, &int.scheme));
    }

    /// `int -> Import(ext)`: both `int` nodes land at index 0, as does `ext`'s
    /// root in its own arena.
    fn int_to_import(ext: impl Into<SchemeRef>) -> Owned<SNode> {
        make_owned(|a| {
            let param = a.intern(SNode::Primitive(PrimitiveTy::Int));
            let body = a.intern(SNode::Import(ext.into(), OWN_SLOT));
            a.intern(SNode::Lambda { param, body })
        })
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
        let mut arena = SArena::new();
        let root = crate::raw_ty::intern_raw_s(&mut arena, raw);
        Scheme::new(&Owned::new(Arc::new(arena), root))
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
            a.intern(SNode::Import(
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
    fn identity(var: u32) -> Owned<SNode> {
        make_owned(|a| {
            let var = a.intern(SNode::TyVar(var));
            a.intern(SNode::Lambda {
                param: var,
                body: var,
            })
        })
    }

    /// `{ local: <local>, imported: Import(<imported>) }`.
    fn with_import(local: Owned<SNode>, imported: &Arc<Scheme>) -> Owned<SNode> {
        make_owned(|a| {
            let local = a.intern(SNode::Import(SchemeRef::from(local), OWN_SLOT));
            let imported = a.intern(SNode::Import(imported.root(), OWN_SLOT));
            let fields = [("local".into(), local), ("imported".into(), imported)];
            a.intern(SNode::AttrSet(crate::AttrSetTy::from_fields(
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
                    let var = a.intern(SNode::TyVar(i));
                    let field = a.intern(SNode::List(var));
                    (format!("field{i}").into(), field)
                })
                .collect();
            a.intern(SNode::AttrSet(crate::AttrSetTy::from_fields(fields)))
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
            let int = a.intern(SNode::Primitive(PrimitiveTy::Int));
            let var = a.intern(SNode::TyVar(0));
            let id = a.intern(SNode::Lambda {
                param: var,
                body: var,
            });
            a.intern(SNode::Lambda {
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
            let (x, y) = (a.intern(SNode::TyVar(0)), a.intern(SNode::TyVar(1)));
            let mut ty = a.intern(SNode::Union(vec![x, y]));
            for _ in 0..DEPTH {
                let lambda = a.intern(SNode::Lambda {
                    param: ty,
                    body: ty,
                });
                let list = a.intern(SNode::List(ty));
                ty = a.intern(SNode::Union(vec![lambda, list]));
            }
            ty
        });

        let sig = Scheme::new(&sig_ty);
        assert_eq!(sig, Scheme::new(sig.ty()));
    }

    /// The signature of a signature's child is renumbered like a copy's.
    #[test]
    fn signature_of_child_matches_copy() {
        let sig = Scheme::new(&make_owned(|a| {
            let a_var = a.intern(SNode::TyVar(0));
            let b_var = a.intern(SNode::TyVar(1));
            let inner = a.intern(SNode::Lambda {
                param: b_var,
                body: b_var,
            });
            a.intern(SNode::Lambda {
                param: a_var,
                body: inner,
            })
        }));
        let SNode::Lambda { body, .. } = sig.ty().get().clone() else {
            unreachable!()
        };
        let child = Owned::new(sig.ty().arena.clone(), body);
        assert_eq!(Scheme::new(&child), Scheme::new(&child.compact()));
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::hegel_gen::{raw_tys, shuffle_set_ops};
    use crate::raw_ty::intern_raw_s;

    const DEPTH: u32 = 4;

    fn owned(raw: &crate::raw_ty::RawTy) -> Owned<SNode> {
        let mut arena = SArena::new();
        let root = intern_raw_s(&mut arena, raw);
        Owned::new(Arc::new(arena), root)
    }

    /// An `Import`'s variables live in its own arena: they must not shift the
    /// numbering of the local variables next to it.
    #[hegel::test]
    fn normalize_vars_ignores_import_vars(tc: hegel::TestCase) {
        let local = tc.draw(raw_tys(DEPTH));
        let importal = tc.draw(raw_tys(DEPTH));

        let mut ext_arena = SArena::new();
        let ext_root = intern_raw_s(&mut ext_arena, &importal);
        let ext_root = ext_arena.normalize_vars(ext_root);
        let ext = Owned::new(Arc::new(ext_arena), ext_root);

        let mut alone = SArena::new();
        let expected = intern_raw_s(&mut alone, &local);
        let expected = alone.normalize_vars(expected);

        let mut arena = SArena::new();
        let param = arena.intern(SNode::Import(SchemeRef::from(ext), OWN_SLOT));
        let body = intern_raw_s(&mut arena, &local);
        let root = arena.intern(SNode::Lambda { param, body });
        let root = arena.normalize_vars(root);
        let SNode::Lambda { body, .. } = arena[root] else {
            panic!("normalize_vars changed the root's shape");
        };

        assert_eq!(
            arena.display(body).to_string(),
            alone.display(expected).to_string()
        );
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
        let mut arena = SArena::new();
        let root = arena.intern(SNode::Import(SchemeRef::from(inner.clone()), OWN_SLOT));
        let wrapped = Owned::new(Arc::new(arena), root);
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
    fn union_with_import(local: &crate::raw_ty::RawTy, imported: &Arc<Scheme>) -> Owned<SNode> {
        let mut arena = SArena::new();
        let local = intern_raw_s(&mut arena, local);
        let imported = arena.intern(SNode::Import(imported.root(), OWN_SLOT));
        let root = arena.intern(SNode::Union(vec![local, imported]));
        Owned::new(Arc::new(arena), root)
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
}

// Salsa query values must be shareable across threads.
const _: () = {
    const fn assert_send_sync<T: Send + Sync + 'static>() {}
    assert_send_sync::<Scheme>();
};
