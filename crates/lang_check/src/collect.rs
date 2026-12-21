// ==============================================================================
// Polarity-Aware Canonicalization
// ==============================================================================
//
// Converts internal TyId representation to canonical SNode.
// Variables are expanded based on polarity:
// - Positive position (output): variable → union of lower bounds
// - Negative position (input): variable → intersection of upper bounds
// Lambda params flip polarity.

use std::cell::RefCell;
use std::sync::Arc;
use std::time::Instant;

use la_arena::ArenaMap;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use smol_str::SmolStr;

use super::{CancelCheck, CheckCtx, ExprTypes, InferenceMode, InferenceResult, Polarity, TyId};
use crate::storage::{InstanceVars, Nested, TypeEntry, TypeStorage};
use lang_ast::{Expr, NameKind};
use lang_ty::simplify::simplify;
use lang_ty::TyNode;
use lang_ty::{
    arena::import_from_arena,
    disjoint::{are_shapes_disjoint, ConstructorShape},
    AttrSetTy, Frozen, KeyOp, LitOrigin, Owned, PrimitiveTy, Renderer, SArena, SNode, SRef, Ty,
    TyRef, TypeArena, ValueLits, OWN_SLOT,
};

use Polarity::{Negative, Positive};

/// Polarity tracker for co-occurring variable detection. bit 0 = Positive,
/// bit 1 = Negative. A variable visited at both is co-occurring.
#[derive(Clone, Copy, Default)]
struct PolarityBits(u8);

impl PolarityBits {
    fn add(self, pol: Polarity) -> Self {
        PolarityBits(
            self.0
                | match pol {
                    Positive => 1,
                    Negative => 2,
                },
        )
    }
    fn is_both(self) -> bool {
        self.0 == 3
    }
}

// ==============================================================================
// Canonicalizer — shared canonicalization engine
// ==============================================================================
//
// Both the standalone (mid-inference snapshot) and the Collector (post-inference
// final pass) use the same canonicalization logic, parameterized only by the
// TypeStorage reference. This eliminates the previous duplication between
// StandaloneCanon and Collector's canonicalize methods.

/// How often (in calls to canonicalize) to check the deadline. Avoids
/// Instant::now() syscall overhead on every call — 512 is a reasonable
/// tradeoff between responsiveness and overhead.
const CANON_DEADLINE_CHECK_INTERVAL: u32 = 512;

/// Union-find over TyIds built from `TypeStorage::equiv_pairs` at
/// canonicalization time. Collapses variables linked by `constrain_equal`
/// to a single representative id, which in turn collapses their exported
/// `SNode::TyVar` emissions. Without this, let-bridged param/body slots
/// (`{ x ? null }: let r = x; in r`) export as distinct free vars and
/// cross-file callers lose the polymorphic link.
#[derive(Debug, Clone, Default)]
pub(crate) struct EquivDsu {
    parent: Vec<u32>,
    /// How many of `equiv_pairs` are unioned in.
    synced_pairs: usize,
}

impl EquivDsu {
    fn from_storage(table: &TypeStorage) -> Self {
        let mut dsu = Self::default();
        dsu.sync(table);
        dsu
    }

    /// Catch up with slots and pairs `table` added since the last sync.
    /// Storage only grows and pairs only append, so the classes and their
    /// roots match a fresh `from_storage`.
    fn sync(&mut self, table: &TypeStorage) {
        let synced = self.parent.len() as u32;
        self.parent.extend(synced..table.len() as u32);
        for &(a, b) in &table.equiv_pairs[self.synced_pairs..] {
            self.union(a, b);
        }
        self.synced_pairs = table.equiv_pairs.len();
    }

    fn find(&mut self, id: TyId) -> TyId {
        // `Ty::TyVar(x)` in a concrete entry may carry an external var id
        // (from a frozen stub) that isn't a storage TyId at all. Those IDs
        // land outside the parent array — return them unchanged so emission
        // paths don't crash.
        let mut cur = id.0 as usize;
        if cur >= self.parent.len() {
            return id;
        }
        while self.parent[cur] as usize != cur {
            let p = self.parent[cur] as usize;
            self.parent[cur] = self.parent[p];
            cur = self.parent[cur] as usize;
        }
        TyId(cur as u32)
    }

    fn union(&mut self, a: TyId, b: TyId) {
        // Defensive: if either id is out of range, skip. Storage-local
        // `record_equiv` only records in-range ids, but this keeps the
        // API total.
        if a.0 as usize >= self.parent.len() || b.0 as usize >= self.parent.len() {
            return;
        }
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[ra.0 as usize] = rb.0;
        }
    }
}

/// What a canonicalized type is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CanonMode {
    /// Shown to people: display heuristics may widen or drop parts.
    Display,
    /// The file signature other files import: no lossy display heuristics.
    Export,
}

struct Canonicalizer<'a> {
    table: &'a TypeStorage,
    mode: CanonMode,
    /// Owned arena for interning all canonicalized SNode nodes.
    arena: SArena,
    /// Cache stores `SRef` (arena index) so that multiple parents
    /// referencing the same (TyId, Polarity) share a single index instead
    /// of each getting a duplicated SNode tree. This preserves DAG
    /// structure from the bounds graph in the output, preventing the
    /// exponential tree blowup that caused OOM on files like
    /// initial-packages.nix (560K cache entries, 11+ GB RSS).
    cache: FxHashMap<(TyId, Polarity), SRef>,
    in_progress: FxHashSet<(TyId, Polarity)>,
    /// `in_progress` in visiting order.
    progress: Vec<(TyId, Polarity)>,
    /// Optional deadline for canonicalization. When exceeded, remaining
    /// types degrade to TyVar (same as inference bailed_out).
    deadline: Option<Instant>,
    /// Operation counter for periodic deadline checks.
    op_counter: u32,
    /// Set when a deadline check fires. Once set, canonicalize() returns
    /// TyVar immediately for all subsequent calls.
    bailed_out: bool,
    /// Caller-supplied cancellation hook, polled with the deadline.
    cancel: Option<CancelCheck>,
    /// Set when `cancel` fires. Implies `bailed_out`.
    cancelled: bool,
    /// How string literal expressions display.
    value_lits: ValueLits,
    /// Variables that appear at both positive and negative polarity in the
    /// type graph. These are preserved as TyVars alongside their bounds
    /// in the canonicalized output, maintaining polymorphism for cross-file
    /// function signatures (SimpleSub §4).
    cooccurring: FxHashSet<TyId>,
    /// Polarity tracker: records which polarities each variable was visited at
    /// during canonicalization. Used to detect co-occurring variables for the
    /// two-pass strategy.
    var_polarities: FxHashMap<TyId, PolarityBits>,
    /// Equivalence classes over TyIds from `constrain_equal`. All polarity
    /// tracking and `SNode::TyVar` emissions are keyed on the
    /// representative of each class so equivalent slots collapse to a single
    /// free variable.
    equiv: EquivDsu,
    /// The `Import` slot of each split instance.
    slots: FxHashMap<u32, u32>,
    /// Import nodes rebuilt by instance.
    frozen_nodes: FxHashMap<(u32, SRef, Polarity, u64), SRef>,
    /// Whether an import node has an `Import` under it.
    has_import: FxHashMap<(*const SArena, SRef), bool>,
    /// `class_bounds` of each class, by representative.
    /// `None` for a class no narrowing splits.
    class_bounds: FxHashMap<(TyId, Polarity), Option<SmallVec<[TyId; 4]>>>,
    /// Variables below this level are kept as themselves, unexpanded: a
    /// local scheme shares them with the enclosing scope.
    floor: Option<u32>,
    /// The variables kept for `floor`: each representative emitted, and a
    /// variable below the floor in its class.
    outer: FxHashMap<TyId, TyId>,
    /// `below_floor` by representative.
    floor_members: FxHashMap<TyId, Option<TyId>>,
    /// Defaults left out of a local scheme: their definition-site check
    /// failed and was reported there.
    failed_defaults: FxHashSet<TyId>,
    /// Vars given to a local scheme instance's unmaterialized vars when an
    /// export inlines it, by scope (`InlineScope`) and scheme var.
    inlined_vars: FxHashMap<(InlineScope, u32), u32>,
}

/// Whose vars an inlined local scheme's are: an instance's, or those of an
/// `Import` (node, slot) under another scope. A slot shares vars across its
/// `Import`s; an `OWN_SLOT` one's are keyed by its node.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum InlineScope {
    Instance(u32),
    Nested(Box<InlineScope>, SRef, u32),
}

/// Slots followed down to an operator's result (`op_flowing_in`).
const MAX_SLOT_CHAIN: usize = 16;

/// Members from which a `Union` or `Inter` chain is canonicalized at once.
const LONG_SET_OP_CHAIN: usize = 1024;

impl<'a> Canonicalizer<'a> {
    fn new(table: &'a TypeStorage) -> Self {
        Self::new_with_equiv(table, EquivDsu::from_storage(table))
    }

    fn new_with_equiv(table: &'a TypeStorage, equiv: EquivDsu) -> Self {
        Self {
            table,
            mode: CanonMode::Display,
            arena: SArena::new(),
            cache: FxHashMap::default(),
            in_progress: FxHashSet::default(),
            progress: Vec::new(),
            deadline: None,
            op_counter: 0,
            bailed_out: false,
            cancel: None,
            cancelled: false,
            value_lits: ValueLits::Widened,
            cooccurring: FxHashSet::default(),
            var_polarities: FxHashMap::default(),
            equiv,
            slots: FxHashMap::default(),
            frozen_nodes: FxHashMap::default(),
            has_import: FxHashMap::default(),
            class_bounds: FxHashMap::default(),
            floor: None,
            outer: FxHashMap::default(),
            floor_members: FxHashMap::default(),
            failed_defaults: FxHashSet::default(),
            inlined_vars: FxHashMap::default(),
        }
    }

    /// Whether `frozen` is rebuilt in full rather than imported: a file's
    /// export does not refer to a local binding's scheme, internal to its
    /// inference and numbered by it.
    fn inlines(&self, frozen: &Frozen) -> bool {
        self.mode == CanonMode::Export && self.floor.is_none() && frozen.ty.scheme.is_local()
    }

    /// The var standing for unmaterialized var `var` of instance `inst`,
    /// numbered past every storage var.
    fn inlined_var(&mut self, scope: InlineScope, var: u32) -> SRef {
        let next = (self.table.len() + self.inlined_vars.len()) as u32;
        let var = *self.inlined_vars.entry((scope, var)).or_insert(next);
        self.arena.intern(SNode::TyVar(var))
    }

    /// `ty`, a node of a local scheme no instance materialized, copied in
    /// with its vars those of `scope`.
    fn inline_scheme(&mut self, ty: &lang_ty::SchemeRef, scope: InlineScope) -> SRef {
        lang_ast::stack::with_stack(|| match ty.get() {
            &SNode::TyVar(var) => self.inlined_var(scope, var),
            SNode::Import(target, slot) if target.scheme.is_local() => {
                let target = target.through_imports();
                let nested = InlineScope::Nested(Box::new(scope.clone()), ty.node, *slot);
                self.inline_scheme(&target, nested)
            }
            node => {
                let out = node
                    .clone()
                    .map_children(&mut |child| self.inline_scheme(&ty.at(child), scope.clone()));
                self.arena.intern(out)
            }
        })
    }

    /// A variable of `id`'s class (`rep`) below `floor`: the class belongs
    /// to the enclosing scope. Searched through the bounds that link the
    /// class's members.
    fn below_floor(&mut self, id: TyId, rep: TyId, floor: u32) -> Option<TyId> {
        if let Some(&known) = self.floor_members.get(&rep) {
            return known;
        }
        let mut stack = vec![id];
        let mut seen = FxHashSet::default();
        let mut found = None;
        while let Some(member) = stack.pop() {
            if !seen.insert(member) {
                continue;
            }
            let Some(var) = self.table.get_var(member) else {
                continue;
            };
            if var.level < floor {
                found = Some(member);
                break;
            }
            for &b in var.lower_bounds.iter().chain(&var.upper_bounds) {
                if self.table.get_var(b).is_some() && self.rep(b) == rep {
                    stack.push(b);
                }
            }
        }
        self.floor_members.insert(rep, found);
        found
    }

    /// A primitive upper bound of variable `id`.
    fn prim_bound(&self, id: TyId) -> Option<PrimitiveTy> {
        let var = self.table.get_var(id)?;
        var.upper_bounds
            .iter()
            .find_map(|&b| match self.table.get(b) {
                TypeEntry::Concrete(Ty::Primitive(prim)) => Some(*prim),
                _ => None,
            })
    }

    /// The primitive an arithmetic operand is known to be, for a display.
    fn prim_hint(&self, id: TyId) -> Option<PrimitiveTy> {
        match self.table.get(id) {
            TypeEntry::Concrete(Ty::Primitive(prim)) => return Some(*prim),
            TypeEntry::Concrete(Ty::StrLit(_)) => return Some(PrimitiveTy::String),
            TypeEntry::Concrete(_) => return None,
            TypeEntry::Variable(_) => {}
        }
        if let Some(&(op, ..)) = self.table.op_results.get(&id) {
            if op != lang_ast::OverloadBinOp::Add {
                return Some(PrimitiveTy::Number);
            }
        }
        self.prim_bound(id)
    }

    /// `Add(a, b)` for the result of unresolved arithmetic `a + b`, and
    /// `Merge(a, b)` for `a // b`.
    fn op_result(&mut self, ret: TyId) -> Option<SNode> {
        let (kind, lhs, rhs) = match self.table.merge_results.get(&ret) {
            Some(&(lhs, rhs)) => (lang_ty::OpKind::Merge, lhs, rhs),
            None => {
                let &(op, lhs, rhs) = self.table.op_results.get(&ret)?;
                if self.mode == CanonMode::Display {
                    if let Some(shown) = self.arith_display(op, ret, lhs, rhs) {
                        return shown;
                    }
                }
                (crate::operators::op_kind(op), lhs, rhs)
            }
        };
        let lhs = self.canonicalize_child(lhs, Positive);
        let rhs = self.canonicalize_child(rhs, Positive);
        // An operand with no values: the operator never runs (its branch
        // is narrowed away), nor yields one.
        if [lhs, rhs]
            .iter()
            .any(|&arg| self.arena[arg] == SNode::Bottom)
        {
            return Some(SNode::Bottom);
        }
        Some(SNode::Op(lang_ty::OpTy::new(kind, lhs, rhs)))
    }

    /// What a display shows for the result of arithmetic, if not the
    /// operator: `number` for `- * /` and `+` with a number, a string or
    /// path lhs's kind; `None` inside for the result's own bounds.
    fn arith_display(
        &mut self,
        op: lang_ast::OverloadBinOp,
        ret: TyId,
        lhs: TyId,
        rhs: TyId,
    ) -> Option<Option<SNode>> {
        if op != lang_ast::OverloadBinOp::Add || self.prim_bound(ret).is_some() {
            return Some(None);
        }
        match (self.prim_hint(lhs), self.prim_hint(rhs)) {
            (Some(l @ (PrimitiveTy::String | PrimitiveTy::Path)), _) => {
                Some(Some(SNode::Primitive(l)))
            }
            (Some(p), _) | (_, Some(p)) if p.is_number() => {
                Some(Some(SNode::Primitive(PrimitiveTy::Number)))
            }
            _ => None,
        }
    }

    /// A member of a narrowing intersection `α ∧ T`. At positive polarity, a
    /// var with no lower bounds would drop out as a bare var; its upper
    /// bounds (what it must be) say more: `(string | null) ∧ ¬null` reads
    /// `string`, not `¬null`.
    ///
    /// Only a plain expansion (no `&` or `~`) is used: a var narrowed many
    /// times over has an upper bound per narrowing, and spelling them all
    /// out reads worse than the bare var.
    fn canonicalize_inter_member(&mut self, id: TyId, polarity: Polarity) -> SNode {
        if polarity == Positive {
            if let Some(required) = self.plain_requirement(id) {
                return required;
            }
        }
        self.canonicalize(id, polarity)
    }

    /// The plain (no `&` or `~`) expansion of a var's upper bounds, if it
    /// has no lower bounds: what it must be, when nothing flows in.
    fn plain_requirement(&mut self, id: TyId) -> Option<SNode> {
        // A local scheme is exact: nothing flows into a quantified var once
        // generalized, so with no lower bounds it is `⊥`.
        if self.floor.is_some() {
            return None;
        }
        let only_upper = self
            .table
            .get_var(id)
            .is_some_and(|v| v.lower_bounds.is_empty() && !v.upper_bounds.is_empty());
        if !only_upper {
            return None;
        }

        let required = self.canonicalize(id, Negative);
        is_plain(&self.arena, &required).then_some(required)
    }

    /// `id` at positive polarity, or what it must be (`plain_requirement`)
    /// when nothing flows into it.
    fn canonicalize_required(&mut self, id: TyId) -> SRef {
        match self.plain_requirement(id) {
            Some(required) => self.arena.intern(required),
            None => self.canonicalize_child(id, Positive),
        }
    }

    /// DSU representative for a TyId. Used at every `SNode::TyVar` emission
    /// site and when tracking polarity / cooccurrence membership.
    fn rep(&mut self, id: TyId) -> TyId {
        self.equiv.find(id)
    }

    fn with_deadline(mut self, deadline: Instant) -> Self {
        self.deadline = Some(deadline);
        self
    }

    fn with_mode(mut self, mode: CanonMode) -> Self {
        self.mode = mode;
        self
    }

    /// The operands to canonicalize for the `Union` or `Inter` at `id`: its
    /// two sides, or, for a long chain of the same op, all its members at
    /// once. Each link flattening its canonicalized sides makes a long chain
    /// quadratic; a short one reuses links canonicalized elsewhere.
    fn set_op_chain(&self, id: TyId) -> Vec<TyId> {
        let same_op = |ty: &Ty<TyId>, other: &Ty<TyId>| {
            std::mem::discriminant(ty) == std::mem::discriminant(other)
        };
        let TypeEntry::Concrete(op @ (Ty::Union(a, b) | Ty::Inter(a, b))) = self.table.get(id)
        else {
            return vec![id];
        };

        // `mk_plain` chains to the right: probe that spine.
        let mut spine = *b;
        for _ in 2..LONG_SET_OP_CHAIN {
            match self.table.get(spine) {
                TypeEntry::Concrete(ty @ (Ty::Union(_, next) | Ty::Inter(_, next)))
                    if same_op(ty, op) =>
                {
                    spine = *next
                }
                _ => return vec![*a, *b],
            }
        }

        let mut members = Vec::new();
        let mut stack = vec![id];
        while let Some(member) = stack.pop() {
            match self.table.get(member) {
                TypeEntry::Concrete(ty @ (Ty::Union(a, b) | Ty::Inter(a, b)))
                    if same_op(ty, op) =>
                {
                    stack.push(*b);
                    stack.push(*a);
                }
                _ => members.push(member),
            }
        }
        members
    }

    /// `frozen` with what this file bound its instance's variables to: the
    /// imported node itself while the instance has bound none, else
    /// rebuilt here.
    fn canonicalize_frozen(&mut self, frozen: &Frozen, polarity: Polarity) -> SRef {
        let mut binders = Vec::new();
        let node = frozen.ty.node;
        // A part's vars may occur in the rest of its instance.
        let outside = match self.table.instance(frozen.inst).root == node {
            true => Vec::new(),
            false => self.vars_of(frozen, node),
        };
        self.frozen_node(frozen, node, polarity, &mut binders, &outside)
    }

    fn vars_of(&self, frozen: &Frozen, node: SRef) -> Vec<u32> {
        let occurrences = frozen.ty.scheme.occurrences(node);
        occurrences.iter().map(|&(var, _)| var).collect()
    }

    /// `node` of `frozen`'s scheme at `polarity`. `binders` are the
    /// recursive aliases being rebuilt around it; `outside` (sorted) are
    /// its vars that occur elsewhere in the instance too.
    fn frozen_node(
        &mut self,
        frozen: &Frozen,
        node: SRef,
        polarity: Polarity,
        binders: &mut Vec<SmolStr>,
        outside: &[u32],
    ) -> SRef {
        let table = self.table;
        // Never split into parts: its vars are its own.
        let Some(iv) = table.instance(frozen.inst).vars.as_deref() else {
            if self.inlines(frozen) {
                let scope = InlineScope::Instance(frozen.inst);
                return self.inline_scheme(&frozen.ty.at(node), scope);
            }
            return self.import(frozen, node, OWN_SLOT);
        };
        let next = self.slots.len() as u32;
        let slot = *self.slots.entry(frozen.inst).or_insert(next);
        let scheme = &frozen.ty.scheme;
        let arena = frozen.ty.arena().clone();
        // A predicate stays under its lambda: display reads it there.
        let pred = matches!(arena[node], SNode::Pred(_));
        let nested = !iv.nested.is_empty() && self.has_import(&arena, node);
        // Sharing no var or import with the rest of the instance, a part
        // is of its own slot: one node for every instance.
        let shares = !outside.is_empty() || self.has_import(&arena, node);
        let part_slot = if shares { slot } else { OWN_SLOT };
        let inline = self.inlines(frozen);
        if !inline && !pred && !nested && !self.materialized_under(frozen, node, iv) {
            return self.import(frozen, node, part_slot);
        }
        let key = (frozen.inst, node, polarity, outside_key(outside));
        if let Some(&done) = self.frozen_nodes.get(&key) {
            return done;
        }

        // A child's var is outside it if outside `node` or in a sibling.
        let mut children = SmallVec::<[SRef; 4]>::new();
        arena[node].for_each_child(&mut |child| children.push(child));
        let mut in_children: FxHashMap<u32, u32> = FxHashMap::default();
        for &child in &children {
            for &(var, _) in scheme.occurrences(child).iter() {
                *in_children.entry(var).or_default() += 1;
            }
        }
        let child_outside = |child: SRef| -> Vec<u32> {
            let vars = scheme.occurrences(child);
            vars.iter()
                .map(|&(var, _)| var)
                .filter(|var| outside.binary_search(var).is_ok() || in_children[var] > 1)
                .collect()
        };

        let built = lang_ast::stack::with_stack(|| {
            let walk = |this: &mut Self, child, polarity, binders: &mut Vec<SmolStr>| {
                this.frozen_node(frozen, child, polarity, binders, &child_outside(child))
            };
            let out = match &arena[node] {
                SNode::TyVar(var) => {
                    return match self.materialized(iv, *var) {
                        Some(id) => self.canonicalize_child(id, polarity),
                        None if inline => {
                            self.inlined_var(InlineScope::Instance(frozen.inst), *var)
                        }
                        None => self.import(frozen, node, part_slot),
                    };
                }
                SNode::Import(target, nested_slot) => {
                    let key = Nested::of(node, *nested_slot, target);
                    let Some(&inst) = iv.nested.get(&key) else {
                        if inline && target.scheme.is_local() {
                            let scope = InlineScope::Nested(
                                Box::new(InlineScope::Instance(frozen.inst)),
                                node,
                                *nested_slot,
                            );
                            return self.inline_scheme(&target.through_imports(), scope);
                        }
                        return self.import(frozen, node, slot);
                    };
                    let nested = Frozen {
                        ty: target.through_imports(),
                        inst,
                    };
                    return self.canonicalize_frozen(&nested, polarity);
                }
                SNode::Rec(name) if !binders.contains(name) => {
                    return match scheme.rec_binder(name) {
                        Some(binder) => {
                            let outside = self.vars_of(frozen, binder);
                            self.frozen_node(frozen, binder, polarity, binders, &outside)
                        }
                        None => self.arena.intern(SNode::Top),
                    };
                }
                SNode::Named(name, inner) => {
                    binders.push(name.clone());
                    let inner = walk(self, *inner, polarity, binders);
                    binders.pop();
                    SNode::Named(name.clone(), inner)
                }
                SNode::Lambda { param, body } => SNode::Lambda {
                    param: walk(self, *param, polarity.flip(), binders),
                    body: walk(self, *body, polarity, binders),
                },
                SNode::Neg(inner) => SNode::Neg(walk(self, *inner, polarity.flip(), binders)),
                SNode::AttrSet(attr) => {
                    let mut attr = attr.clone();
                    for field in attr.fields.values_mut() {
                        *field = walk(self, *field, polarity, binders);
                    }
                    attr.dyn_ty = attr.dyn_ty.map(|d| walk(self, d, polarity, binders));
                    // A default flows into its field: flipped like a param.
                    attr.extras = attr
                        .extras
                        .map(|&d| walk(self, d, polarity.flip(), binders));
                    SNode::AttrSet(attr)
                }
                // Flattened and deduplicated: a bound var may bring a
                // member the import has too.
                SNode::Union(members) | SNode::Intersection(members) => {
                    let members = members
                        .iter()
                        .map(|&m| {
                            let m = walk(self, m, polarity, binders);
                            self.arena[m].clone()
                        })
                        .collect();
                    let union = matches!(arena[node], SNode::Union(_));
                    let mut members = match union {
                        true => flatten_union(&self.arena, members),
                        false => flatten_intersection(&self.arena, members),
                    };
                    if members.len() == 1 {
                        return self.arena.intern(members.pop().unwrap());
                    }
                    let members = members.into_iter().map(|m| self.arena.intern(m)).collect();
                    match union {
                        true => SNode::Union(members),
                        false => SNode::Intersection(members),
                    }
                }
                SNode::Op(op) => {
                    let op = op.map(|&arg| walk(self, arg, polarity, binders));
                    match ground_op(&self.arena, &op) {
                        Some(prim) => SNode::Primitive(prim),
                        None => SNode::Op(op),
                    }
                }
                other => other.map_children(&mut |child| walk(self, child, polarity, binders)),
            };
            self.arena.intern(out)
        });
        // Under a recursive alias being rebuilt, a node may depend on it.
        if binders.is_empty() {
            self.frozen_nodes.insert(key, built);
        }
        built
    }

    /// Whether a variable under `node` is materialized in `iv`.
    fn materialized_under(&self, frozen: &Frozen, node: SRef, iv: &InstanceVars) -> bool {
        let vars = frozen.ty.scheme.occurrences(node);
        if vars.len() <= iv.vars.len() {
            return vars
                .iter()
                .any(|(var, _)| self.materialized(iv, *var).is_some());
        }
        iv.vars.keys().any(|var| {
            vars.binary_search_by_key(var, |&(v, _)| v).is_ok()
                && self.materialized(iv, *var).is_some()
        })
    }

    /// What var `var` of `iv` stands for here, if materialized. Mapper
    /// locals are fresh per field: not the instance's.
    fn materialized(&self, iv: &InstanceVars, var: u32) -> Option<TyId> {
        let &id = iv.vars.get(&var)?;
        match self.table.get(id) {
            TypeEntry::Concrete(Ty::TyVar(_)) => None,
            _ => Some(id),
        }
    }

    /// `node` of `frozen`'s scheme, in `slot`: leaves copied, so they
    /// simplify with local ones (`string | string`), the rest referenced.
    fn import(&mut self, frozen: &Frozen, node: SRef, slot: u32) -> SRef {
        let ty = match &frozen.ty.arena()[node] {
            leaf @ (SNode::Primitive(_) | SNode::StrLit(..) | SNode::Top | SNode::Bottom) => {
                leaf.clone()
            }
            _ => SNode::Import(frozen.ty.at(node), slot),
        };
        self.arena.intern(ty)
    }

    fn has_import(&mut self, arena: &Arc<SArena>, node: SRef) -> bool {
        let key = (Arc::as_ptr(arena), node);
        if let Some(&done) = self.has_import.get(&key) {
            return done;
        }
        let found = lang_ast::stack::with_stack(|| match &arena[node] {
            SNode::Import(..) => true,
            ty => {
                let mut children = SmallVec::<[SRef; 4]>::new();
                ty.for_each_child(&mut |child| children.push(child));
                children
                    .into_iter()
                    .any(|child| self.has_import(arena, child))
            }
        });
        self.has_import.insert(key, found);
        found
    }

    fn with_value_lits(mut self, value_lits: ValueLits) -> Self {
        self.value_lits = value_lits;
        self
    }

    fn with_cancel(mut self, cancel: Option<CancelCheck>) -> Self {
        self.cancel = cancel;
        self
    }

    /// Periodic deadline / cancellation check. Sets `bailed_out` when either
    /// fires.
    fn check_limits(&mut self) -> bool {
        if self.deadline.is_none() && self.cancel.is_none() {
            return false;
        }
        self.op_counter += 1;
        if !self
            .op_counter
            .is_multiple_of(CANON_DEADLINE_CHECK_INTERVAL)
        {
            return false;
        }

        if self.cancel.as_ref().is_some_and(CancelCheck::is_cancelled) {
            log::info!("canonicalization cancelled");
            self.cancelled = true;
            self.bailed_out = true;
            return true;
        }

        if self.deadline.is_some_and(|d| Instant::now() > d) {
            log::warn!("canonicalization deadline exceeded, degrading remaining types");
            self.bailed_out = true;
            return true;
        }
        false
    }

    fn with_cooccurring(mut self, cooccurring: FxHashSet<TyId>) -> Self {
        self.cooccurring = cooccurring;
        self
    }

    /// Extract the set of variables that were visited at both polarities
    /// during canonicalization. Used by the two-pass strategy.
    fn detected_cooccurring(&self) -> FxHashSet<TyId> {
        self.var_polarities
            .iter()
            .filter(|(_, bits)| bits.is_both())
            .map(|(&id, _)| id)
            .collect()
    }

    /// Canonicalize and return an arena-interned SRef. When the same
    /// (TyId, Polarity) is used as a child from multiple parents, they
    /// share the same index — preserving DAG structure in the output.
    ///
    /// Use this when building SRef children (Lambda params, List elems,
    /// AttrSet fields, Named inners). Use `canonicalize` when you need
    /// an owned SNode for normalization (flatten, filter, etc.).
    fn canonicalize_child(&mut self, ty_id: TyId, polarity: Polarity) -> SRef {
        // Fast path: if deadline already exceeded, return degraded type.
        if self.bailed_out {
            let rep = self.rep(ty_id);
            return self.arena.intern(SNode::TyVar(rep.0));
        }

        // Periodic deadline / cancellation check.
        if self.check_limits() {
            let rep = self.rep(ty_id);
            return self.arena.intern(SNode::TyVar(rep.0));
        }

        let key = (ty_id, polarity);

        if let Some(&cached) = self.cache.get(&key) {
            return cached; // SRef is Copy — O(1)
        }

        if self.in_progress.contains(&key) {
            if let Some(name) = self.recursive_alias(key) {
                return self.arena.intern(SNode::Rec(name));
            }
            let rep = self.rep(ty_id);
            return self.arena.intern(SNode::TyVar(rep.0));
        }

        // Guard against stack overflow on deeply nested type graphs.
        // canonicalize_child is the single recursive entry point —
        // expand_bounds, canonicalize_inner, and canonicalize_concrete
        // all recurse through here.
        lang_ast::stack::with_stack(|| {
            self.in_progress.insert(key);
            self.progress.push(key);
            let result = self.canonicalize_inner(ty_id, polarity);
            self.progress.pop();
            self.in_progress.remove(&key);

            let tyref = self.arena.intern(result);
            self.cache.insert(key, tyref);
            tyref
        })
    }

    /// The alias `key`, in progress, is or expands: reaching it again is a
    /// back-edge to the alias.
    fn recursive_alias(&self, key: (TyId, Polarity)) -> Option<SmolStr> {
        let at = self.progress.iter().rposition(|&k| k == key)?;
        let alias = match self.table.get(key.0) {
            TypeEntry::Concrete(Ty::Named(..)) => key.0,
            _ => self.progress[..at].last()?.0,
        };
        match self.table.get(alias) {
            TypeEntry::Concrete(Ty::Named(name, inner)) if alias == key.0 || *inner == key.0 => {
                Some(name.clone())
            }
            _ => None,
        }
    }

    /// Canonicalize and return an owned SNode. Looks up the arena-interned
    /// result from `canonicalize_child`. Use this when you need to
    /// inspect/transform the result (normalization helpers, expand_bounds
    /// pipeline).
    fn canonicalize(&mut self, ty_id: TyId, polarity: Polarity) -> SNode {
        let tyref = self.canonicalize_child(ty_id, polarity);
        self.arena[tyref].clone()
    }

    fn canonicalize_inner(&mut self, ty_id: TyId, polarity: Polarity) -> SNode {
        // Clone only the data we need: for variables, just the relevant bounds
        // Vec (Vec<TyId> ~ Vec<u32>, cheap); for concrete types, the Ty value.
        // This avoids cloning the unused bounds Vec for variables.
        if let Some(v) = self.table.get_var(ty_id) {
            if let Some(floor) = self.floor {
                let rep = self.rep(ty_id);
                if let Some(var) = self.below_floor(ty_id, rep, floor) {
                    self.outer.insert(rep, var);
                    return SNode::TyVar(rep.0);
                }
            }

            // Check if any bound (either polarity) is a concrete Named type.
            // Named bounds are injected by apply_type_annotation /
            // propagate_annotation_bounds for display purposes. Named bounds
            // survive extrusion (they flow through link_extruded_var). Alias
            // display is polarity-agnostic, so check both lower and upper bounds.
            let named_bound = v
                .lower_bounds
                .iter()
                .chain(v.upper_bounds.iter())
                .copied()
                .find(|&b| matches!(self.table.get(b), TypeEntry::Concrete(Ty::Named(..))));

            if let Some(named_id) = named_bound {
                // Canonicalize through the Named entry directly. This
                // produces SNode::Named(name, canonicalize(inner)).
                return self.canonicalize(named_id, polarity);
            }

            // Track which polarities this variable is visited at, keyed on
            // the DSU representative so variables linked by `constrain_equal`
            // share their polarity information. Without this folding, a
            // let-bound param slot visited Neg and its body slot visited Pos
            // would each look polar-only and miss cooccurrence detection.
            let rep_id = self.rep(ty_id);
            self.var_polarities
                .entry(rep_id)
                .and_modify(|bits| *bits = bits.add(polarity))
                .or_insert_with(|| PolarityBits::default().add(polarity));

            if polarity == Positive {
                if let Some(op) = self.op_flowing_in(ty_id) {
                    return op;
                }
            }

            let is_cooccurring = self.cooccurring.contains(&rep_id);

            let bounds = self.class_bounds(ty_id, rep_id, polarity);

            // Filter out variable bounds: infer_expr links every expression
            // result to a pre-allocated expr-slot variable via
            // constrain_equal, creating cycles (A <: B <: A). These cyclic
            // variable bounds carry propagated information from the OPPOSITE
            // polarity (e.g., a parameter's lower bound `null` from `? null`
            // propagates to the expr-slot, which then appears as an upper
            // bound of the parameter). When the empty-fallback heuristic
            // expands the expr-slot's lower bounds, this opposite-polarity
            // information leaks in, causing incorrect types like
            // `null & ([string] | null)` instead of `[string] | null`.
            //
            // Only concrete bounds (from actual usage constraints like
            // `x + 1` → Number) are meaningful for canonicalization.
            let concrete_bounds: SmallVec<[TyId; 4]> = bounds
                .iter()
                .copied()
                .filter(|&b| {
                    !matches!(self.table.get(b), TypeEntry::Variable(_)) || self.outer_bound(b)
                })
                .collect();

            if is_cooccurring {
                // Co-occurring variable: preserve as TyVar alongside bounds.
                // This maintains polymorphism — the simplifier will remove
                // the variable later if it turns out to be polar-only in the
                // final SNode.
                if concrete_bounds.is_empty() {
                    // No concrete bounds in this polarity — just the variable.
                    return SNode::TyVar(rep_id.0);
                }
                let expanded = self.expand_bounds(&concrete_bounds, ty_id, polarity);
                match &expanded {
                    // Bounds expanded to nothing informative — just the variable.
                    SNode::TyVar(_) | SNode::Bottom => SNode::TyVar(rep_id.0),
                    _ => {
                        let var_ref = self.arena.intern(SNode::TyVar(rep_id.0));
                        let bounds_ref = self.arena.intern(expanded);
                        match polarity {
                            Positive => SNode::Union(vec![var_ref, bounds_ref]),
                            Negative => SNode::Intersection(vec![var_ref, bounds_ref]),
                        }
                    }
                }
            } else if concrete_bounds.is_empty() {
                // No concrete bounds — fall back to expanding all bounds, but
                // first drop self-edges (bounds whose DSU representative matches
                // the current variable's). Self-edges arise from the
                // `constrain_equal` bidirectional linking between name slots,
                // expr slots, and let-binding intermediates; expanding them
                // recursively falls to the empty-bounds fallback on the inner
                // variable, which leaks the outer variable's opposite-polarity
                // lower bound (`null` from `? null`) into the outer Neg
                // position as `null & a`. Dropping same-rep bounds keeps only
                // genuinely-different classes (e.g. extruded polymorphic
                // instances) in the expansion.
                let non_self_bounds: SmallVec<[TyId; 4]> = bounds
                    .iter()
                    .copied()
                    .filter(|&b| self.rep(b) != rep_id)
                    .collect();
                self.expand_bounds(&non_self_bounds, ty_id, polarity)
            } else {
                // Has concrete bounds — use only those to avoid the
                // opposite-polarity leakage from expr-slot variables.
                self.expand_bounds(&concrete_bounds, ty_id, polarity)
            }
        } else {
            let ty = match self.table.get(ty_id) {
                TypeEntry::Concrete(ty) => ty.clone(),
                _ => unreachable!(),
            };
            self.canonicalize_concrete(ty_id, &ty, polarity)
        }
    }

    /// The operator whose result `id` is: the result itself, one flowing
    /// into it (a lower bound), or one reaching it through variables with
    /// no lower bounds of their own. Var-var bounds are recorded on the
    /// lower side only (`r <: u` as `r`'s upper bound), so those are found
    /// as they are added (`TypeStorage::op_inflow`).
    fn op_flowing_in(&mut self, id: TyId) -> Option<SNode> {
        let table = self.table;
        let is_result =
            |id: TyId| table.op_results.contains_key(&id) || table.merge_results.contains_key(&id);
        let mut current = id;
        // A chain of slots each holding just the next (`x = e`): bounded,
        // as a cycle of them would be one class.
        for _ in 0..MAX_SLOT_CHAIN {
            if is_result(current) {
                return self.op_result_from(id, current);
            }
            let v = table.get_var(current)?;
            if let Some(result) = v.lower_bounds.iter().copied().find(|&l| is_result(l)) {
                return self.op_result_from(id, result);
            }
            match v.lower_bounds[..] {
                [] => {
                    let result = *table.op_inflow.get(&current)?;
                    return self.op_result_from(id, result);
                }
                [single] if table.get_var(single).is_some() => current = single,
                _ => return None,
            }
        }
        None
    }

    /// `op_result` of `result`, reached from `id`. A display that shows the
    /// result's own bounds instead (`r <: number`) shows them at `id` too,
    /// whose bounds don't have them.
    fn op_result_from(&mut self, id: TyId, result: TyId) -> Option<SNode> {
        let shown = self.op_result(result);
        if shown.is_some() || result == id {
            return shown;
        }
        Some(self.canonicalize(result, Positive))
    }

    /// `id`'s own bounds at `polarity`.
    fn own_bounds(&self, id: TyId, polarity: Polarity) -> SmallVec<[TyId; 4]> {
        let Some(v) = self.table.get_var(id) else {
            return SmallVec::new();
        };
        match (polarity, self.mode) {
            (Positive, _) => v.lower_bounds.iter().copied().collect(),
            // A display shows the generic type: instantiation links
            // lead to use sites.
            (Negative, CanonMode::Display) => self
                .table
                .upper_bounds_below(id, 0)
                .iter()
                .copied()
                .collect(),
            (Negative, CanonMode::Export) => v.upper_bounds.iter().copied().collect(),
        }
    }

    /// The bounds at `polarity` of `id` and of the variables `constrain_equal`
    /// linked it to (class `rep`). They are one type, but a constraint is
    /// recorded on whichever member it reached: a narrowed let-binding's
    /// name slot gets the bounds its branch adds, while a param flows into
    /// the binding's expression slot (`x: a: let v = if x then a else
    /// null; in if v != null then v.foo else 0`).
    fn class_bounds(&mut self, id: TyId, rep: TyId, polarity: Polarity) -> SmallVec<[TyId; 4]> {
        let own = self.own_bounds(id, polarity);
        let Some(v) = self.table.get_var(id) else {
            return own;
        };
        let linked = v
            .upper_bounds
            .iter()
            .any(|&b| b != id && self.table.get_var(b).is_some() && self.equiv.find(b) == rep);
        if !linked {
            return own;
        }

        if let Some(class) = self.class_bounds.get(&(rep, polarity)) {
            return class.clone().unwrap_or(own);
        }
        let mut bounds = own.clone();
        let mut seen: FxHashSet<TyId> = FxHashSet::default();
        seen.insert(id);
        let mut todo = vec![id];
        while let Some(member) = todo.pop() {
            let Some(v) = self.table.get_var(member) else {
                continue;
            };
            // Equal members are linked both ways, so the class is connected
            // through upper bounds alone.
            let linked: SmallVec<[TyId; 4]> = v
                .upper_bounds
                .iter()
                .copied()
                .filter(|&b| self.table.get_var(b).is_some())
                .collect();
            for b in linked {
                if self.rep(b) != rep || !seen.insert(b) {
                    continue;
                }
                todo.push(b);
                bounds.extend(self.own_bounds(b, polarity));
            }
        }
        // Lower bounds reach every member through the links, so only a
        // narrowing splits them; merging costs. Upper bounds stay on the
        // member they were added to: links are upper bounds only. Local
        // schemes and exports need them all, as their uses see only the
        // scheme; displays skip the merge.
        let split = (polarity == Negative
            && (self.floor.is_some() || self.mode == CanonMode::Export))
            || seen.iter().any(|m| self.table.narrowed.contains(m));
        if !split {
            self.class_bounds.insert((rep, polarity), None);
            return own;
        }
        self.class_bounds
            .insert((rep, polarity), Some(bounds.clone()));
        bounds
    }

    /// Whether variable bound `b` belongs to the enclosing scope of a local
    /// scheme: a type the scheme keeps.
    fn outer_bound(&mut self, b: TyId) -> bool {
        let Some(floor) = self.floor else {
            return false;
        };
        let rep = self.rep(b);
        self.below_floor(b, rep, floor).is_some()
    }

    /// Whether `m` is a variable of the enclosing scope (`floor`): a fixed
    /// type to the scheme, never filler.
    fn is_outer(&self, m: &SNode) -> bool {
        matches!(m, SNode::TyVar(var) if self.outer.contains_key(&TyId(*var)))
    }

    /// Whether `m` is filler in a union at `polarity`. A variable is kept
    /// at negative polarity: dropping it would narrow what a function
    /// accepts (`(a | int) -> int` is not `int -> int`).
    fn drops_union_member(&self, m: &SNode, polarity: Polarity) -> bool {
        if polarity == Negative && matches!(m, SNode::TyVar(_)) {
            return false;
        }
        if self.is_outer(m) {
            return false;
        }
        should_drop_filler(m, &self.cooccurring, self.table.len())
    }

    /// Whether `m` is filler in a narrowing `Inter` at `polarity`. For
    /// display, in positive position a narrowed var reads as its narrowed
    /// type: `a & T` widens to `T`. Export keeps a co-occurring var, which
    /// links the narrowed value to its source.
    fn drops_inter_member(&self, m: &SNode, polarity: Polarity) -> bool {
        match (m, polarity, self.mode) {
            _ if self.is_outer(m) => false,
            (SNode::TyVar(_), Positive, CanonMode::Display) => true,
            _ => should_drop_filler(m, &self.cooccurring, self.table.len()),
        }
    }

    /// How record intersections merge a var field: see `FieldVars`.
    fn field_vars_with<'s>(&self, cooccurring: &'s FxHashSet<TyId>) -> FieldVars<'s> {
        match self.mode {
            CanonMode::Display => FieldVars::Replace,
            CanonMode::Export => FieldVars::Keep(cooccurring),
        }
    }

    /// `factor_shared_from_intersection` for display; export keeps the
    /// intersection as is.
    fn factor_shared(&mut self, members: Vec<SNode>) -> Vec<SNode> {
        match self.mode {
            CanonMode::Display => factor_shared_from_intersection(&mut self.arena, members),
            CanonMode::Export => members,
        }
    }

    /// Expand bounds of a variable into a union (positive) or intersection (negative).
    ///
    /// Shared logic for both polarities:
    /// 1. Canonicalize each bound at the given polarity
    /// 2. Flatten nested composites (union or intersection)
    /// 3. Filter bare TyVar and Bottom members
    /// 4. Normalize: tautology removal (positive) or attrset merging + contradiction
    ///    detection (negative)
    /// 5. Build result: single element, or Union/Intersection wrapper
    ///
    /// In positive position with no concrete lower bounds, a display heuristic
    /// checks for atom-only upper bounds — `ret <: Number` becomes `number`
    /// rather than a bare type variable.
    fn expand_bounds(&mut self, bounds: &[TyId], var_id: TyId, polarity: Polarity) -> SNode {
        // 0. Dedup TyId bounds before canonicalization. Different TyIds can
        //    canonicalize to the same SNode, but duplicate TyIds always do.
        //    Deduping here (cheap u32 comparison) is much faster than deduping
        //    SNode values later (structural tree comparison). The bounds
        //    lists are usually small and mostly pre-deduped by compact_scc_graph,
        //    but infer_root can add duplicates after the last compact pass.
        let bounds = if bounds.len() > 16 {
            let mut seen = FxHashSet::with_capacity_and_hasher(bounds.len(), Default::default());
            let deduped: Vec<TyId> = bounds
                .iter()
                .copied()
                .filter(|id| seen.insert(*id))
                .collect();
            deduped
        } else {
            bounds.to_vec()
        };
        let bounds = &bounds;

        // 1. Canonicalize each bound at the given polarity.
        // `bounds` is a slice from the caller's local variable (already cloned
        // from storage), so no borrow conflict with `&mut self`.
        let members: Vec<SNode> = bounds
            .iter()
            .map(|&b| self.canonicalize(b, polarity))
            .collect();

        // 2. Flatten nested composites.
        let flattened = match polarity {
            Positive => flatten_union(&self.arena, members),
            Negative => flatten_intersection(&self.arena, members),
        };

        // 3. Filter bare TyVar (uninformative in either position), Bottom
        //    (identity for union), and Top (identity for intersection).
        //    Cooccurring TyVars survive — see `should_drop_filler`.
        let concrete: Vec<SNode> = flattened
            .into_iter()
            .filter(|m| {
                self.is_outer(m) || !should_drop_filler(m, &self.cooccurring, self.table.len())
            })
            .collect();

        // 4. Polarity-specific normalization.
        let had_concrete = !concrete.is_empty();
        let concrete = match polarity {
            Positive => {
                let concrete = merge_complements(&mut self.arena, concrete);
                if is_tautology(&self.arena, &concrete) {
                    return SNode::Top;
                }
                let concrete = absorb_non_attrsets(&self.arena, concrete);
                // Absorb open attrsets subsumed by more general open attrsets.
                absorb_subsumed_union_members(concrete)
            }
            Negative => {
                let concrete = narrow_non_attrsets(&mut self.arena, concrete);
                // Merge multiple attrsets into one (intersection of records =
                // record with all fields).
                let cooccurring = std::mem::take(&mut self.cooccurring);
                let vars = self.field_vars_with(&cooccurring);
                let concrete = merge_attrset_intersection(&mut self.arena, concrete, vars);
                self.cooccurring = cooccurring;
                // Remove redundant negations: when an intersection contains a
                // concrete type T and Neg(S) where T and S are provably disjoint,
                // the negation adds no information. E.g. `{name: string} & ~null`
                // simplifies to `{name: string}` because attrsets are inherently
                // non-null. Only removes when the positive member has a known
                // constructor (not a TyVar).
                let concrete = remove_redundant_negations(&self.arena, concrete);
                // Contradiction detection: T ∧ ¬S = ⊥ when T ⊆ S.
                if has_type_contradiction(&self.arena, &concrete) {
                    return SNode::Bottom;
                }
                // Factor shared members from intersections of unions:
                // (A|C) & (B|C) = C | (A&B).
                self.factor_shared(concrete)
            }
        };

        // 5. Build the result.
        match concrete.len() {
            0 if had_concrete && polarity == Positive => {
                // Tautology removal emptied the vec — all concrete members
                // cancelled out (e.g. int | ~int). This is Top (any value).
                SNode::Top
            }
            0 => self.expand_bounds_empty_fallback(var_id, polarity),
            1 => concrete.into_iter().next().unwrap(),
            _ => match polarity {
                Positive => SNode::Union(
                    concrete
                        .into_iter()
                        .map(|ty| self.arena.intern(ty))
                        .collect(),
                ),
                Negative => SNode::Intersection(
                    concrete
                        .into_iter()
                        .map(|ty| self.arena.intern(ty))
                        .collect(),
                ),
            },
        }
    }

    /// Fallback when a variable has no concrete bounds in the given polarity.
    ///
    /// - **Positive**: check for atom-only upper bounds (primitives, negations of
    ///   primitives) as a display heuristic. `ret <: Number` becomes `number`
    ///   rather than a bare type variable. If no atom uppers, return TyVar.
    /// - **Negative**: if lower bounds exist (e.g. from a stub-declared union),
    ///   expand them at positive polarity. Unlike positive, all lower bounds are
    ///   used (not just atoms) because they represent explicitly declared types.
    ///   If no lower bounds, return a bare TyVar.
    fn expand_bounds_empty_fallback(&mut self, var_id: TyId, polarity: Polarity) -> SNode {
        if polarity == Negative {
            // When a variable in negative position (e.g. a function parameter) has
            // no upper bounds but does have lower bounds, those lower bounds
            // represent the declared type flowing in (typically from a stub like
            // `(int | string) -> bool` or `({name: string, ...} | ...) -> Derivation`).
            // Expand them at positive polarity to produce the declared union.
            //
            // This only fires when upper bounds are empty (no body usage constraints),
            // so genuinely generic params (like `x` in `x -> x`) still return TyVar
            // since both bounds are empty.
            //
            // Default values (`{ x ? d }`, `s.a or d`) are skipped: a
            // fallback value is not a declared type. Expanding it would
            // collapse cross-file callers (e.g. `{ x ? null }: toString x`
            // rejecting `bake { x = ["v"]; }`).
            //
            // Not in signatures: lower bounds say what flows in elsewhere,
            // not what the param accepts (`x` in `[ x { a = 1; } ]`).
            if self.mode == CanonMode::Export {
                return SNode::TyVar(self.rep(var_id).0);
            }
            if let Some(v) = self.table.get_var(var_id) {
                let declared: Vec<TyId> = v
                    .lower_bounds
                    .iter()
                    .copied()
                    .filter(|&lb| !self.table.is_default_value(lb))
                    .collect();
                if !declared.is_empty() {
                    return self.expand_bounds(&declared, var_id, Positive);
                }
            }
            return SNode::TyVar(self.rep(var_id).0);
        }

        // Positive position: look for atom-only upper bounds. Not in a
        // signature: a value bounded by `number` may be an `int`.
        if self.mode == CanonMode::Export {
            return SNode::TyVar(self.rep(var_id).0);
        }
        if let Some(v) = self.table.get_var(var_id) {
            let atom_uppers: Vec<TyId> = v
                .upper_bounds
                .iter()
                .copied()
                .filter(|&ub| match self.table.get(ub) {
                    TypeEntry::Concrete(Ty::Primitive(_) | Ty::StrLit(_)) => true,
                    TypeEntry::Concrete(Ty::Neg(inner)) => {
                        matches!(
                            self.table.get(*inner),
                            TypeEntry::Concrete(Ty::Primitive(_) | Ty::StrLit(_))
                        )
                    }
                    _ => false,
                })
                .collect();
            if !atom_uppers.is_empty() {
                return self.expand_bounds(&atom_uppers, var_id, Negative);
            }
        }
        SNode::TyVar(self.rep(var_id).0)
    }

    fn lit_origin(&self, ty_id: TyId) -> LitOrigin {
        match self.table.is_value_lit(ty_id) {
            true => LitOrigin::Value,
            false => LitOrigin::Declared,
        }
    }

    fn canonicalize_concrete(&mut self, ty_id: TyId, ty: &Ty<TyId>, polarity: Polarity) -> SNode {
        match ty {
            Ty::Primitive(p) => SNode::Primitive(*p),
            Ty::Top => SNode::Top,
            Ty::Bottom => SNode::Bottom,
            // A string literal expression's type is shown as `string`.
            Ty::StrLit(_)
                if self.value_lits == ValueLits::Widened && self.table.is_value_lit(ty_id) =>
            {
                SNode::Primitive(PrimitiveTy::String)
            }
            Ty::StrLit(text) => SNode::StrLit(text.clone(), self.lit_origin(ty_id)),
            Ty::TyVar(x) => SNode::TyVar(self.rep(TyId(*x)).0),
            // Structural children use canonicalize_child to get shared TyRefs.
            Ty::List(elem) => SNode::List(self.canonicalize_child(*elem, polarity)),
            Ty::Lambda { param, body } => {
                let c_param = self.canonicalize_child(*param, polarity.flip());
                let c_body = self.canonicalize_child(*body, polarity);
                SNode::Lambda {
                    param: c_param,
                    body: c_body,
                }
            }
            Ty::AttrSet(attr) => {
                let mut new_fields = lang_ty::FieldMap::new();
                for (k, &v) in &attr.fields {
                    new_fields.insert(k.clone(), self.canonicalize_child(v, polarity));
                }
                let dyn_ty = attr.dyn_ty.map(|d| self.canonicalize_child(d, polarity));
                // A default flows into its field: flipped like a lambda param.
                let failed = std::mem::take(&mut self.failed_defaults);
                let kept: Vec<_> = attr
                    .defaults()
                    .filter(|(_, v)| !failed.contains(v))
                    .collect();
                self.failed_defaults = failed;
                let defaults = kept
                    .into_iter()
                    .map(|(k, &v)| (k.clone(), self.canonicalize_child(v, polarity.flip())))
                    .collect();
                SNode::AttrSet(AttrSetTy {
                    fields: new_fields,
                    dyn_ty,
                    open: attr.open,
                    extras: lang_ty::Extras::new(attr.optional_fields().clone(), defaults),
                })
            }
            // Negation flips polarity: ¬T in positive position means T
            // appears in negative position (and vice versa). After
            // canonicalization the inner type may be a Union or Intersection
            // (from variable bound expansion), so we normalize via De Morgan.
            Ty::Neg(inner) => {
                let c_inner = self.canonicalize(*inner, polarity.flip());
                negate_output_ty(&mut self.arena, c_inner)
            }

            Ty::Pred(asserted) => SNode::Pred(self.canonicalize_child(*asserted, polarity)),

            // In positive position a Map over a record is shown as the mapped
            // record.
            Ty::Map { src, mapper, mods } => {
                let mods = *mods;
                let src = self.canonicalize_child(*src, polarity);
                let mapper = self.canonicalize_child(*mapper, polarity);
                let mapped = match polarity {
                    Positive => {
                        crate::mapped::map_output_record(&mut self.arena, src, mapper, mods)
                    }
                    Negative => None,
                };
                match mapped {
                    Some(record) => self.arena[record].clone(),
                    None => SNode::Map { src, mapper, mods },
                }
            }

            // In positive position a key operator over a record (or keys
            // with literal lower bounds) is shown rewritten.
            Ty::KeyOp(op) => {
                let out = op.map(|&arg| self.canonicalize_child(arg, polarity));
                let reduced = match (polarity, op) {
                    (Positive, &KeyOp::Record { keys, .. }) => {
                        crate::key_ops::lower_record_keys(self.table, keys).and_then(|keys| {
                            crate::key_ops::reduce_output_key_op(&mut self.arena, &out, Some(keys))
                        })
                    }
                    (Positive, _) => {
                        crate::key_ops::reduce_output_key_op(&mut self.arena, &out, None)
                    }
                    (Negative, _) => None,
                };
                match reduced {
                    Some(reduced) => self.arena[reduced].clone(),
                    None => SNode::KeyOp(out),
                }
            }

            // Named: canonicalize the inner type and wrap in SNode::Named.
            Ty::Named(name, inner) => {
                let inner = self.canonicalize_child(*inner, polarity);
                // Another instance of the alias being expanded: the
                // back-edge alone.
                if matches!(&self.arena[inner], SNode::Rec(rec) if rec == name) {
                    return self.arena[inner].clone();
                }
                SNode::Named(name.clone(), inner)
            }

            // A zero-copy reference to the imported arena, with what this
            // file's types bound its variables to.
            Ty::Frozen(frozen) => {
                let ext = self.canonicalize_frozen(frozen, polarity);
                self.arena[ext].clone()
            }

            // Intersection: canonicalize both members and flatten/normalize
            // using the same logic as variable bound expansion.
            Ty::Inter(..) => {
                let chain = self.set_op_chain(ty_id);
                let members = chain
                    .iter()
                    .map(|&m| self.canonicalize_inter_member(m, polarity))
                    .collect();
                let members = flatten_intersection(&self.arena, members);
                // `⊥` absorbs: a contradictory narrowing (`a & int & ~int`)
                // must not fall back to its var.
                if members.contains(&SNode::Bottom) {
                    return SNode::Bottom;
                }
                // In a local scheme a var nothing flows into is `⊥`, which
                // absorbs too.
                if self.floor.is_some()
                    && polarity == Positive
                    && members.iter().any(|m| {
                        matches!(m, SNode::TyVar(_)) && self.drops_inter_member(m, polarity)
                    })
                {
                    return SNode::Bottom;
                }
                // Filter bare TyVar, Bottom, and Top. Keep all members
                // around for fallback if every concrete member is filtered out.
                // See `drops_inter_member`.
                let all_members = members.clone();
                let concrete: Vec<SNode> = members
                    .into_iter()
                    .filter(|m| !self.drops_inter_member(m, polarity))
                    .collect();
                // Check for contradictions in all polarities for Inter types.
                // Unlike variable-bound intersections (negative polarity only),
                // Inter types from narrowing can appear in either polarity and
                // may contain contradictions like String ∧ Int = ⊥.
                //
                // When a contradiction is detected and one member is a variable,
                // retry with the variable expanded at the opposite polarity.
                // This handles narrowing patterns like Inter(param_var, ~Null)
                // where the param's positive expansion only contains the default
                // (`null` from `? null`), but the upper bounds (negative polarity)
                // capture the full type (`string | null`). Without the retry,
                // `null & ~null` falsely produces Bottom.
                let concrete = if has_type_contradiction(&self.arena, &concrete) {
                    let is_var = |m: TyId| matches!(self.table.get(m), TypeEntry::Variable(_));
                    let retry = self.mode == CanonMode::Display && chain.iter().any(|&m| is_var(m));

                    if retry {
                        // Re-canonicalize variable members at the flipped polarity.
                        // Non-variable members reuse the cached result (O(1)).
                        let retry_members = chain
                            .iter()
                            .map(|&m| match is_var(m) {
                                true => self.canonicalize(m, polarity.flip()),
                                false => self.canonicalize(m, polarity),
                            })
                            .collect();
                        let retry_members = flatten_intersection(&self.arena, retry_members);
                        let retry_concrete: Vec<SNode> = retry_members
                            .into_iter()
                            .filter(|m| !self.drops_inter_member(m, polarity))
                            .collect();
                        // Distribute negations into unions before re-checking.
                        let retry_concrete =
                            simplify_union_neg_intersection(&mut self.arena, retry_concrete);
                        if has_type_contradiction(&self.arena, &retry_concrete) {
                            return SNode::Bottom;
                        }
                        retry_concrete
                    } else {
                        return SNode::Bottom;
                    }
                } else {
                    concrete
                };

                let had_concrete = !concrete.is_empty();
                let concrete = match polarity {
                    Positive => {
                        let c = remove_redundant_negations(&self.arena, concrete);
                        remove_tautological_pairs(&self.arena, c)
                    }
                    Negative => {
                        let c = narrow_non_attrsets(&mut self.arena, concrete);
                        let cooccurring = std::mem::take(&mut self.cooccurring);
                        let vars = self.field_vars_with(&cooccurring);
                        let c = merge_attrset_intersection(&mut self.arena, c, vars);
                        self.cooccurring = cooccurring;
                        remove_redundant_negations(&self.arena, c)
                    }
                };
                // Distribute negations into unions (handles cases that bypass
                // the contradiction retry path).
                let concrete = simplify_union_neg_intersection(&mut self.arena, concrete);
                let concrete = distribute_records_into_unions(&mut self.arena, concrete);
                // Factor shared members from intersections of unions:
                // (A|C) & (B|C) = C | (A&B).
                let concrete = self.factor_shared(concrete);
                let concrete = absorb_unions(&mut self.arena, concrete);
                match concrete.len() {
                    // Tautology removal emptied a non-empty vec in positive
                    // position — return Top.
                    0 if had_concrete && polarity == Positive => SNode::Top,
                    // All concrete members were filtered out. Fall back to
                    // the first member before filtering (a TyVar or Bottom).
                    0 => all_members.into_iter().next().unwrap_or(SNode::Bottom),
                    1 => concrete.into_iter().next().unwrap(),
                    _ => SNode::Intersection(
                        concrete
                            .into_iter()
                            .map(|ty| self.arena.intern(ty))
                            .collect(),
                    ),
                }
            }

            // Union: canonicalize both members and flatten/normalize.
            Ty::Union(..) => {
                let members = self
                    .set_op_chain(ty_id)
                    .into_iter()
                    .map(|m| self.canonicalize(m, polarity))
                    .collect();
                let members = flatten_union(&self.arena, members);
                if members.iter().any(|m| matches!(m, SNode::Top)) {
                    return SNode::Top;
                }
                let all_members = members.clone();
                let concrete: Vec<SNode> = members
                    .into_iter()
                    .filter(|m| !self.drops_union_member(m, polarity))
                    .collect();
                let had_concrete = !concrete.is_empty();
                let concrete = absorb_non_attrsets(&self.arena, concrete);
                let concrete = match polarity {
                    Positive if is_tautology(&self.arena, &concrete) => return SNode::Top,
                    _ => absorb_subsumed_union_members(concrete),
                };
                match concrete.len() {
                    // Tautology removal emptied a non-empty vec in positive
                    // position — return Top.
                    0 if had_concrete && polarity == Positive => SNode::Top,
                    0 => all_members.into_iter().next().unwrap_or(SNode::Bottom),
                    1 => concrete.into_iter().next().unwrap(),
                    _ => SNode::Union(
                        concrete
                            .into_iter()
                            .map(|ty| self.arena.intern(ty))
                            .collect(),
                    ),
                }
            }
        }
    }
}

/// Canonicalize a TyId into an SNode using only a TypeStorage reference.
/// This captures the type's canonical form at the current moment — before
/// use-site extrusions add concrete bounds back onto polymorphic variables.
pub fn canonicalize_standalone(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
) -> (SArena, SRef) {
    canonicalize_standalone_with_deadline(table, ty_id, polarity, None, None)
}

/// `canonicalize_standalone` with a choice of how value literals display.
pub(crate) fn canonicalize_standalone_lits(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
    value_lits: ValueLits,
) -> (SArena, SRef) {
    canonicalize_two_pass(table, ty_id, polarity, None, None, value_lits)
}

pub fn canonicalize_standalone_with_deadline(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
    deadline: Option<Instant>,
    cancel: Option<CancelCheck>,
) -> (SArena, SRef) {
    canonicalize_two_pass(table, ty_id, polarity, deadline, cancel, ValueLits::Widened)
}

fn canonicalize_two_pass(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
    deadline: Option<Instant>,
    cancel: Option<CancelCheck>,
    value_lits: ValueLits,
) -> (SArena, SRef) {
    let equiv = EquivDsu::from_storage(table);
    let (arena, ty, _) = canonicalize_two_pass_with(
        table,
        ty_id,
        polarity,
        deadline,
        cancel,
        value_lits,
        CanonMode::Display,
        equiv,
    );
    (arena, ty)
}

/// `canonicalize_standalone` for a declared type other files instantiate:
/// exact, so a narrowing keeps its var (`filter`'s `[a & t]`).
pub(crate) fn canonicalize_declared(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
) -> (SArena, SRef) {
    let equiv = EquivDsu::from_storage(table);
    let (arena, ty, _) = canonicalize_two_pass_with(
        table,
        ty_id,
        polarity,
        None,
        None,
        ValueLits::Exact,
        CanonMode::Export,
        equiv,
    );
    (arena, ty)
}

/// `canonicalize_standalone` reusing `equiv` across calls while inference
/// still grows `table`: a fresh DSU per call is O(storage), quadratic over
/// many names.
pub(crate) fn canonicalize_standalone_shared(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
    equiv: &mut EquivDsu,
) -> (SArena, SRef) {
    let mut shared = std::mem::take(equiv);
    shared.sync(table);
    let (arena, ty, shared) = canonicalize_two_pass_with(
        table,
        ty_id,
        polarity,
        None,
        None,
        ValueLits::Widened,
        CanonMode::Display,
        shared,
    );
    *equiv = shared;
    (arena, ty)
}

/// A local generic binding's type as a scheme: export canonicalization with
/// the variables below `floor` kept as themselves (returned), shared with
/// the enclosing scope. `operands` (its constraints' operands) are
/// canonicalized with it, sharing its variables; `trailing` ones too, but
/// after co-occurrence is detected, so they leave the type as it is.
pub(crate) fn canonicalize_local_scheme(
    table: &TypeStorage,
    ty_id: TyId,
    floor: u32,
    failed_defaults: &FxHashSet<TyId>,
    operands: &[(TyId, Polarity)],
    trailing: &[(TyId, Polarity)],
    equiv: &mut EquivDsu,
) -> LocalCanon {
    let mut shared = std::mem::take(equiv);
    shared.sync(table);
    let mut canon = Canonicalizer::new_with_equiv(table, shared)
        .with_value_lits(ValueLits::Exact)
        .with_mode(CanonMode::Export);
    canon.floor = Some(floor);
    canon.failed_defaults = failed_defaults.clone();
    let ty = canon.canonicalize_child(ty_id, Positive);
    let mut refs: Vec<SRef> = operands
        .iter()
        .map(|&(op, polarity)| canon.canonicalize_child(op, polarity))
        .collect();
    let cooccurring = canon.detected_cooccurring();
    if cooccurring.is_empty() {
        refs.extend(
            trailing
                .iter()
                .map(|&(op, polarity)| canon.canonicalize_child(op, polarity)),
        );
        *equiv = canon.equiv;
        return LocalCanon::renumbered(canon.arena, ty, refs, &canon.outer);
    }

    let mut canon2 = Canonicalizer::new_with_equiv(table, canon.equiv)
        .with_cooccurring(cooccurring)
        .with_value_lits(ValueLits::Exact)
        .with_mode(CanonMode::Export);
    canon2.floor = Some(floor);
    canon2.failed_defaults = std::mem::take(&mut canon.failed_defaults);
    let ty2 = canon2.canonicalize_child(ty_id, Positive);
    let refs = operands
        .iter()
        .chain(trailing)
        .map(|&(op, polarity)| canon2.canonicalize_child(op, polarity))
        .collect();
    *equiv = canon2.equiv;
    LocalCanon::renumbered(canon2.arena, ty2, refs, &canon2.outer)
}

/// A local binding's canonical type (`canonicalize_local_scheme`).
pub(crate) struct LocalCanon {
    pub(crate) arena: SArena,
    pub(crate) root: SRef,
    /// The constraint operands asked for, in the same arena.
    pub(crate) operands: Vec<SRef>,
    /// Variables of the enclosing scope: each scheme var standing for one,
    /// and the variable.
    pub(crate) outer: Vec<(u32, TyId)>,
}

impl LocalCanon {
    /// Vars numbered by first appearance, as in an export: storage ids
    /// would make equal schemes differ with the order of inference.
    fn renumbered(
        mut arena: SArena,
        root: SRef,
        operands: Vec<SRef>,
        outer: &FxHashMap<TyId, TyId>,
    ) -> Self {
        let roots: Vec<SRef> = std::iter::once(root).chain(operands).collect();
        let (roots, subs) = lang_ty::scheme::renumber_roots(&mut arena, &roots);
        let mut outer: Vec<(u32, TyId)> = outer
            .iter()
            .filter_map(|(rep, &var)| Some((*subs.get(&rep.0)?, var)))
            .collect();
        outer.sort_unstable();
        LocalCanon {
            arena,
            root: roots[0],
            operands: roots[1..].to_vec(),
            outer,
        }
    }
}

/// `canonicalize_two_pass` with a caller-owned DSU, handed back for reuse.
/// Building one is O(storage), so callers canonicalizing many types from
/// the same storage must share it or the total goes quadratic.
#[allow(clippy::too_many_arguments)]
fn canonicalize_two_pass_with(
    table: &TypeStorage,
    ty_id: TyId,
    polarity: Polarity,
    deadline: Option<Instant>,
    cancel: Option<CancelCheck>,
    value_lits: ValueLits,
    mode: CanonMode,
    equiv: EquivDsu,
) -> (SArena, SRef, EquivDsu) {
    // Two-pass strategy for co-occurring variable detection:
    // Pass 1: canonicalize normally, tracking variable polarities.
    // The DSU moves between passes — `equiv_pairs` is stable within this
    // call and Pass 2 benefits from Pass 1's path compression.
    let mut canon = Canonicalizer::new_with_equiv(table, equiv)
        .with_cancel(cancel.clone())
        .with_value_lits(value_lits)
        .with_mode(mode);
    if let Some(d) = deadline {
        canon = canon.with_deadline(d);
    }
    let ty = canon.canonicalize_child(ty_id, polarity);
    let cooccurring = canon.detected_cooccurring();

    if cooccurring.is_empty() {
        return (canon.arena, ty, canon.equiv);
    }

    // Pass 2: re-canonicalize preserving co-occurring variables.
    let mut canon2 = Canonicalizer::new_with_equiv(table, canon.equiv)
        .with_cooccurring(cooccurring)
        .with_cancel(cancel)
        .with_value_lits(value_lits)
        .with_mode(mode);
    if let Some(d) = deadline {
        canon2 = canon2.with_deadline(d);
    }
    let ty2 = canon2.canonicalize_child(ty_id, polarity);
    (canon2.arena, ty2, canon2.equiv)
}

// ==============================================================================
// Shared helpers
// ==============================================================================

/// Absorption: `A & (A | B)` is `A`. Drops each union member of an
/// intersection that has another of its members as an alternative.
fn absorb_unions(arena: &mut SArena, members: Vec<SNode>) -> Vec<SNode> {
    let refs: Vec<SRef> = members.iter().map(|m| arena.intern(m.clone())).collect();
    members
        .into_iter()
        .enumerate()
        .filter(|(i, member)| {
            let SNode::Union(alts) = member else {
                return true;
            };
            !refs
                .iter()
                .enumerate()
                .any(|(j, other)| j != *i && alts.contains(other))
        })
        .map(|(_, member)| member)
        .collect()
}

/// No intersection or negation anywhere at the top: an atom, a list, an
/// attrset, or a union of those. Functions are excluded: their upper bounds
/// carry use-site types (`apply = fn: args: fn args` would read `int -> never`).
fn is_plain(arena: &SArena, ty: &SNode) -> bool {
    match ty {
        SNode::Union(members) => members.iter().all(|&m| is_plain(arena, &arena[m])),
        SNode::Intersection(_) | SNode::Neg(_) | SNode::TyVar(_) => false,
        SNode::Top | SNode::Bottom | SNode::Lambda { .. } => false,
        _ => true,
    }
}

/// Negate an SNode, applying normalization rules:
///
/// 1. `¬(¬A)`        → `A`                              (double negation)
/// 2. `¬(A ∨ B ∨ …)` → `¬A ∧ ¬B ∧ …`                   (De Morgan)
/// 3. `¬(A ∧ B ∧ …)` → `¬A ∨ ¬B ∨ …`                   (De Morgan)
/// 4. Anything else   → `Neg(inner)`                     (wrap as-is)
///
/// Recurses on each member so nested structures are fully normalized.
/// Uses a for loop instead of `.map()` to avoid closure borrow issues
/// with the mutable arena reference.
fn negate_output_ty(arena: &mut SArena, inner: SNode) -> SNode {
    // Guard against stack overflow on deeply nested Union/Intersection trees
    // (De Morgan expansion recurses independently of canonicalize).
    lang_ast::stack::with_stack(|| match inner {
        // ¬(¬A) → A
        SNode::Neg(a) => arena[a].clone(),

        // ¬(A ∨ B ∨ …) → ¬A ∧ ¬B ∧ …
        SNode::Union(members) => {
            let mut new_members = Vec::with_capacity(members.len());
            for m in members {
                let child = arena[m].clone();
                let negated = negate_output_ty(arena, child);
                new_members.push(arena.intern(negated));
            }
            SNode::Intersection(new_members)
        }

        // ¬(A ∧ B ∧ …) → ¬A ∨ ¬B ∨ …
        SNode::Intersection(members) => {
            let mut new_members = Vec::with_capacity(members.len());
            for m in members {
                let child = arena[m].clone();
                let negated = negate_output_ty(arena, child);
                new_members.push(arena.intern(negated));
            }
            SNode::Union(new_members)
        }

        // Leaf or compound type that isn't union/intersection/neg — just wrap.
        other => SNode::Neg(arena.intern(other)),
    })
}

/// Merge union members `A ∧ T` and `A ∧ ¬T` into `A`, repeatedly:
/// `(a ∧ null) ∨ (a ∧ ¬null)` is `a`.
fn merge_complements(arena: &mut SArena, mut members: Vec<SNode>) -> Vec<SNode> {
    while let Some((i, j, rest)) = complement_pair(arena, &members) {
        members.swap_remove(j);
        members[i] = match rest.as_slice() {
            [single] => arena[*single].clone(),
            _ => SNode::Intersection(rest),
        };
    }
    members
}

/// Two intersections among `members` differing only in one `T` against
/// `¬T`, with their shared members.
fn complement_pair(arena: &SArena, members: &[SNode]) -> Option<(usize, usize, Vec<SRef>)> {
    let complement = |x: SRef, y: SRef| matches!(arena[y], SNode::Neg(inner) if inner == x);
    for (i, left) in members.iter().enumerate() {
        let SNode::Intersection(left) = left else {
            continue;
        };
        for (j, right) in members.iter().enumerate().skip(i + 1) {
            let SNode::Intersection(right) = right else {
                continue;
            };
            if left.len() != right.len() {
                continue;
            }
            let only_left: Vec<SRef> = left
                .iter()
                .filter(|m| !right.contains(m))
                .copied()
                .collect();
            let only_right: Vec<SRef> = right
                .iter()
                .filter(|m| !left.contains(m))
                .copied()
                .collect();
            let ([x], [y]) = (only_left.as_slice(), only_right.as_slice()) else {
                continue;
            };
            if !complement(*x, *y) && !complement(*y, *x) {
                continue;
            }
            let rest = left.iter().filter(|m| *m != x).copied().collect();
            return Some((i, j, rest));
        }
    }
    None
}

/// Whether union `members` holds some `T` and `¬T`: `T ∨ ¬T` is ⊤.
fn is_tautology(arena: &SArena, members: &[SNode]) -> bool {
    let negated = members.iter().filter_map(|m| match m {
        SNode::Neg(inner) => Some(&arena[*inner]),
        _ => None,
    });
    negated.into_iter().any(|n| members.iter().any(|m| m == n))
}

/// Remove tautological pairs from a union: `T ∨ ¬T` = ⊤.
/// When both a type and its negation appear, both are dropped since their
/// union is the top type and adds no information to the overall union.
///
/// Handles all constructor kinds — primitives, attrsets, lists, lambdas — by
/// checking structural equality between positive members and negated members.
/// For primitives, also handles subtype tautologies (Int ∨ ¬Int).
fn remove_tautological_pairs(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
    // Collect negated inner types (looked up from the arena).
    let negated_inner_refs: Vec<SRef> = members
        .iter()
        .filter_map(|m| match m {
            SNode::Neg(inner) => Some(*inner),
            _ => None,
        })
        .collect();
    let negated_inners: Vec<&SNode> = negated_inner_refs.iter().map(|&r| &arena[r]).collect();

    if negated_inners.is_empty() {
        return members;
    }

    // Collect positive (non-negated, non-TyVar, non-Bottom, non-Top) members.
    let positives: Vec<&SNode> = members
        .iter()
        .filter(|m| {
            !matches!(
                m,
                SNode::Neg(_) | SNode::TyVar(_) | SNode::Bottom | SNode::Top
            )
        })
        .collect();

    // Find tautological pairs: a positive member whose negation also appears.
    // T ∨ ¬T = ⊤ when T and the negated inner are structurally equal.
    let mut tautological_positives: SmallVec<[usize; 8]> = SmallVec::new();
    let mut tautological_negatives: SmallVec<[usize; 8]> = SmallVec::new();

    for (pi, pos) in positives.iter().enumerate() {
        for (ni, neg_inner) in negated_inners.iter().enumerate() {
            if pos == neg_inner {
                if !tautological_positives.contains(&pi) {
                    tautological_positives.push(pi);
                }
                if !tautological_negatives.contains(&ni) {
                    tautological_negatives.push(ni);
                }
            }
        }
    }

    if tautological_positives.is_empty() {
        return members;
    }

    // Remove both T and ¬T for each tautological pair.
    let mut pos_idx = 0;
    let mut neg_idx = 0;
    members
        .into_iter()
        .filter(|m| match m {
            SNode::Neg(_) => {
                let keep = !tautological_negatives.contains(&neg_idx);
                neg_idx += 1;
                keep
            }
            SNode::TyVar(_) | SNode::Bottom | SNode::Top => true,
            _ => {
                let keep = !tautological_positives.contains(&pos_idx);
                pos_idx += 1;
                keep
            }
        })
        .collect()
}

/// Absorb subsumed attrsets in a union. In a union `A | B`, open attrset A
/// subsumes open attrset B when:
/// - Both are open
/// - A has no dyn_ty (or A.dyn_ty == B.dyn_ty)
/// - Every required (non-optional) field of A also appears in B
///
/// This is exact: `A | B = A` when `B <: A` structurally. The common case is
/// `{ ... }` (open, no fields) absorbing any open attrset. Closed attrsets
/// are never absorbed because they assert "exactly these fields".
///
/// `string` likewise absorbs literal strings: `"a" | string` is `string`.
fn absorb_subsumed_union_members(members: Vec<SNode>) -> Vec<SNode> {
    let subsumed = mark_subsumed(&members);
    if !subsumed.contains(&true) {
        return members;
    }

    members
        .into_iter()
        .zip(subsumed)
        .filter_map(|(m, s)| (!s).then_some(m))
        .collect()
}

/// Flags members subsumed by another open attrset in the union, and literal
/// strings subsumed by `string`.
fn mark_subsumed(members: &[SNode]) -> Vec<bool> {
    let has_string = members
        .iter()
        .any(|m| matches!(m, SNode::Primitive(PrimitiveTy::String)));
    let mut subsumed: Vec<bool> = members
        .iter()
        .map(|m| has_string && matches!(m, SNode::StrLit(..)))
        .collect();

    // Only open attrsets take part (closed ones assert exact fields), so a
    // union of many closed records skips the pairwise scan.
    let open: SmallVec<[(usize, &AttrSetTy<SRef>); 8]> = members
        .iter()
        .enumerate()
        .filter_map(|(i, m)| match m {
            SNode::AttrSet(attr) if attr.open => Some((i, attr)),
            _ => None,
        })
        .collect();

    for &(i, a) in &open {
        if subsumed[i] {
            continue;
        }
        for &(j, b) in &open {
            if i == j || subsumed[j] {
                continue;
            }
            // A subsumes B when B <: A:
            // - A has no dyn_ty or same dyn_ty as B
            // - Every required field of A appears in B
            if (a.dyn_ty.is_none() || a.dyn_ty == b.dyn_ty)
                && a.fields
                    .keys()
                    .all(|k| a.is_optional(k) || b.fields.contains_key(k))
            {
                // B is more specific than A, so A absorbs B.
                subsumed[j] = true;
            }
        }
    }
    subsumed
}

/// Factor shared members from an intersection of unions using the distributive law:
/// `(A|C) & (B|C) = C | (A&B)`.
///
/// When intersection members are unions sharing common SNode members,
/// the shared members are factored out. For example, if `string` appears in
/// every union term, it gets extracted: `(string|X) & (string|Y) = string | (X&Y)`.
///
/// Algorithm:
/// 1. Partition intersection members into unions and non-unions
/// 2. If < 2 union members, return as-is (nothing to factor)
/// 3. Find SNode members present in ALL unions (set intersection)
/// 4. Remove shared members from each union, producing remainders
/// 5. Return `Union(shared..., Intersection(remainders..., non_unions...))`
fn factor_shared_from_intersection(arena: &mut SArena, members: Vec<SNode>) -> Vec<SNode> {
    let mut unions: SmallVec<[SmallVec<[SNode; 8]>; 4]> = SmallVec::new();
    let mut non_unions: SmallVec<[SNode; 8]> = SmallVec::new();

    for m in members {
        match m {
            SNode::Union(inner) => {
                unions.push(inner.into_iter().map(|r| arena[r].clone()).collect());
            }
            other => non_unions.push(other),
        }
    }

    if unions.len() < 2 {
        // Reassemble: put unions back as SNode::Union members alongside non-unions.
        let mut result = non_unions;
        for u in unions {
            match u.len() {
                0 => {}
                1 => result.push(u.into_iter().next().unwrap()),
                _ => result.push(SNode::Union(
                    u.into_iter().map(|ty| arena.intern(ty)).collect(),
                )),
            }
        }
        return result.into_vec();
    }

    // Find members present in ALL unions. Linear scan since N is typically 2-8.
    let mut shared: SmallVec<[SNode; 8]> = unions[0].clone();
    for u in &unions[1..] {
        shared.retain(|m| u.contains(m));
    }

    if shared.is_empty() {
        // No shared members — reassemble unchanged.
        let mut result = non_unions;
        for u in unions {
            result.push(SNode::Union(
                u.into_iter().map(|ty| arena.intern(ty)).collect(),
            ));
        }
        return result.into_vec();
    }

    // Remove shared members from each union, producing remainders.
    let remainders: SmallVec<[SNode; 8]> = unions
        .into_iter()
        .filter_map(|u| {
            let remainder: SmallVec<[SNode; 8]> =
                u.into_iter().filter(|m| !shared.contains(m)).collect();
            match remainder.len() {
                0 => None,
                1 => Some(remainder.into_iter().next().unwrap()),
                _ => Some(SNode::Union(
                    remainder.into_iter().map(|ty| arena.intern(ty)).collect(),
                )),
            }
        })
        .collect();

    // Build the factored result: shared | (remainders & non_unions)
    let mut shared_vec: SmallVec<[SNode; 8]> = shared;
    shared_vec.sort();

    // Build the intersection of remainders + non_unions.
    let mut intersection_parts: SmallVec<[SNode; 8]> = remainders;
    intersection_parts.extend(non_unions);
    // `~{ ... } | { a?: b, ... } & { c?: d, ... }` reads better merged.
    let intersection_parts: SmallVec<[SNode; 8]> =
        merge_attrset_intersection(arena, intersection_parts.into_vec(), FieldVars::Replace).into();

    if intersection_parts.is_empty() {
        // All union members were shared — result is just the shared union.
        match shared_vec.len() {
            1 => vec![shared_vec.into_iter().next().unwrap()],
            _ => vec![SNode::Union(
                shared_vec.into_iter().map(|ty| arena.intern(ty)).collect(),
            )],
        }
    } else {
        // Result is shared | intersection(remainders, non_unions).
        let intersection = match intersection_parts.len() {
            1 => intersection_parts.into_iter().next().unwrap(),
            _ => SNode::Intersection(
                intersection_parts
                    .into_iter()
                    .map(|ty| arena.intern(ty))
                    .collect(),
            ),
        };
        shared_vec.push(intersection);
        // Return as a single-element vec containing the final Union.
        // The caller (expand_bounds/canonicalize_concrete) will wrap in
        // Intersection if there are multiple members, but we've already
        // restructured into a Union, so return it as one element.
        vec![SNode::Union(
            shared_vec.into_iter().map(|ty| arena.intern(ty)).collect(),
        )]
    }
}

/// Check whether an intersection contains a contradictory pair.
///
/// Two kinds of contradictions:
/// 1. `T ∧ ¬S` where `T <: S` (subsumption). E.g. `Int ∧ ¬Number = ⊥`
///    because every Int is a Number. Note: `Number ∧ ¬Int` is NOT a
///    contradiction — Number includes Float, which is not Int.
/// 2. `T ∧ S` where `T` and `S` are provably disjoint. E.g. `Int ∧ String = ⊥`.
///
/// Examples:
/// - `int & ~int` → contradiction (Int <: Int, reflexive)
/// - `int & ~number` → contradiction (Int <: Number)
/// - `{name: string} & ~{name: string}` → contradiction (structural equality)
/// - `number & ~int` → NOT a contradiction (Number ⊄ Int)
/// - `int & ~null` → NOT a contradiction (disjoint, handled by redundant neg removal)
fn has_type_contradiction(arena: &SArena, members: &[SNode]) -> bool {
    // Collect positive (non-negated) and negated inner types.
    let mut positives: SmallVec<[&SNode; 8]> = SmallVec::new();
    let mut negated_inners: SmallVec<[&SNode; 8]> = SmallVec::new();

    for m in members {
        match m {
            SNode::Neg(inner) => negated_inners.push(&arena[*inner]),
            SNode::TyVar(_) | SNode::Bottom | SNode::Top => {}
            other => positives.push(other),
        }
    }

    // A contradiction exists when a positive type is a subtype of (or equal
    // to) a negated type: T ∧ ¬S = ⊥ iff T <: S. The previous check used
    // "not disjoint" which conflated overlap with subsumption — e.g. it would
    // incorrectly flag `Number ∧ ¬Int` as contradictory.
    for pos in &positives {
        for neg in &negated_inners {
            if is_output_subtype_or_equal(pos, neg) {
                return true;
            }
        }
    }

    // Also check for mutually disjoint positives: String ∧ Int = ⊥
    // because String and Int have no overlap.
    //
    // Optimization: disjointness is determined by constructor shape (Primitive,
    // AttrSet, List, Lambda, Opaque). Two non-primitive types with the same
    // shape are never disjoint, so if all positives share one non-primitive
    // shape, skip the O(n²) pairwise check entirely. This matters for files
    // like hackage-packages.nix where callPackage creates 19K+ Lambda
    // intersection members — all same shape, zero disjoint pairs.
    if positives.len() > 1 {
        let all_same_non_primitive = positives
            .windows(2)
            .all(|w| std::mem::discriminant(w[0]) == std::mem::discriminant(w[1]))
            && !matches!(positives[0], SNode::Primitive(_) | SNode::StrLit(..));

        if !all_same_non_primitive {
            for i in 0..positives.len() {
                for j in (i + 1)..positives.len() {
                    if are_output_types_disjoint(positives[i], positives[j]) {
                        return true;
                    }
                }
            }
        }
    }

    false
}

/// Check whether `sub` is a subtype of (or structurally equal to) `sup` in the
/// SNode representation. This is a conservative approximation — it returns
/// true only when the relationship is provable from constructor shape alone.
///
/// Used by `has_type_contradiction` to determine whether `T ∧ ¬S = ⊥`.
///
/// Handles:
/// - Primitive subtyping: `Int <: Number`, `Float <: Number`
/// - Structural equality for compound types (attrsets, lists, lambdas)
/// - Different constructors → not a subtype
fn is_output_subtype_or_equal(sub: &SNode, sup: &SNode) -> bool {
    match (sub, sup) {
        (SNode::Primitive(p1), SNode::Primitive(p2)) => p1 == p2 || p1.is_subtype_of(p2),
        (SNode::StrLit(..), SNode::Primitive(PrimitiveTy::String)) => true,
        // Same structural compound types → equal (conservative).
        (a, b) if a == b => true,
        // Different constructors or non-trivially-comparable → not a subtype.
        _ => false,
    }
}

/// Check whether two SNode values are provably disjoint (their intersection
/// is uninhabited). Delegates to the shared `are_shapes_disjoint` logic in
/// `lang_ty::disjoint`.
///
/// See `lang_ty::disjoint::are_shapes_disjoint` for the full disjointness rules.
fn are_output_types_disjoint(a: &SNode, b: &SNode) -> bool {
    // Collect field keys as sorted slices — avoids building a throwaway
    // BTreeMap<SmolStr, ()> just to check key membership.
    let a_keys: SmallVec<[SmolStr; 8]>;
    let b_keys: SmallVec<[SmolStr; 8]>;

    // A Map is a record whose keys are not known here.
    let no_optional = std::collections::BTreeSet::new();
    let map_shape = || ConstructorShape::AttrSet {
        field_keys: &[],
        open: true,
        optional: &no_optional,
    };

    let a_shape = match a {
        SNode::Primitive(p) => ConstructorShape::Primitive(*p),
        SNode::StrLit(text, _) => ConstructorShape::StrLit(text),
        SNode::KeyOp(KeyOp::Keys(_)) => ConstructorShape::Primitive(PrimitiveTy::String),
        SNode::Map { .. } | SNode::KeyOp(_) => map_shape(),
        SNode::AttrSet(attr) => {
            a_keys = attr.fields.keys().cloned().collect();
            ConstructorShape::AttrSet {
                field_keys: &a_keys,
                open: attr.open || attr.dyn_ty.is_some(),
                optional: attr.optional_fields(),
            }
        }
        SNode::List(_) => ConstructorShape::List,
        SNode::Lambda { .. } => ConstructorShape::Lambda,
        _ => ConstructorShape::Opaque,
    };

    let b_shape = match b {
        SNode::Primitive(p) => ConstructorShape::Primitive(*p),
        SNode::StrLit(text, _) => ConstructorShape::StrLit(text),
        SNode::KeyOp(KeyOp::Keys(_)) => ConstructorShape::Primitive(PrimitiveTy::String),
        SNode::Map { .. } | SNode::KeyOp(_) => map_shape(),
        SNode::AttrSet(attr) => {
            b_keys = attr.fields.keys().cloned().collect();
            ConstructorShape::AttrSet {
                field_keys: &b_keys,
                open: attr.open || attr.dyn_ty.is_some(),
                optional: attr.optional_fields(),
            }
        }
        SNode::List(_) => ConstructorShape::List,
        SNode::Lambda { .. } => ConstructorShape::Lambda,
        _ => ConstructorShape::Opaque,
    };

    are_shapes_disjoint(&a_shape, &b_shape)
}

/// Remove redundant negations from an intersection. When the intersection
/// contains a positive type `T` with a known constructor and `Neg(S)` where
/// `T` and `S` are provably disjoint, the negation is redundant because `T`
/// can never be `S` anyway.
///
/// Examples:
/// - `{name: string} & ~null` → `{name: string}` (attrset ≠ null)
/// - `[int] & ~string` → `[int]` (list ≠ string)
/// - `number & ~null` → `number` (number ≠ null)
///
/// Does NOT remove when the only positive members are TyVars — `a & ~null`
/// stays as-is because `a` could be null.
fn remove_redundant_negations(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
    // Check for positive members with known constructors (not TyVar/Bottom/Neg).
    // Use indices to avoid cloning — are_output_types_disjoint takes references.
    let has_concrete = members.iter().any(|m| {
        matches!(
            m,
            SNode::Primitive(_)
                | SNode::StrLit(..)
                | SNode::AttrSet(_)
                | SNode::List(_)
                | SNode::Lambda { .. }
        )
    });

    if !has_concrete {
        return members;
    }

    // Collect indices of concrete positive members to avoid cloning.
    let concrete_indices: SmallVec<[usize; 8]> = members
        .iter()
        .enumerate()
        .filter_map(|(i, m)| {
            matches!(
                m,
                SNode::Primitive(_)
                    | SNode::StrLit(..)
                    | SNode::AttrSet(_)
                    | SNode::List(_)
                    | SNode::Lambda { .. }
            )
            .then_some(i)
        })
        .collect();

    // Determine which members to keep. We can't filter in-place because the
    // filter closure needs to reference members by index.
    let keep: SmallVec<[bool; 16]> = members
        .iter()
        .map(|m| {
            if let SNode::Neg(inner) = m {
                // Keep this negation only if it's NOT disjoint from all concrete
                // positives. If it IS disjoint from every positive, it's redundant.
                !concrete_indices
                    .iter()
                    .all(|&i| are_output_types_disjoint(&members[i], &arena[*inner]))
            } else {
                true
            }
        })
        .collect();

    members
        .into_iter()
        .zip(keep)
        .filter_map(|(m, k)| k.then_some(m))
        .collect()
}

/// Simplify `(A | B) & ~T` by removing union members that are subtypes of `T`.
///
/// Distributes record members into unions: `(A | B) & R` is
/// `(A & R) | (B & R)`. `B & R` is empty when `B` and `R` are disjoint, and
/// `A & R` is `A` when `A` has every field `R` requires.
///
/// `{ rename: any, ... } & ({ name: string } | { name: string, rename: string })`
/// is `{ name: string, rename: string }`.
fn distribute_records_into_unions(arena: &mut SArena, members: Vec<SNode>) -> Vec<SNode> {
    let records: SmallVec<[SNode; 4]> = members
        .iter()
        .filter(|m| matches!(m, SNode::AttrSet(_)))
        .cloned()
        .collect();
    if records.is_empty() || !members.iter().any(|m| matches!(m, SNode::Union(_))) {
        return members;
    }

    let mut result: Vec<SNode> = Vec::with_capacity(members.len());
    let mut implied = vec![true; records.len()];
    let mut changed = false;

    for m in &members {
        let SNode::Union(alts) = m else {
            result.push(m.clone());
            continue;
        };

        let kept: Vec<SNode> = alts
            .iter()
            .map(|&alt| arena[alt].clone())
            .filter(|alt| !records.iter().any(|r| are_output_types_disjoint(alt, r)))
            .collect();
        changed |= kept.len() < alts.len();

        for (record, implied) in records.iter().zip(&mut implied) {
            *implied &= kept
                .iter()
                .all(|alt| has_required_fields(arena, alt, record));
        }

        match kept.len() {
            // An empty member empties the whole intersection.
            0 => return vec![SNode::Bottom],
            1 => result.push(kept.into_iter().next().unwrap()),
            _ => result.push(SNode::Union(
                kept.into_iter().map(|alt| arena.intern(alt)).collect(),
            )),
        }
    }

    // A record every surviving alternative already satisfies adds nothing.
    if implied.iter().any(|&i| i) {
        changed = true;
        result.retain(|m| {
            !records
                .iter()
                .zip(&implied)
                .any(|(record, &implied)| implied && m == record)
        });
    }

    match changed {
        // A negation left over from a union may now be implied.
        true => remove_redundant_negations(arena, result),
        false => members,
    }
}

/// Whether `alt` has every field the open record `required` asks for, each
/// at `any` or at the same type.
fn has_required_fields(arena: &SArena, alt: &SNode, required: &SNode) -> bool {
    let (SNode::AttrSet(alt), SNode::AttrSet(req)) = (alt, required) else {
        return false;
    };
    if !req.open || req.dyn_ty.is_some() {
        return false;
    }

    req.fields.iter().all(|(key, &ty)| {
        let Some(&alt_ty) = alt.get(key) else {
            return false;
        };
        let any = matches!(arena[ty], SNode::Top);
        !alt.is_optional(key) && (any || alt_ty == ty)
    })
}

/// Distributes the negation constraint into the union:
///   (A | B) & ~C  =  (A & ~C) | (B & ~C)
/// When `B <: C`, `B & ~C = Bottom`, so the result is `A & ~C`.
/// After filtering, `remove_redundant_negations` cleans up negations that
/// are disjoint from all remaining positives (e.g. `string & ~null → string`).
///
/// Examples:
/// - `(string | null) & ~null` → `string`
/// - `(int | float) & ~int` → `float`
fn simplify_union_neg_intersection(arena: &mut SArena, members: Vec<SNode>) -> Vec<SNode> {
    // Collect negated inner types (cloned to avoid borrowing arena during mutation).
    let negated_inners: SmallVec<[SNode; 4]> = members
        .iter()
        .filter_map(|m| match m {
            SNode::Neg(inner) => Some(arena[*inner].clone()),
            _ => None,
        })
        .collect();

    if negated_inners.is_empty() {
        return members;
    }

    // Check if any member is a Union.
    let has_union = members.iter().any(|m| matches!(m, SNode::Union(_)));
    if !has_union {
        // No unions to distribute into, but we can still try removing
        // redundant negations against concrete positives.
        return remove_redundant_negations(arena, members);
    }

    let mut result: Vec<SNode> = Vec::with_capacity(members.len());
    let mut changed = false;

    for m in &members {
        match m {
            SNode::Union(union_members) => {
                // Clone union members from arena to avoid borrow conflict.
                let inner_tys: Vec<SNode> =
                    union_members.iter().map(|&r| arena[r].clone()).collect();

                // Filter out union members that are subtypes of any negated type.
                let filtered: Vec<SNode> = inner_tys
                    .into_iter()
                    .filter(|um| {
                        !negated_inners
                            .iter()
                            .any(|neg| is_output_subtype_or_equal(um, neg))
                    })
                    .collect();

                if filtered.len() < union_members.len() {
                    changed = true;
                }

                match filtered.len() {
                    0 => result.push(SNode::Bottom),
                    1 => result.push(filtered.into_iter().next().unwrap()),
                    _ => {
                        let refs: Vec<_> =
                            filtered.into_iter().map(|ty| arena.intern(ty)).collect();
                        result.push(SNode::Union(refs));
                    }
                }
            }
            other => result.push(other.clone()),
        }
    }

    if changed {
        // Filter out Bottom members introduced by fully-consumed unions.
        let result: Vec<SNode> = result
            .into_iter()
            .filter(|m| !matches!(m, SNode::Bottom))
            .collect();
        // Re-run remove_redundant_negations: the simplified union may now
        // be a concrete type disjoint from the negation (e.g. string & ~null).
        remove_redundant_negations(arena, result)
    } else {
        result
    }
}

/// Drop union members covered by `~{ ... }` in the same union: in
/// `~{ ... } | null`, `null` is already a non-attrset. Other negations keep
/// their covered members (`int | ~null` says more than `~null`).
fn absorb_non_attrsets(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
    let any_attrset = members.iter().find_map(|m| match m {
        SNode::Neg(inner) if is_any_attrset(&arena[*inner]) => Some(&arena[*inner]),
        _ => None,
    });
    let Some(any_attrset) = any_attrset else {
        return members;
    };

    let covered: SmallVec<[bool; 8]> = members
        .iter()
        .map(|m| are_output_types_disjoint(m, any_attrset))
        .collect();

    members
        .into_iter()
        .zip(covered)
        .filter_map(|(m, c)| (!c).then_some(m))
        .collect()
}

/// In an intersection, narrow `~{ ... }` inside unions by a member `W` of
/// known constructors: `(X | ~{ ... }) & W` is `(X | N) & W`, where `N` is
/// the non-attrset part of `W`. So
/// `{ x: a, ... } & ({ y?: b, ... } | ~{ ... })` is `{ x: a, ... } & { y?: b, ... }`
/// and `({ a?: b, ... } | ~{ ... }) & ({ c: d, ... } | null)` factors to
/// `null | { a?: b, ... } & { c: d, ... }`.
fn narrow_non_attrsets(arena: &mut SArena, members: Vec<SNode>) -> Vec<SNode> {
    let Some(non_attrsets) = members.iter().find_map(|m| known_non_attrsets(arena, m)) else {
        return members;
    };

    members
        .into_iter()
        .map(|m| {
            let SNode::Union(union_members) = &m else {
                return m;
            };
            let is_non_attrset = |r: &SRef| matches!(&arena[*r], SNode::Neg(inner) if is_any_attrset(&arena[*inner]));
            if !union_members.iter().any(is_non_attrset) {
                return m;
            }

            let mut narrowed: Vec<SRef> = union_members
                .iter()
                .copied()
                .filter(|r| !is_non_attrset(r))
                .collect();
            for ty in &non_attrsets {
                let r = arena.intern(ty.clone());
                if !narrowed.contains(&r) {
                    narrowed.push(r);
                }
            }
            match narrowed.len() {
                1 => arena[narrowed[0]].clone(),
                _ => SNode::Union(narrowed),
            }
        })
        .collect()
}

/// The non-attrset members of `ty` if every member's constructor is known:
/// `[]` for a record, `[null]` for `{ c: d, ... } | null`.
fn known_non_attrsets(arena: &SArena, ty: &SNode) -> Option<Vec<SNode>> {
    let members: Vec<&SNode> = match ty {
        SNode::Union(refs) => refs.iter().map(|r| &arena[*r]).collect(),
        other => vec![other],
    };

    let mut non_attrsets = Vec::new();
    for m in members {
        match m {
            SNode::AttrSet(_) | SNode::Map { .. } => {}
            SNode::KeyOp(op) if op.is_record() => {}
            SNode::KeyOp(_) => non_attrsets.push(m.clone()),
            SNode::Primitive(_) | SNode::StrLit(..) | SNode::List(_) | SNode::Lambda { .. } => {
                non_attrsets.push(m.clone())
            }
            _ => return None,
        }
    }
    Some(non_attrsets)
}

/// `{ ... }`: every attrset.
fn is_any_attrset(ty: &SNode) -> bool {
    matches!(ty, SNode::AttrSet(attr) if attr.open && attr.fields.is_empty() && attr.dyn_ty.is_none())
}

/// Flatten a nested composite type (union or intersection) and deduplicate
/// members, keeping first occurrences in order.
/// `extract_nested` returns the inner members if the SNode is the matching
/// composite variant (Union or Intersection), or None for other variants.
/// Uses structural equality (not normalize_vars) so that distinct type variables
/// are preserved even if they'd normalize to the same index.
fn flatten_composite(
    arena: &SArena,
    members: Vec<SNode>,
    extract_nested: fn(&SNode) -> Option<&Vec<SRef>>,
) -> Vec<SNode> {
    /// Where a kept member comes from.
    enum Pick {
        Member(usize),
        Child(SRef),
    }

    // Hash dedup keeps this linear: a long list of records reaches here with
    // one (often identical) member per element. An `Import` hashes its
    // scheme by address, not by the scheme's caches.
    #[allow(clippy::mutable_key_type)]
    let mut seen: FxHashSet<&SNode> = FxHashSet::default();
    let mut picks: Vec<Pick> = Vec::with_capacity(members.len());
    for (i, m) in members.iter().enumerate() {
        let Some(inner) = extract_nested(m) else {
            if seen.insert(m) {
                picks.push(Pick::Member(i));
            }
            continue;
        };

        for &sub in inner {
            if seen.insert(&arena[sub]) {
                picks.push(Pick::Child(sub));
            }
        }
    }

    let mut members: Vec<Option<SNode>> = members.into_iter().map(Some).collect();
    picks
        .into_iter()
        .map(|pick| match pick {
            Pick::Member(i) => members[i].take().expect("each member picked once"),
            Pick::Child(sub) => arena[sub].clone(),
        })
        .collect()
}

/// Drop predicate for bare `TyVar` / `Bottom` / `Top` inside flattened
/// union/intersection members.
///
/// Bare `TyVar`s are uninformative as members of a composite — a free
/// variable in `A | α` contributes nothing the reader can act on — EXCEPT
/// when `α` is in `cooccurring`. Those variables are the bridge that
/// carries polymorphism through exported file signatures (SimpleSub §4):
/// the param side and body side of a function must share the same variable
/// id, so the body-side bare `TyVar` has to survive filtering. Dropping
/// them causes `let r = x; in r` to export as monomorphic.
///
/// In the single-pass `Collector` path, `cooccurring` is always empty, so
/// this behaves as an unconditional drop.
/// `storage_len` bounds the storage TyId namespace: a `TyVar` id at or above
/// it is an external var (frozen stub) that can never be cooccurring — same
/// guard as `EquivDsu::find`, without it a colliding external id would be
/// spuriously kept.
/// Memo key part for a sorted var set.
fn outside_key(vars: &[u32]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = rustc_hash::FxHasher::default();
    vars.hash(&mut hasher);
    hasher.finish()
}

/// The result of arithmetic `op` on known primitive operands.
fn ground_op(arena: &SArena, op: &lang_ty::OpTy<SRef>) -> Option<PrimitiveTy> {
    let ast_op = crate::operators::ast_op(op.kind)?;
    let prim = |arg: SRef| match &arena[arena.unwrap_named(arg)] {
        SNode::Primitive(prim) => Some(*prim),
        SNode::StrLit(..) => Some(PrimitiveTy::String),
        _ => None,
    };
    let (lhs, rhs) = (prim(op.args[0])?, prim(op.args[1])?);
    (crate::operators::overload_spec(ast_op).full_resolve)(&lhs, &rhs)
}

fn should_drop_filler(m: &SNode, cooccurring: &FxHashSet<TyId>, storage_len: usize) -> bool {
    match m {
        SNode::TyVar(n) => *n as usize >= storage_len || !cooccurring.contains(&TyId::from(*n)),
        SNode::Bottom | SNode::Top => true,
        _ => false,
    }
}

fn flatten_union(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
    flatten_composite(arena, members, |ty| match ty {
        SNode::Union(inner) => Some(inner),
        _ => None,
    })
}

fn flatten_intersection(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
    flatten_composite(arena, members, |ty| match ty {
        SNode::Intersection(inner) => Some(inner),
        _ => None,
    })
}

/// Merge multiple attrsets in an intersection into a single attrset.
/// The intersection of `{ foo: int }` and `{ bar: string }` is `{ foo: int, bar: string }`.
/// For overlapping fields, the field types are intersected.
/// How `merge_attrset_intersection` treats a field that is a bare var in one
/// record and something else in another.
#[derive(Debug, Clone, Copy)]
enum FieldVars<'s> {
    /// The other type replaces the var: a display shows what is known.
    Replace,
    /// The field is their intersection if the var co-occurs (is in the
    /// set): an export keeps it, which links the field to where its value
    /// is used.
    Keep(&'s FxHashSet<TyId>),
}

fn merge_attrset_intersection(
    arena: &mut SArena,
    members: Vec<SNode>,
    vars: FieldVars,
) -> Vec<SNode> {
    let mut attrsets: SmallVec<[AttrSetTy<SRef>; 4]> = SmallVec::new();
    let mut others: SmallVec<[SNode; 8]> = SmallVec::new();

    for m in members {
        match m {
            SNode::AttrSet(attr) => attrsets.push(attr),
            other => others.push(other),
        }
    }

    if attrsets.is_empty() {
        return others.into_vec();
    }

    // Merge all attrsets. For overlapping fields, if both have concrete types
    // that differ, produce an Intersection for that field: one of all the
    // types, as a chain of pairwise ones is as deep as there are records.
    let mut field_parts: lang_ty::FieldMap<SmallVec<[SRef; 2]>> = lang_ty::FieldMap::new();
    // Intersection of attrsets is open only if ALL inputs are open: a closed
    // attrset asserts "exactly these fields", so intersecting with it closes
    // the result.
    let mut all_open = true;
    let mut dyn_parts: SmallVec<[SRef; 2]> = SmallVec::new();

    for attr in &attrsets {
        all_open = all_open && attr.open;
        // Intersect dyn_ty values: if multiple attrsets have a dyn_ty, the
        // result's dyn_ty is the intersection of all of them.
        if let Some(new) = attr.dyn_ty {
            if dyn_parts[..] != [new] {
                dyn_parts.push(new);
            }
        }
        for (k, v) in &attr.fields {
            let Some(parts) = field_parts.get_mut(k) else {
                field_parts.insert(k.clone(), smallvec::smallvec![*v]);
                continue;
            };
            // Only a lone part can be a bare var.
            let replaced = match (&parts[..], vars) {
                (&[only], FieldVars::Replace) => matches!(arena[only], SNode::TyVar(_)),
                (&[only], FieldVars::Keep(kept)) => {
                    matches!(arena[only], SNode::TyVar(var) if !kept.contains(&TyId(var)))
                }
                _ => false,
            };
            if replaced {
                parts[0] = *v;
            } else if parts[..] != [*v] {
                parts.push(*v);
            }
        }
    }

    let mut intersect = |parts: SmallVec<[SRef; 2]>| match parts[..] {
        [only] => only,
        _ => arena.intern(SNode::Intersection(parts.into_vec())),
    };
    let merged_fields: lang_ty::FieldMap<SRef> = field_parts
        .into_iter()
        .map(|(name, parts)| (name, intersect(parts)))
        .collect();
    let merged_dyn = (!dyn_parts.is_empty()).then(|| intersect(dyn_parts));

    // A field is optional in the intersection only if it's optional in ALL
    // attrsets that contain it — intersection is the most restrictive.
    // One pass over the fields: a scan of every attrset per key is
    // O(fields × attrsets).
    let mut merged_optional: std::collections::BTreeSet<smol_str::SmolStr> = attrsets
        .iter()
        .flat_map(|attr| {
            attr.optional_fields()
                .iter()
                .filter(|key| attr.fields.contains_key(*key))
        })
        .cloned()
        .collect();
    if !merged_optional.is_empty() {
        for attr in &attrsets {
            for key in attr.fields.keys() {
                if !attr.is_optional(key) {
                    merged_optional.remove(key);
                }
            }
        }
    }

    // Defaults only matter where the field stays optional.
    let defaults = merged_optional
        .iter()
        .filter_map(|key| {
            let default = attrsets.iter().find_map(|attr| attr.default_of(key))?;
            Some((key.clone(), *default))
        })
        .collect();

    let merged = SNode::AttrSet(AttrSetTy {
        fields: merged_fields,
        dyn_ty: merged_dyn,
        open: all_open,
        extras: lang_ty::Extras::new(merged_optional, defaults),
    });

    others.push(merged);
    others.into_vec()
}

// ==============================================================================
// Collector — final canonicalization pass (after all inference is complete)
// ==============================================================================

pub(crate) struct Collector<'db> {
    ctx: CheckCtx<'db>,
    /// Set when the cancel hook fired during canonicalization.
    cancelled: bool,
    /// DSU shared by every `canonicalize_linked` call: storage is fixed once
    /// inference ends, and building one per call is O(storage).
    linked_equiv: RefCell<Option<EquivDsu>>,
}

impl<'db> Collector<'db> {
    pub fn new(ctx: CheckCtx<'db>) -> Self {
        Self {
            ctx,
            cancelled: false,
            linked_equiv: RefCell::new(None),
        }
    }

    /// Whether the cancel hook fired during `finalize_inference`.
    pub fn cancelled(&self) -> bool {
        self.cancelled
    }

    #[tracing::instrument(level = "info", skip_all, name = "canonicalize")]
    pub fn finalize_inference(&mut self, mode: InferenceMode) -> InferenceResult {
        let bailed_out = self.ctx.budget.bailed_out();
        if mode == InferenceMode::SignatureOnly {
            return self.finalize_signature_only();
        }

        let name_tys: Vec<_> = self
            .ctx
            .syntax
            .module
            .names()
            .map(|(name, _)| {
                let ty: TyId = (u32::from(name.into_raw())).into();
                (name, ty)
            })
            .collect();

        let name_cnt = self.ctx.syntax.module.names().len();
        let expr_cnt = self.ctx.syntax.module.exprs().len();
        let mut name_ty_map = ArenaMap::with_capacity(name_cnt);
        let mut expr_ty_map = ArenaMap::with_capacity(expr_cnt);

        // Create a Canonicalizer that borrows the type storage for this pass.
        // If inference bailed out (memory pressure), give canonicalization a
        // short budget (500ms) for essential name-level types.
        let canon_deadline = if bailed_out {
            Some(Instant::now() + std::time::Duration::from_millis(500))
        } else {
            None
        };
        // Create a Canonicalizer. Co-occurring variable detection happens via
        // the two-pass strategy in canonicalize_standalone (for early canonical
        // snapshots). For finalize_inference's shared canonicalizer, co-occurring
        // vars are detected per-standalone call; the shared canonicalizer here
        // uses normal expansion (names prefer early canonical, and expressions
        // are call-site results that don't need co-occurring preservation).
        let mut canon = Canonicalizer::new(&self.ctx.types.storage)
            .with_cancel(self.ctx.budget.cancel_check().cloned());
        if let Some(d) = canon_deadline {
            canon = canon.with_deadline(d);
        }

        let t_names = std::time::Instant::now();
        let mut late_canon_count = 0u32;
        for (name, ty) in name_tys {
            // A binding the budget abandoned is `any`: its slot holds only
            // part of its type.
            if self.ctx.display.abandoned.contains(&name) {
                name_ty_map.insert(name, canon.arena.intern(SNode::TyVar(0)));
                continue;
            }

            // Prefer the early-canonicalized type (captured before use-site
            // extrusion contaminated the bounds) over late canonicalization.
            let tyref =
                if let Some((early_arena, early_ty)) = self.ctx.display.early_canonical.get(name) {
                    if matches!(early_arena[*early_ty], SNode::TyVar(_)) {
                        // The early snapshot captured no type information (bare variable),
                        // likely because enclosing lambda parameter annotations hadn't
                        // propagated yet. Fall back to late canonicalization which sees
                        // the fully-constrained bounds — unless we bailed out, in which
                        // case use a degraded unconstrained type to avoid expensive
                        // canonicalization on degenerate type graphs.
                        if bailed_out {
                            canon.arena.intern(SNode::TyVar(0))
                        } else {
                            late_canon_count += 1;
                            canon.canonicalize_child(ty, Positive)
                        }
                    } else {
                        // Import the early-canonicalized type into the final arena.
                        let mut cache = FxHashMap::default();
                        import_from_arena(&mut canon.arena, early_arena, *early_ty, &mut cache)
                    }
                } else if bailed_out {
                    // When bailed out, use a degraded unconstrained type for names
                    // without an early-canonical snapshot. Late canonicalization can
                    // be very expensive on degenerate type graphs from partial inference.
                    canon.arena.intern(SNode::TyVar(0))
                } else {
                    late_canon_count += 1;
                    match self.ctx.syntax.module[name].kind {
                        // A param shows what it must be when nothing flows in.
                        NameKind::Param | NameKind::PatField => canon.canonicalize_required(ty),
                        _ => canon.canonicalize_child(ty, Positive),
                    }
                };
            name_ty_map.insert(name, tyref);
        }
        let names_elapsed = t_names.elapsed();
        if names_elapsed.as_millis() > 10 {
            log::info!(
                "  name canonicalization: {:.1}ms ({} names, {} late-canon, cache: {}, RSS: {:.0}MB)",
                names_elapsed.as_secs_f64() * 1000.0,
                name_cnt,
                late_canon_count,
                canon.cache.len(),
                super::infer::rss_mb(),
            );
        }

        // When inference bailed out, skip expression-level canonicalization.
        // It iterates over every expression in the module and can be very
        // expensive when the type graph has degenerate bounds from partial
        // inference. Name-level types (above) are sufficient for
        // hover/completion; expr-level types are mainly used for diagnostics
        // and inlay hints, which are less critical on bailed-out files.
        if !bailed_out {
            let t_exprs = std::time::Instant::now();
            let expr_tys: Vec<_> = self
                .ctx
                .syntax
                .module
                .exprs()
                .map(|(expr, _)| {
                    let ty = match self.ctx.display.scheme_refs.get(&expr) {
                        Some(&scheme) => scheme,
                        None => self.ctx.ty_for_expr(expr),
                    };
                    (expr, ty)
                })
                .collect();

            for (expr, ty) in expr_tys {
                // A lambda's display links its param to its body through
                // co-occurring vars, which the shared single-pass
                // canonicalizer drops (`x: f x` would read `a -> b`).
                let tyref = if matches!(self.ctx.syntax.module[expr], Expr::Lambda { .. }) {
                    self.canonicalize_linked(
                        &mut canon.arena,
                        ty,
                        canon_deadline,
                        CanonMode::Display,
                    )
                } else {
                    canon.canonicalize_child(ty, Positive)
                };
                expr_ty_map.insert(expr, tyref);
            }
            let exprs_elapsed = t_exprs.elapsed();
            if exprs_elapsed.as_millis() > 10 {
                log::info!(
                    "  expr canonicalization: {:.1}ms ({} exprs, cache: {}, RSS: {:.0}MB)",
                    exprs_elapsed.as_secs_f64() * 1000.0,
                    expr_cnt,
                    canon.cache.len(),
                    super::infer::rss_mb(),
                );
            }
        }

        let mut declared_ty_map = ArenaMap::default();
        for (&name, &ty) in &self.ctx.display.declared {
            declared_ty_map.insert(name, canon.canonicalize_child(ty, Positive));
        }

        // Cancelled results are discarded; skip the remaining work.
        if canon.cancelled {
            self.cancelled = true;
            return InferenceResult::empty();
        }

        // Display types: imports inlined.
        let mut renderer = Renderer::new(&canon.arena);
        let mut name_ty_map = rendered(&name_ty_map, &mut renderer, &canon.arena);
        let declared_ty_map = rendered(&declared_ty_map, &mut renderer, &canon.arena);
        let mut arena = renderer.finish();

        // Normalize type variable indices for name-level types.
        for (_, ty_ref) in name_ty_map.iter_mut() {
            *ty_ref = arena.normalize_vars(*ty_ref);
        }
        // Done interning: the result is shared read-only.
        arena.drop_index();

        let mut canon_arena = std::mem::take(&mut canon.arena);
        canon_arena.drop_index();
        let exprs = ExprTypes::new(
            Arc::new(canon_arena),
            expr_ty_map,
            self.ctx.syntax.module.entry_expr,
        );

        // Compute a co-occurring-aware type for the entry expression,
        // used as the cross-file signature (FileSignature). Uses the
        // standalone two-pass canonicalization which detects co-occurring
        // variables within this specific type graph.
        let signature = (!bailed_out).then(|| self.signature(canon_deadline));

        // The signature pass degrades silently when cancelled; re-poll so a
        // degraded signature is never returned as complete.
        let cancel = self.ctx.budget.cancel_check();
        if cancel.is_some_and(CancelCheck::is_cancelled) {
            self.cancelled = true;
            return InferenceResult::empty();
        }

        InferenceResult {
            arena: std::sync::Arc::new(arena),
            name_ty_map,
            exprs,
            declared_ty_map,
            signature,
            type_slots: self.ctx.types.storage.len(),
        }
    }

    /// Canonicalize only the file signature; name/expr maps stay empty.
    /// When bailed out there is no signature, matching `Full`.
    fn finalize_signature_only(&mut self) -> InferenceResult {
        let signature = (!self.ctx.budget.bailed_out()).then(|| self.signature(None));

        // Same re-poll as `finalize_inference`: never return a signature
        // degraded by cancellation.
        let cancel = self.ctx.budget.cancel_check();
        if cancel.is_some_and(CancelCheck::is_cancelled) {
            self.cancelled = true;
            return InferenceResult::empty();
        }

        InferenceResult {
            arena: std::sync::Arc::new(TypeArena::new()),
            name_ty_map: ArenaMap::new(),
            exprs: ExprTypes::default(),
            declared_ty_map: ArenaMap::new(),
            signature,
            type_slots: self.ctx.types.storage.len(),
        }
    }

    /// The entry expression's type as other files import it: two-pass
    /// (co-occurrence-aware) canonicalization, so cross-file function types
    /// stay polymorphic.
    fn signature(&self, deadline: Option<Instant>) -> Owned<SNode> {
        let entry_ty = self.ctx.ty_for_expr(self.ctx.syntax.module.entry_expr);
        let mut arena = SArena::new();
        let linked = self.canonicalize_linked(&mut arena, entry_ty, deadline, CanonMode::Export);
        let linked = widen_param_lits(&mut arena, linked, Under::Value, &mut FxHashMap::default());
        let root = arena.normalize_vars(linked);
        Owned::new(Arc::new(arena), root).compact()
    }

    /// Two-pass (co-occurrence-aware) canonicalization of `ty` at positive
    /// polarity, imported into `arena`. Display types are also simplified.
    fn canonicalize_linked(
        &self,
        arena: &mut SArena,
        ty: TyId,
        deadline: Option<Instant>,
        mode: CanonMode,
    ) -> SRef {
        let storage = &self.ctx.types.storage;
        let equiv = self
            .linked_equiv
            .take()
            .unwrap_or_else(|| EquivDsu::from_storage(storage));
        // Widening value literals is a display heuristic; importers need them exact.
        let value_lits = match mode {
            CanonMode::Display => ValueLits::Widened,
            CanonMode::Export => ValueLits::Exact,
        };
        let (mut src_arena, mut src_ref, equiv) = canonicalize_two_pass_with(
            storage,
            ty,
            Positive,
            deadline,
            self.ctx.budget.cancel_check().cloned(),
            value_lits,
            mode,
            equiv,
        );
        self.linked_equiv.replace(Some(equiv));
        if mode == CanonMode::Display {
            src_ref = simplify(&mut src_arena, src_ref);
        }
        let mut import_cache = FxHashMap::default();
        import_from_arena(arena, &src_arena, src_ref, &mut import_cache)
    }
}

/// Where a node sits in an exported type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Under {
    /// Reached without passing a function's parameter.
    Value,
    /// Under a function's parameter.
    Param,
}

/// `ty` with value literals under a function's parameter widened to
/// `string`: what a file passes to its arguments is rarely what an
/// importer checks, and keeping each literal costs a node.
fn widen_param_lits(
    arena: &mut SArena,
    ty: SRef,
    under: Under,
    memo: &mut FxHashMap<(SRef, Under), SRef>,
) -> SRef {
    if let Some(&done) = memo.get(&(ty, under)) {
        return done;
    }
    let node = arena[ty].clone();
    let widened = match (&node, under) {
        (SNode::StrLit(_, LitOrigin::Value), Under::Param) => {
            arena.intern(SNode::Primitive(PrimitiveTy::String))
        }
        (SNode::Import(..), _) => ty,
        // Widening can make members alike.
        (SNode::Union(members), _) => {
            let mut seen = FxHashSet::default();
            let members: Vec<SRef> = members
                .iter()
                .map(|&m| lang_ty::stack::with_stack(|| widen_param_lits(arena, m, under, memo)))
                .filter(|&m| seen.insert(m))
                .collect();
            match members[..] {
                [only] => only,
                _ => arena.intern(SNode::Union(members)),
            }
        }
        (SNode::Lambda { param, body }, _) => {
            let (param, body) = (*param, *body);
            let param =
                lang_ty::stack::with_stack(|| widen_param_lits(arena, param, Under::Param, memo));
            let body = lang_ty::stack::with_stack(|| widen_param_lits(arena, body, under, memo));
            arena.intern(SNode::Lambda { param, body })
        }
        _ => {
            let mapped = node.map_children(&mut |child| {
                lang_ty::stack::with_stack(|| widen_param_lits(arena, child, under, memo))
            });
            arena.intern(mapped)
        }
    };
    memo.insert((ty, under), widened);
    widened
}

/// `map`'s types of `arena`, rendered.
fn rendered<K>(
    map: &ArenaMap<la_arena::Idx<K>, SRef>,
    renderer: &mut Renderer,
    arena: &SArena,
) -> ArenaMap<la_arena::Idx<K>, TyRef> {
    map.iter()
        .map(|(k, &ty)| (k, renderer.render(arena, ty)))
        .collect()
}

// ==============================================================================
// Tests — normalization helpers
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use lang_ty::{s_ty, PrimitiveTy};

    fn int() -> SNode {
        SNode::Primitive(PrimitiveTy::Int)
    }
    fn string() -> SNode {
        SNode::Primitive(PrimitiveTy::String)
    }
    fn bool_() -> SNode {
        SNode::Primitive(PrimitiveTy::Bool)
    }
    fn float() -> SNode {
        SNode::Primitive(PrimitiveTy::Float)
    }
    fn null() -> SNode {
        SNode::Primitive(PrimitiveTy::Null)
    }
    fn number() -> SNode {
        SNode::Primitive(PrimitiveTy::Number)
    }
    fn path() -> SNode {
        SNode::Primitive(PrimitiveTy::Path)
    }

    /// Helper: create an SNode::Neg with an arena-interned inner.
    fn neg(arena: &mut SArena, inner: SNode) -> SNode {
        SNode::Neg(arena.intern(inner))
    }

    /// Helper: create an SNode::Union with arena-interned members.
    fn union(arena: &mut SArena, members: Vec<SNode>) -> SNode {
        SNode::Union(members.into_iter().map(|m| arena.intern(m)).collect())
    }

    /// Helper: create an SNode::Intersection with arena-interned members.
    fn isect(arena: &mut SArena, members: Vec<SNode>) -> SNode {
        SNode::Intersection(members.into_iter().map(|m| arena.intern(m)).collect())
    }

    // -- should_drop_filler tests ---------------------------------------------

    /// `cooccurring` holds storage TyIds, but a `TyVar` in canonicalized
    /// output can carry an external var id (frozen stub) from a separate
    /// id namespace. A colliding external id must still be dropped.
    #[test]
    fn drop_filler_ignores_external_var_ids() {
        let mut cooccurring = FxHashSet::default();
        cooccurring.insert(TyId(5));
        let storage_len = 3; // TyId(5) can't be a storage id here.

        assert!(
            should_drop_filler(&SNode::TyVar(5), &cooccurring, storage_len),
            "external var id colliding with a cooccurring storage id must be dropped"
        );
        // A genuine in-range cooccurring var survives.
        assert!(!should_drop_filler(&SNode::TyVar(5), &cooccurring, 10));
    }

    // -- negate_output_ty tests -----------------------------------------------

    #[test]
    fn negate_double_neg() {
        // ¬(¬Int) → Int
        let mut a = SArena::new();
        let inner = neg(&mut a, int());
        let negated = negate_output_ty(&mut a, inner);
        assert_eq!(negated, int());
    }

    #[test]
    fn negate_union_de_morgan() {
        // ¬(Int ∨ String) → ¬Int ∧ ¬String
        let mut a = SArena::new();
        let input = union(&mut a, vec![int(), string()]);
        let result = negate_output_ty(&mut a, input);
        let neg_int = neg(&mut a, int());
        let neg_str = neg(&mut a, string());
        let expected = isect(&mut a, vec![neg_int, neg_str]);
        assert_eq!(result, expected);
    }

    #[test]
    fn negate_intersection_de_morgan() {
        // ¬(Int ∧ String) → ¬Int ∨ ¬String
        let mut a = SArena::new();
        let input = isect(&mut a, vec![int(), string()]);
        let result = negate_output_ty(&mut a, input);
        let neg_int = neg(&mut a, int());
        let neg_str = neg(&mut a, string());
        let expected = union(&mut a, vec![neg_int, neg_str]);
        assert_eq!(result, expected);
    }

    #[test]
    fn negate_nested_de_morgan() {
        // ¬(¬Int ∨ String) → ¬(¬Int) ∧ ¬String → Int ∧ ¬String
        let mut a = SArena::new();
        let neg_int = neg(&mut a, int());
        let input = union(&mut a, vec![neg_int, string()]);
        let result = negate_output_ty(&mut a, input);
        let neg_str = neg(&mut a, string());
        let expected = isect(&mut a, vec![int(), neg_str]);
        assert_eq!(result, expected);
    }

    #[test]
    fn negate_primitive_wraps() {
        // ¬Int → Neg(Int)
        let mut a = SArena::new();
        let result = negate_output_ty(&mut a, int());
        assert_eq!(result, neg(&mut a, int()));
    }

    // -- has_type_contradiction tests -------------------------------------

    #[test]
    fn contradiction_exact_match() {
        // Int ∧ ¬Int → contradiction
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, int())];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn contradiction_subtype() {
        // Int ∧ ¬Number → contradiction (Int <: Number)
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, number())];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn contradiction_float_subtype() {
        // Float ∧ ¬Number → contradiction (Float <: Number)
        let mut a = SArena::new();
        let members = vec![float(), neg(&mut a, number())];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn no_contradiction_different_types() {
        // Int ∧ ¬String — no contradiction
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, string())];
        assert!(!has_type_contradiction(&a, &members));
    }

    #[test]
    fn contradiction_disjoint_positives() {
        // Int ∧ String — disjoint primitives, IS a contradiction.
        let a = SArena::new();
        let members = vec![int(), string()];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn no_contradiction_same_positives() {
        // Int ∧ Int — same type, no contradiction.
        let a = SArena::new();
        let members = vec![int(), int()];
        assert!(!has_type_contradiction(&a, &members));
    }

    // -- remove_tautological_pairs tests --------------------------------------

    #[test]
    fn tautology_exact_match() {
        // Int ∨ ¬Int → empty (both removed)
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, int())];
        let result = remove_tautological_pairs(&a, members);
        assert!(result.is_empty());
    }

    #[test]
    fn tautology_preserves_other_members() {
        // Int ∨ ¬Int ∨ String → String
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, int()), string()];
        let result = remove_tautological_pairs(&a, members);
        assert_eq!(result, vec![string()]);
    }

    #[test]
    fn no_tautology_different_types() {
        // Int ∨ ¬String — no tautology, kept as-is
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, string())];
        let result = remove_tautological_pairs(&a, members.clone());
        assert_eq!(result, members);
    }

    // -- contradiction canonicalization tests (G3) ----------------------------

    #[test]
    fn contradiction_canonicalizes_to_bottom() {
        // Build a type variable whose upper bounds produce `int & ~int` in
        // negative position. Returns Bottom (never) — the uninhabited type.
        use crate::storage::TypeStorage;
        use lang_ty::Ty;

        let mut table = TypeStorage::new();
        let var_id = table.new_var();
        let int_ty = table.new_concrete(Ty::Primitive(PrimitiveTy::Int));
        let neg_int = table.new_concrete(Ty::Neg(int_ty));

        // Add int and ~int as upper bounds of the variable.
        table.add_upper_bound(var_id, int_ty);
        table.add_upper_bound(var_id, neg_int);

        let (result_arena, result_ty) = canonicalize_standalone(&table, var_id, Negative);
        assert_eq!(
            result_arena[result_ty],
            SNode::Bottom,
            "int & ~int contradiction should produce Bottom (never), got: {:?}",
            result_arena[result_ty]
        );
    }

    #[test]
    fn no_contradiction_string_neg_null() {
        // `string & ~null` is NOT a contradiction — string and null are
        // disjoint types. The ~null is redundant (string is inherently
        // non-null) and gets removed, leaving just `string`.
        use crate::storage::TypeStorage;
        use lang_ty::Ty;

        let mut table = TypeStorage::new();
        let var_id = table.new_var();
        let string_ty = table.new_concrete(Ty::Primitive(PrimitiveTy::String));
        let null_ty = table.new_concrete(Ty::Primitive(PrimitiveTy::Null));
        let neg_null = table.new_concrete(Ty::Neg(null_ty));

        table.add_upper_bound(var_id, string_ty);
        table.add_upper_bound(var_id, neg_null);

        let (result_arena, result_ty) = canonicalize_standalone(&table, var_id, Negative);
        // ~null is redundant alongside string (disjoint constructors), so
        // it gets removed, leaving just string.
        assert_eq!(
            result_arena[result_ty],
            string(),
            "string & ~null should simplify to string, got: {:?}",
            result_arena[result_ty]
        );
    }

    // -- distribute_records_into_unions tests ---------------------------------

    /// `{ k1: t1, ... }` (open) or `{ k1: t1 }` (closed).
    fn record(arena: &mut SArena, fields: Vec<(&str, SNode)>, open: bool) -> SNode {
        SNode::AttrSet(AttrSetTy {
            fields: fields
                .into_iter()
                .map(|(k, t)| (SmolStr::from(k), arena.intern(t)))
                .collect(),
            dyn_ty: None,
            open,
            extras: Default::default(),
        })
    }

    #[test]
    fn distribute_record_drops_disjoint_and_implied() {
        // { rename: any, ... } & ({ name: string } | { name: string, rename: string })
        //   → { name: string, rename: string }
        let mut a = SArena::new();
        let has_rename = record(&mut a, vec![("rename", SNode::Top)], true);
        let without = record(&mut a, vec![("name", string())], false);
        let with = record(
            &mut a,
            vec![("name", string()), ("rename", string())],
            false,
        );
        let members = vec![has_rename, union(&mut a, vec![without, with.clone()])];
        let result = distribute_records_into_unions(&mut a, members);
        assert_eq!(result, vec![with]);
    }

    #[test]
    fn distribute_record_keeps_record_not_implied() {
        // { port: int, ... } & ({ name: string } | { port: any, ... }): the open
        // alternative's `port` isn't known to be int, so the record stays.
        let mut a = SArena::new();
        let port_int = record(&mut a, vec![("port", int())], true);
        let named = record(&mut a, vec![("name", string())], false);
        let port_any = record(&mut a, vec![("port", SNode::Top)], true);
        let members = vec![
            port_int.clone(),
            union(&mut a, vec![named, port_any.clone()]),
        ];
        let result = distribute_records_into_unions(&mut a, members);
        assert_eq!(result, vec![port_int, port_any]);
    }

    #[test]
    fn distribute_record_empties_intersection() {
        // {} & (null | bool) & a → never: no member of the union is a record.
        let mut a = SArena::new();
        let empty = record(&mut a, vec![], false);
        let members = vec![empty, union(&mut a, vec![null(), bool_()]), SNode::TyVar(0)];
        let result = distribute_records_into_unions(&mut a, members);
        assert_eq!(result, vec![SNode::Bottom]);
    }

    #[test]
    fn distribute_record_leaves_overlapping_union() {
        // { a: any, ... } & ({ a: int, ... } | { b: int, ... }): neither is
        // disjoint (open), nor does every alternative have `a`.
        let mut a = SArena::new();
        let has_a = record(&mut a, vec![("a", SNode::Top)], true);
        let a_int = record(&mut a, vec![("a", int())], true);
        let b_int = record(&mut a, vec![("b", int())], true);
        let members = vec![has_a, union(&mut a, vec![a_int, b_int])];
        let result = distribute_records_into_unions(&mut a, members.clone());
        assert_eq!(result, members);
    }

    // -- simplify_union_neg_intersection tests ----------------------------------

    #[test]
    fn simplify_union_null_neg_null_to_string() {
        // (string | null) & ~null → string
        let mut a = SArena::new();
        let members = vec![union(&mut a, vec![string(), null()]), neg(&mut a, null())];
        let result = simplify_union_neg_intersection(&mut a, members);
        assert_eq!(
            result,
            vec![string()],
            "(string | null) & ~null should simplify to [string], got: {result:?}"
        );
    }

    #[test]
    fn simplify_union_int_float_neg_int_to_float() {
        // (int | float) & ~int → float
        let mut a = SArena::new();
        let members = vec![union(&mut a, vec![int(), float()]), neg(&mut a, int())];
        let result = simplify_union_neg_intersection(&mut a, members);
        assert_eq!(
            result,
            vec![float()],
            "(int | float) & ~int should simplify to [float], got: {result:?}"
        );
    }

    #[test]
    fn simplify_no_neg_passthrough() {
        // [string, int] (no Neg) → unchanged
        let mut a = SArena::new();
        let members = vec![string(), int()];
        let result = simplify_union_neg_intersection(&mut a, members.clone());
        assert_eq!(result, members, "no Neg → unchanged");
    }

    #[test]
    fn simplify_no_union_passthrough() {
        // [string, ~null] (no Union) → unchanged
        let mut a = SArena::new();
        let members = vec![string(), neg(&mut a, null())];
        let result = simplify_union_neg_intersection(&mut a, members.clone());
        // remove_redundant_negations should remove ~null since string is disjoint
        assert_eq!(
            result,
            vec![string()],
            "string & ~null should simplify to [string]"
        );
    }

    // -- are_output_types_disjoint tests --------------------------------------

    #[test]
    fn disjoint_primitive_vs_primitive() {
        assert!(are_output_types_disjoint(&int(), &string()));
        assert!(are_output_types_disjoint(&null(), &bool_()));
        assert!(are_output_types_disjoint(&path(), &float()));
    }

    #[test]
    fn not_disjoint_same_primitive() {
        assert!(!are_output_types_disjoint(&int(), &int()));
        assert!(!are_output_types_disjoint(&string(), &string()));
    }

    #[test]
    fn not_disjoint_subtype_primitives() {
        // Int and Number overlap (Int <: Number).
        assert!(!are_output_types_disjoint(&int(), &number()));
        assert!(!are_output_types_disjoint(&number(), &int()));
        // Float and Number overlap (Float <: Number).
        assert!(!are_output_types_disjoint(&float(), &number()));
    }

    #[test]
    fn disjoint_primitive_vs_attrset() {
        let mut a = SArena::new();
        let attrset = s_ty!(&mut a, { "name": String });
        let attrset = a[attrset].clone();
        assert!(are_output_types_disjoint(&null(), &attrset));
        assert!(are_output_types_disjoint(&attrset, &null()));
        assert!(are_output_types_disjoint(&int(), &attrset));
    }

    #[test]
    fn disjoint_primitive_vs_list() {
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        assert!(are_output_types_disjoint(&string(), &list));
        assert!(are_output_types_disjoint(&list, &string()));
    }

    #[test]
    fn disjoint_primitive_vs_lambda() {
        let mut a = SArena::new();
        let lambda = SNode::Lambda {
            param: s_ty!(&mut a, Int),
            body: s_ty!(&mut a, String),
        };
        assert!(are_output_types_disjoint(&null(), &lambda));
        assert!(are_output_types_disjoint(&lambda, &null()));
    }

    #[test]
    fn disjoint_attrset_vs_list() {
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let list_ref = s_ty!(&mut a, [Int]);
        let attrset = a[attrset_ref].clone();
        let list = a[list_ref].clone();
        assert!(are_output_types_disjoint(&attrset, &list));
        assert!(are_output_types_disjoint(&list, &attrset));
    }

    #[test]
    fn disjoint_attrset_vs_lambda() {
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let lambda = SNode::Lambda {
            param: s_ty!(&mut a, Int),
            body: s_ty!(&mut a, String),
        };
        assert!(are_output_types_disjoint(&attrset, &lambda));
        assert!(are_output_types_disjoint(&lambda, &attrset));
    }

    #[test]
    fn disjoint_list_vs_lambda() {
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        let lambda = SNode::Lambda {
            param: s_ty!(&mut a, Int),
            body: s_ty!(&mut a, String),
        };
        assert!(are_output_types_disjoint(&list, &lambda));
        assert!(are_output_types_disjoint(&lambda, &list));
    }

    #[test]
    fn disjoint_closed_attrsets_different_required_fields() {
        // Closed {x: Int} vs closed {y: String} — disjoint because
        // each requires a field the other doesn't have.
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "y": String });
        let attrset1 = a[r1].clone();
        let attrset2 = a[r2].clone();
        assert!(are_output_types_disjoint(&attrset1, &attrset2));
    }

    #[test]
    fn not_disjoint_closed_attrsets_shared_field() {
        // Closed {x: Int} vs closed {x: String} — NOT disjoint because
        // both have field `x` (they overlap structurally, the field types
        // could unify or not, but the attrset shapes aren't disjoint).
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "x": String });
        let attrset1 = a[r1].clone();
        let attrset2 = a[r2].clone();
        assert!(!are_output_types_disjoint(&attrset1, &attrset2));
    }

    #[test]
    fn disjoint_open_attrset_vs_closed_missing_required() {
        // Open {x: Int, ...} vs closed {y: String} — disjoint because
        // the open attrset requires `x` but the closed one doesn't have it.
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int; ... });
        let r2 = s_ty!(&mut a, { "y": String });
        let open = a[r1].clone();
        let closed = a[r2].clone();
        assert!(are_output_types_disjoint(&open, &closed));
    }

    #[test]
    fn not_disjoint_open_attrsets() {
        // Open {x: Int, ...} vs open {y: String, ...} — NOT disjoint because
        // both are open, so a value with both fields could satisfy both.
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int; ... });
        let r2 = s_ty!(&mut a, { "y": String; ... });
        let open1 = a[r1].clone();
        let open2 = a[r2].clone();
        assert!(!are_output_types_disjoint(&open1, &open2));
    }

    #[test]
    fn disjoint_closed_vs_open_attrset_missing_required_field() {
        // Closed {x: Int} vs open {y: String, ...} — disjoint because
        // the closed attrset doesn't have `y` which is required by the open one.
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "y": String; ... });
        let closed = a[r1].clone();
        let open = a[r2].clone();
        assert!(are_output_types_disjoint(&closed, &open));
    }

    #[test]
    fn not_disjoint_same_compound() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, [Int]);
        let r2 = s_ty!(&mut a, [String]);
        let list1 = a[r1].clone();
        let list2 = a[r2].clone();
        assert!(!are_output_types_disjoint(&list1, &list2));
    }

    #[test]
    fn not_disjoint_tyvar() {
        // TyVar could be anything — can't prove disjointness.
        assert!(!are_output_types_disjoint(&SNode::TyVar(0), &int()));
        assert!(!are_output_types_disjoint(&int(), &SNode::TyVar(0)));
    }

    // -- has_type_contradiction cross-type tests ------------------------------

    #[test]
    fn contradiction_attrset_neg_attrset() {
        // {x: int} ∧ ¬{x: int} → contradiction (same attrset).
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let members = vec![attrset.clone(), neg(&mut a, attrset)];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn contradiction_list_neg_list() {
        // [int] ∧ ¬[int] → contradiction.
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        let members = vec![list.clone(), neg(&mut a, list)];
        assert!(has_type_contradiction(&a, &members));
    }

    #[test]
    fn no_contradiction_attrset_neg_null() {
        // {x: int} ∧ ¬null — not contradictory (different constructors).
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let members = vec![attrset, neg(&mut a, null())];
        assert!(!has_type_contradiction(&a, &members));
    }

    #[test]
    fn no_contradiction_list_neg_string() {
        // [int] ∧ ¬string — not contradictory.
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        let members = vec![list, neg(&mut a, string())];
        assert!(!has_type_contradiction(&a, &members));
    }

    // -- remove_redundant_negations tests ------------------------------------

    #[test]
    fn redundant_neg_removed_attrset_neg_null() {
        // {x: int} ∧ ¬null → {x: int} (attrset is inherently non-null).
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let members = vec![attrset.clone(), neg(&mut a, null())];
        let result = remove_redundant_negations(&a, members);
        assert_eq!(result, vec![attrset]);
    }

    #[test]
    fn redundant_neg_removed_list_neg_string() {
        // [int] ∧ ¬string → [int] (list is inherently non-string).
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        let members = vec![list.clone(), neg(&mut a, string())];
        let result = remove_redundant_negations(&a, members);
        assert_eq!(result, vec![list]);
    }

    #[test]
    fn redundant_neg_removed_number_neg_null() {
        // number ∧ ¬null → number (number and null are disjoint).
        let mut a = SArena::new();
        let members = vec![number(), neg(&mut a, null())];
        let result = remove_redundant_negations(&a, members);
        assert_eq!(result, vec![number()]);
    }

    #[test]
    fn redundant_neg_kept_when_only_tyvar() {
        // a ∧ ¬null — TyVar could be null, so ¬null is not redundant.
        let mut a = SArena::new();
        let members = vec![SNode::TyVar(0), neg(&mut a, null())];
        let result = remove_redundant_negations(&a, members.clone());
        assert_eq!(result, members);
    }

    #[test]
    fn redundant_neg_not_removed_when_overlapping() {
        // int ∧ ¬number — not redundant (Int <: Number, this is a contradiction,
        // but the negation itself is NOT redundant — it carries information).
        let mut a = SArena::new();
        let members = vec![int(), neg(&mut a, number())];
        let result = remove_redundant_negations(&a, members.clone());
        assert_eq!(result, members);
    }

    // -- tautology detection for compound types -------------------------------

    #[test]
    fn tautology_attrset_neg_attrset() {
        // {x: int} ∨ ¬{x: int} → empty (tautology).
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let members = vec![attrset.clone(), neg(&mut a, attrset)];
        let result = remove_tautological_pairs(&a, members);
        assert!(result.is_empty());
    }

    #[test]
    fn tautology_list_neg_list() {
        // [int] ∨ ¬[int] → empty.
        let mut a = SArena::new();
        let list_ref = s_ty!(&mut a, [Int]);
        let list = a[list_ref].clone();
        let members = vec![list.clone(), neg(&mut a, list)];
        let result = remove_tautological_pairs(&a, members);
        assert!(result.is_empty());
    }

    #[test]
    fn tautology_compound_preserves_others() {
        // {x: int} ∨ ¬{x: int} ∨ string → string.
        let mut a = SArena::new();
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        let members = vec![attrset.clone(), neg(&mut a, attrset), string()];
        let result = remove_tautological_pairs(&a, members);
        assert_eq!(result, vec![string()]);
    }

    // -- is_output_subtype_or_equal tests --------------------------------------

    #[test]
    fn subtype_int_number() {
        assert!(is_output_subtype_or_equal(&int(), &number()));
    }

    #[test]
    fn subtype_float_number() {
        assert!(is_output_subtype_or_equal(&float(), &number()));
    }

    #[test]
    fn subtype_reflexive() {
        assert!(is_output_subtype_or_equal(&int(), &int()));
        assert!(is_output_subtype_or_equal(&string(), &string()));
    }

    #[test]
    fn not_subtype_number_int() {
        // Number is NOT a subtype of Int — Number also includes Float.
        assert!(!is_output_subtype_or_equal(&number(), &int()));
    }

    #[test]
    fn not_subtype_different_constructors() {
        let mut a = SArena::new();
        assert!(!is_output_subtype_or_equal(&int(), &string()));
        let attrset_ref = s_ty!(&mut a, { "x": Int });
        let attrset = a[attrset_ref].clone();
        assert!(!is_output_subtype_or_equal(&int(), &attrset));
    }

    #[test]
    fn subtype_structural_equality_attrset() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "x": Int });
        let a1 = a[r1].clone();
        let a2 = a[r2].clone();
        assert!(is_output_subtype_or_equal(&a1, &a2));
    }

    // -- Regression: Number ∧ ¬Int is NOT a contradiction ----------------------

    #[test]
    fn no_contradiction_number_neg_int() {
        let mut a = SArena::new();
        let members = vec![number(), neg(&mut a, int())];
        assert!(
            !has_type_contradiction(&a, &members),
            "Number ∧ ¬Int should NOT be a contradiction (Number ⊄ Int)"
        );
    }

    #[test]
    fn no_contradiction_number_neg_float() {
        let mut a = SArena::new();
        let members = vec![number(), neg(&mut a, float())];
        assert!(
            !has_type_contradiction(&a, &members),
            "Number ∧ ¬Float should NOT be a contradiction (Number ⊄ Float)"
        );
    }

    // -- SNode::Top tests -------------------------------------------------

    #[test]
    fn tautology_produces_top_in_positive_canonicalization() {
        use crate::storage::TypeStorage;
        use lang_ty::Ty;

        let mut table = TypeStorage::new();
        let var_id = table.new_var();
        let int_ty = table.new_concrete(Ty::Primitive(PrimitiveTy::Int));
        let neg_int = table.new_concrete(Ty::Neg(int_ty));

        table.add_lower_bound(var_id, int_ty);
        table.add_lower_bound(var_id, neg_int);

        let (result_arena, result_ty) = canonicalize_standalone(&table, var_id, Positive);
        assert_eq!(
            result_arena[result_ty],
            SNode::Top,
            "int | ~int tautology should produce Top (any), got: {:?}",
            result_arena[result_ty]
        );
    }

    #[test]
    fn top_displays_as_any() {
        let mut a = SArena::new();
        let top = s_ty!(&mut a, Top);
        assert_eq!(format!("{}", a.display(top)), "any");
    }

    #[test]
    fn top_identity_for_has_type_contradiction() {
        // Top in a contradiction check should be ignored (like TyVar).
        let mut a = SArena::new();
        let members = vec![SNode::Top, int(), neg(&mut a, string())];
        assert!(!has_type_contradiction(&a, &members));
    }

    // -- absorb_subsumed_union_members tests ----------------------------------

    #[test]
    fn absorb_open_wildcard_absorbs_open_with_fields() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { ; ... });
        let r2 = s_ty!(&mut a, { "setenv": String; ... });
        let bare_open = a[r1].clone();
        let specific_open = a[r2].clone();
        let members = vec![bare_open.clone(), specific_open];
        let result = absorb_subsumed_union_members(members);
        assert_eq!(result, vec![bare_open]);
    }

    #[test]
    fn absorb_closed_not_absorbed() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "x": Int, "y": String });
        let aa = a[r1].clone();
        let bb = a[r2].clone();
        let members = vec![aa.clone(), bb.clone()];
        let result = absorb_subsumed_union_members(members);
        assert_eq!(result, vec![aa, bb]);
    }

    #[test]
    fn absorb_partial_subsumption_keeps_both() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int; ... });
        let r2 = s_ty!(&mut a, { "y": String; ... });
        let aa = a[r1].clone();
        let bb = a[r2].clone();
        let members = vec![aa.clone(), bb.clone()];
        let result = absorb_subsumed_union_members(members);
        assert_eq!(result, vec![aa, bb]);
    }

    #[test]
    fn absorb_open_with_shared_fields() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int; ... });
        let r2 = s_ty!(&mut a, { "x": Int, "y": String; ... });
        let general = a[r1].clone();
        let specific = a[r2].clone();
        let members = vec![general.clone(), specific];
        let result = absorb_subsumed_union_members(members);
        assert_eq!(result, vec![general]);
    }

    #[test]
    fn absorb_preserves_non_attrset_members() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { ; ... });
        let r2 = s_ty!(&mut a, { "x": Int; ... });
        let bare_open = a[r1].clone();
        let specific = a[r2].clone();
        let members = vec![string(), bare_open.clone(), specific];
        let result = absorb_subsumed_union_members(members);
        assert_eq!(result, vec![string(), bare_open]);
    }

    /// Closed attrsets never absorb nor get absorbed, so a union of many
    /// distinct ones must not be compared pairwise.
    #[test]
    fn absorb_many_closed_not_quadratic() {
        const MEMBERS: usize = 20_000;
        const BUDGET: std::time::Duration = std::time::Duration::from_secs(1);

        let mut a = SArena::new();
        let int_ref = a.intern(int());
        let members: Vec<SNode> = (0..MEMBERS)
            .map(|i| {
                SNode::AttrSet(AttrSetTy {
                    fields: lang_ty::FieldMap::from([(SmolStr::from(format!("f{i}")), int_ref)]),
                    dyn_ty: None,
                    open: false,
                    extras: Default::default(),
                })
            })
            .collect();

        let start = Instant::now();
        let result = absorb_subsumed_union_members(members.clone());
        let elapsed = start.elapsed();

        assert_eq!(result, members);
        assert!(elapsed < BUDGET, "took {elapsed:?}");
    }

    // -- flatten_composite tests ----------------------------------------------

    #[test]
    fn flatten_dedups_long_member_list() {
        const MEMBERS: usize = 100;

        let a = SArena::new();
        let members = vec![int(); MEMBERS];
        assert_eq!(flatten_union(&a, members), vec![int()]);
    }

    // -- factor_shared_from_intersection tests --------------------------------

    #[test]
    fn merge_complements_drops_split() {
        // (a & null) | (a & ~null) | int → a | int
        let mut a = SArena::new();
        let var = a.intern(SNode::TyVar(0));
        let null_ref = a.intern(null());
        let not_null = a.intern(SNode::Neg(null_ref));
        let members = vec![
            SNode::Intersection(vec![var, null_ref]),
            int(),
            SNode::Intersection(vec![not_null, var]),
        ];
        let result = merge_complements(&mut a, members);
        assert_eq!(result, vec![SNode::TyVar(0), int()]);
    }

    #[test]
    fn factor_shared_basic() {
        // (int|string) & (bool|string) → string | (int & bool)
        let mut a = SArena::new();
        let members = vec![
            union(&mut a, vec![int(), string()]),
            union(&mut a, vec![bool_(), string()]),
        ];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result.len(), 1, "should produce single element: {result:?}");
        match &result[0] {
            SNode::Union(parts) => {
                assert_eq!(parts.len(), 2, "union should have 2 members: {parts:?}");
                let has_string = parts.iter().any(|&p| a[p] == string());
                assert!(has_string, "should contain string");
                let has_intersection = parts
                    .iter()
                    .any(|&p| matches!(&a[p], SNode::Intersection(inner) if inner.len() == 2));
                assert!(
                    has_intersection,
                    "should contain intersection of remainders"
                );
            }
            other => panic!("expected Union, got: {other:?}"),
        }
    }

    #[test]
    fn factor_no_shared_unchanged() {
        let mut a = SArena::new();
        let u1 = union(&mut a, vec![int(), string()]);
        let u2 = union(&mut a, vec![bool_(), float()]);
        let members = vec![u1.clone(), u2.clone()];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result, vec![u1, u2]);
    }

    #[test]
    fn factor_fewer_than_two_unions_unchanged() {
        let mut a = SArena::new();
        let u1 = union(&mut a, vec![int(), string()]);
        let non_union = bool_();
        let members = vec![u1.clone(), non_union.clone()];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result, vec![non_union, u1]);
    }

    #[test]
    fn factor_mixed_union_and_non_union() {
        // (int|string) & (bool|string) & null → string | ((int & bool) & null)
        let mut a = SArena::new();
        let members = vec![
            union(&mut a, vec![int(), string()]),
            union(&mut a, vec![bool_(), string()]),
            null(),
        ];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result.len(), 1, "should produce single element: {result:?}");
        match &result[0] {
            SNode::Union(parts) => {
                assert_eq!(parts.len(), 2, "should have shared + remainder: {parts:?}");
                let has_string = parts.iter().any(|&p| a[p] == string());
                assert!(has_string, "should contain shared string");
            }
            other => panic!("expected Union, got: {other:?}"),
        }
    }

    // -- merge_attrset_intersection tests ------------------------------------

    #[test]
    fn merge_inter_non_overlapping_fields() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "y": String });
        let m1 = a[r1].clone();
        let m2 = a[r2].clone();
        let result = merge_attrset_intersection(&mut a, vec![m1, m2], FieldVars::Replace);
        assert_eq!(result.len(), 1, "should merge into one attrset: {result:?}");
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert_eq!(attr.fields.len(), 2);
                assert_eq!(a[attr.fields["x"]], int());
                assert_eq!(a[attr.fields["y"]], string());
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_overlapping_same_type() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "x": Int });
        let m1 = a[r1].clone();
        let m2 = a[r2].clone();
        let result = merge_attrset_intersection(&mut a, vec![m1, m2], FieldVars::Replace);
        assert_eq!(result.len(), 1);
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert_eq!(a[attr.fields["x"]], int());
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_overlapping_different_type() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int });
        let r2 = s_ty!(&mut a, { "x": String });
        let m1 = a[r1].clone();
        let m2 = a[r2].clone();
        let result = merge_attrset_intersection(&mut a, vec![m1, m2], FieldVars::Replace);
        assert_eq!(result.len(), 1);
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert!(
                    matches!(&a[attr.fields["x"]], SNode::Intersection(parts) if parts.len() == 2),
                    "x should be Intersection, got: {:?}",
                    a[attr.fields["x"]]
                );
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_tyvar_replaced_by_concrete() {
        let mut a = SArena::new();
        let tyvar_ref = a.intern(SNode::TyVar(0));
        let m1 = SNode::AttrSet(AttrSetTy::from_internal([("x", tyvar_ref)], false));
        let r2 = s_ty!(&mut a, { "x": Int });
        let m2 = a[r2].clone();
        let result = merge_attrset_intersection(&mut a, vec![m1, m2], FieldVars::Replace);
        assert_eq!(result.len(), 1);
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert_eq!(a[attr.fields["x"]], int());
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_dyn_ty_intersection() {
        use lang_ty::AttrSetTy;
        let mut a = SArena::new();
        let int_ref = s_ty!(&mut a, Int);
        let str_ref = s_ty!(&mut a, String);
        let mut aa = AttrSetTy::<SRef>::new();
        aa.dyn_ty = Some(int_ref);
        let mut bb = AttrSetTy::<SRef>::new();
        bb.dyn_ty = Some(str_ref);
        let members = vec![SNode::AttrSet(aa), SNode::AttrSet(bb)];
        let result = merge_attrset_intersection(&mut a, members, FieldVars::Replace);
        assert_eq!(result.len(), 1);
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert!(attr.dyn_ty.is_some(), "should have dyn_ty");
                assert!(
                    matches!(&a[attr.dyn_ty.unwrap()], SNode::Intersection(parts) if parts.len() == 2),
                    "dyn_ty should be Intersection, got: {:?}",
                    a[attr.dyn_ty.unwrap()]
                );
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_open_all_open() {
        let mut a = SArena::new();
        let r1 = s_ty!(&mut a, { "x": Int; ... });
        let r2 = s_ty!(&mut a, { "y": String; ... });
        let open1 = a[r1].clone();
        let open2 = a[r2].clone();
        let result_both_open =
            merge_attrset_intersection(&mut a, vec![open1, open2], FieldVars::Replace);
        assert_eq!(result_both_open.len(), 1);
        match &result_both_open[0] {
            SNode::AttrSet(attr) => assert!(attr.open, "both open → result open"),
            other => panic!("expected AttrSet, got: {other:?}"),
        }

        let r3 = s_ty!(&mut a, { "x": Int; ... });
        let r4 = s_ty!(&mut a, { "y": String });
        let open = a[r3].clone();
        let closed = a[r4].clone();
        let result_mixed =
            merge_attrset_intersection(&mut a, vec![open, closed], FieldVars::Replace);
        assert_eq!(result_mixed.len(), 1);
        match &result_mixed[0] {
            SNode::AttrSet(attr) => assert!(!attr.open, "one closed → result closed"),
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    #[test]
    fn merge_inter_optional_all_agree() {
        use lang_ty::AttrSetTy;
        use std::collections::BTreeSet;
        let mut ar = SArena::new();
        let int_ref = s_ty!(&mut ar, Int);
        let mut a = AttrSetTy::<SRef>::from_internal([("x", int_ref)], false);
        a.set_optional_fields(BTreeSet::from([smol_str::SmolStr::from("x")]));
        let mut b = AttrSetTy::<SRef>::from_internal([("x", int_ref)], false);
        b.set_optional_fields(BTreeSet::from([smol_str::SmolStr::from("x")]));
        let result = merge_attrset_intersection(
            &mut ar,
            vec![SNode::AttrSet(a), SNode::AttrSet(b)],
            FieldVars::Replace,
        );
        match &result[0] {
            SNode::AttrSet(attr) => {
                assert!(
                    attr.is_optional("x"),
                    "x optional in all → optional in result"
                );
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }

        // x optional in one, required in other → required.
        let mut c = AttrSetTy::<SRef>::from_internal([("x", int_ref)], false);
        c.set_optional_fields(BTreeSet::from([smol_str::SmolStr::from("x")]));
        let d = AttrSetTy::<SRef>::from_internal([("x", int_ref)], false);
        let result2 = merge_attrset_intersection(
            &mut ar,
            vec![SNode::AttrSet(c), SNode::AttrSet(d)],
            FieldVars::Replace,
        );
        match &result2[0] {
            SNode::AttrSet(attr) => {
                assert!(
                    !attr.is_optional("x"),
                    "x required in one → required in result"
                );
            }
            other => panic!("expected AttrSet, got: {other:?}"),
        }
    }

    // An attrset without the field leaves its optionality alone.
    #[test]
    fn merge_inter_optional_ignores_absent() {
        use lang_ty::AttrSetTy;
        use std::collections::BTreeSet;
        let mut ar = SArena::new();
        let int_ref = s_ty!(&mut ar, Int);
        let mut with_x = AttrSetTy::<SRef>::from_internal([("x", int_ref)], false);
        with_x.set_optional_fields(BTreeSet::from([smol_str::SmolStr::from("x")]));
        let with_y = AttrSetTy::<SRef>::from_internal([("y", int_ref)], false);
        let result = merge_attrset_intersection(
            &mut ar,
            vec![SNode::AttrSet(with_x), SNode::AttrSet(with_y)],
            FieldVars::Replace,
        );
        let SNode::AttrSet(attr) = &result[0] else {
            panic!("expected AttrSet, got: {:?}", result[0]);
        };
        assert!(attr.is_optional("x"));
        assert!(!attr.is_optional("y"));
    }

    // -- flatten_composite tests (via flatten_union) --------------------------

    #[test]
    fn flatten_union_nested() {
        // Union([a, Union([b, c])]) → [a, b, c]
        let mut a = SArena::new();
        let inner = union(&mut a, vec![bool_(), float()]);
        let members = vec![int(), inner];
        let result = flatten_union(&a, members);
        assert_eq!(result.len(), 3);
        assert!(result.contains(&int()));
        assert!(result.contains(&bool_()));
        assert!(result.contains(&float()));
    }

    #[test]
    fn flatten_union_dedup() {
        // [a, b, a] → [a, b]
        let a = SArena::new();
        let members = vec![int(), string(), int()];
        let result = flatten_union(&a, members);
        assert_eq!(result.len(), 2, "duplicates should be removed: {result:?}");
        assert_eq!(result[0], int());
        assert_eq!(result[1], string());
    }

    #[test]
    fn flatten_large_n_dedups() {
        let a = SArena::new();
        let distinct: Vec<SNode> = (0..70).map(SNode::TyVar).collect();
        let doubled = [distinct.clone(), distinct.clone()].concat();
        assert_eq!(flatten_union(&a, doubled), distinct);
    }

    /// Nested `//` wrappers give a lambda param an intersection with 2^depth
    /// members; a quadratic dedup made that 4^depth.
    #[test]
    fn flatten_wide_nested_is_linear() {
        const MEMBERS: u32 = 1 << 16;
        const BUDGET: std::time::Duration = std::time::Duration::from_secs(1);

        let mut a = SArena::new();
        let nested = isect(&mut a, (0..MEMBERS).map(SNode::TyVar).collect());

        let t0 = Instant::now();
        let result = flatten_intersection(&a, vec![nested, SNode::TyVar(0)]);
        let elapsed = t0.elapsed();

        assert_eq!(result.len(), MEMBERS as usize);
        assert!(elapsed < BUDGET, "flattening took {elapsed:?}");
    }

    // -- factor_shared_from_intersection additional tests ---------------------

    #[test]
    fn factor_three_unions_partial_shared() {
        let mut a = SArena::new();
        let members = vec![
            union(&mut a, vec![int(), string()]),
            union(&mut a, vec![string(), float()]),
            union(&mut a, vec![int(), string()]),
        ];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result.len(), 1, "should produce single element: {result:?}");
        match &result[0] {
            SNode::Union(parts) => {
                let has_string = parts.iter().any(|&p| a[p] == string());
                assert!(has_string, "string should be in shared set");
            }
            other => panic!("expected Union, got: {other:?}"),
        }
    }

    #[test]
    fn factor_all_members_shared() {
        let mut a = SArena::new();
        let members = vec![
            union(&mut a, vec![int(), string()]),
            union(&mut a, vec![int(), string()]),
        ];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result.len(), 1, "should produce single element: {result:?}");
        match &result[0] {
            SNode::Union(parts) => {
                assert_eq!(parts.len(), 2, "should have both shared members");
                let types: Vec<_> = parts.iter().map(|&p| a[p].clone()).collect();
                assert!(types.contains(&int()));
                assert!(types.contains(&string()));
            }
            other => panic!("expected Union, got: {other:?}"),
        }
    }

    #[test]
    fn factor_single_element_remainders() {
        let mut a = SArena::new();
        let members = vec![
            union(&mut a, vec![int(), bool_()]),
            union(&mut a, vec![bool_(), float()]),
        ];
        let result = factor_shared_from_intersection(&mut a, members);
        assert_eq!(result.len(), 1, "should produce single element: {result:?}");
        match &result[0] {
            SNode::Union(parts) => {
                let has_bool = parts.iter().any(|&p| a[p] == bool_());
                assert!(has_bool, "shared bool should be present");
                let has_isect = parts
                    .iter()
                    .any(|&p| matches!(&a[p], SNode::Intersection(inner) if inner.len() == 2));
                assert!(has_isect, "remainders should be intersected: {parts:?}");
            }
            other => panic!("expected Union, got: {other:?}"),
        }
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use hegel::generators;
    use hegel::TestCase;
    use lang_ty::hegel_gen::raw_tys;
    use lang_ty::raw_ty::intern_raw_s;
    use lang_ty::PrimitiveTy;

    /// Above the member count where `flatten_composite` used to skip dedup.
    const MAX_MEMBERS: usize = 100;
    /// Distinct candidates per test case; small so members repeat.
    const POOL_SIZE: usize = 6;
    const DEPTH: u32 = 2;
    const FIELD_NAMES: [&str; 3] = ["a", "b", "c"];
    const FIELD_PRIMS: [PrimitiveTy; 2] = [PrimitiveTy::Int, PrimitiveTy::String];

    fn draw_prim(tc: &TestCase, arena: &mut SArena) -> SRef {
        let prim = tc.draw(generators::sampled_from(FIELD_PRIMS.to_vec()));
        arena.intern(SNode::Primitive(prim))
    }

    fn draw_attrset(tc: &TestCase, arena: &mut SArena) -> SNode {
        let mut fields = lang_ty::FieldMap::new();
        let mut optional_fields = std::collections::BTreeSet::new();
        for name in FIELD_NAMES {
            if !tc.draw(generators::booleans()) {
                continue;
            }

            fields.insert(SmolStr::from(name), draw_prim(tc, arena));
            if tc.draw(generators::booleans()) {
                optional_fields.insert(SmolStr::from(name));
            }
        }

        let dyn_ty = tc
            .draw(generators::booleans())
            .then(|| draw_prim(tc, arena));
        SNode::AttrSet(AttrSetTy {
            fields,
            dyn_ty,
            open: tc.draw(generators::booleans()),
            extras: lang_ty::Extras::new(optional_fields, Default::default()),
        })
    }

    /// Draws up to `MAX_MEMBERS` picks from a small pool so members repeat.
    fn draw_members(tc: &TestCase, pool: &[SNode]) -> Vec<SNode> {
        let len = tc.draw(generators::integers::<usize>().max_value(MAX_MEMBERS));
        let picks = generators::integers::<usize>().max_value(pool.len() - 1);
        (0..len).map(|_| pool[tc.draw(&picks)].clone()).collect()
    }

    /// Pairwise reference for `absorb_subsumed_union_members`.
    fn absorb_oracle(members: Vec<SNode>) -> Vec<SNode> {
        let mut subsumed = vec![false; members.len()];
        for i in 0..members.len() {
            let SNode::AttrSet(a) = &members[i] else {
                continue;
            };
            if subsumed[i] {
                continue;
            }

            for j in 0..members.len() {
                let SNode::AttrSet(b) = &members[j] else {
                    continue;
                };
                if i == j || subsumed[j] {
                    continue;
                }

                subsumed[j] = a.open
                    && b.open
                    && (a.dyn_ty.is_none() || a.dyn_ty == b.dyn_ty)
                    && a.fields
                        .keys()
                        .all(|k| a.is_optional(k) || b.fields.contains_key(k));
            }
        }

        members
            .into_iter()
            .zip(subsumed)
            .filter_map(|(m, s)| (!s).then_some(m))
            .collect()
    }

    /// Order-preserving dedup of the flattened members.
    fn flatten_oracle(arena: &SArena, members: Vec<SNode>) -> Vec<SNode> {
        let mut result = Vec::new();
        for m in members {
            let parts = match &m {
                SNode::Union(inner) => inner.iter().map(|&r| arena[r].clone()).collect(),
                _ => vec![m],
            };
            for p in parts {
                if !result.contains(&p) {
                    result.push(p);
                }
            }
        }
        result
    }

    #[hegel::test]
    fn absorb_matches_pairwise_oracle(tc: TestCase) {
        let mut arena = SArena::new();
        let mut pool: Vec<SNode> = (0..POOL_SIZE)
            .map(|_| draw_attrset(&tc, &mut arena))
            .collect();
        pool.push(SNode::Primitive(PrimitiveTy::Null));

        let members = draw_members(&tc, &pool);
        let expected = absorb_oracle(members.clone());
        assert_eq!(absorb_subsumed_union_members(members), expected);
    }

    #[hegel::test]
    fn flatten_union_matches_oracle(tc: TestCase) {
        let mut arena = SArena::new();
        let pool: Vec<SNode> = (0..POOL_SIZE)
            .map(|_| {
                let r = intern_raw_s(&mut arena, &tc.draw(raw_tys(DEPTH)));
                arena[r].clone()
            })
            .collect();

        let members = draw_members(&tc, &pool);
        let expected = flatten_oracle(&arena, members.clone());
        assert_eq!(flatten_union(&arena, members), expected);
    }
}
