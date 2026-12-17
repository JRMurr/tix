// ==============================================================================
// Bounds-based Type Storage for SimpleSub
// ==============================================================================
//
// Replaces the old union-find storage with directional bounds tracking.
// Each type variable tracks lower bounds (types that flow into it) and
// upper bounds (types it flows into). Concrete types are stored directly.

use std::collections::hash_map::Entry;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use super::TyId;
use lang_ty::{SRef, Ty};

/// A type variable with directional bounds and a level for let-polymorphism.
#[derive(Debug, Clone)]
pub struct TypeVariable {
    /// Types that flow INTO this variable (produces union in positive position).
    pub lower_bounds: SmallVec<[TyId; 4]>,
    /// Types this variable flows INTO (produces intersection in negative position).
    pub upper_bounds: SmallVec<[TyId; 4]>,
    /// The binding level — used to determine which variables are polymorphic.
    /// Variables created at a deeper level than the current scope are generalizable.
    pub level: u32,
    /// An operator's result, or a variable one flows into
    /// (`TypeStorage::op_inflow`): its upper bounds carry it on.
    carries_op: bool,
}

/// Each slot in the type storage is either a variable (with bounds) or a concrete type.
#[derive(Debug, Clone)]
pub enum TypeEntry {
    Variable(TypeVariable),
    Concrete(Ty<TyId>),
}

/// An instance of an imported type: the variables its frozen parts share.
#[derive(Debug, Clone)]
pub(crate) struct Instance {
    /// Level of the variables it materializes.
    pub(crate) level: u32,
    /// The whole imported type, in the arena of its parts.
    pub(crate) root: lang_ty::SRef,
    /// Allocated on first materialization.
    pub(crate) vars: Option<Box<InstanceVars>>,
}

/// What an instance has materialized.
#[derive(Debug, Clone, Default)]
pub(crate) struct InstanceVars {
    /// The imported type's variables.
    pub(crate) vars: FxHashMap<u32, TyId>,
    /// Materialized nodes of the imported arena.
    pub(crate) nodes: FxHashMap<SRef, TyId>,
    /// Instances of the `Import`s inside it.
    pub(crate) nested: FxHashMap<Nested, u32>,
    /// Recursive aliases by node, frozen: their back-edges reach the same
    /// part.
    pub(crate) aliases: FxHashMap<SRef, TyId>,
}

/// Which instance an `Import` of an imported arena stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Nested {
    /// Shared by the `Import`s of a slot, of one scheme (by arena).
    Slot(u32, usize),
    /// An `Import` of its own slot.
    Node(SRef),
}

impl Nested {
    pub(crate) fn of(node: SRef, slot: u32, target: &lang_ty::SchemeRef) -> Self {
        match slot {
            lang_ty::OWN_SLOT => Nested::Node(node),
            slot => {
                let scheme = std::sync::Arc::as_ptr(target.through_imports().arena()) as usize;
                Nested::Slot(slot, scheme)
            }
        }
    }
}

/// A variable's upper bounds other than its instantiation links.
#[derive(Debug, Clone)]
struct OwnUpper {
    bounds: SmallVec<[TyId; 4]>,
    first_link: TyId,
}

#[derive(Debug, Clone)]
pub struct TypeStorage {
    entries: Vec<TypeEntry>,
    pub(crate) current_level: u32,
    /// Pairs recorded by `constrain_equal`. Used at canonicalization time to
    /// build a DSU so equivalent TyIds emit the same `SNode::TyVar(id)`
    /// and thus collapse to a single free variable under `normalize_vars`.
    /// Without this, `{ x ? null }: let r = x; in r` exports with the param
    /// slot and body slot as distinct free vars, severing caller-side
    /// polymorphism across file boundaries.
    pub(crate) equiv_pairs: Vec<(TyId, TyId)>,
    /// The arithmetic a variable is the result of, while unresolved:
    /// exported as an operator type (`Add(a, b)`).
    pub(crate) op_results: rustc_hash::FxHashMap<TyId, (lang_ast::OverloadBinOp, TyId, TyId)>,
    /// The `lhs // rhs` a variable is the result of, still unresolved when
    /// its group was generalized: kept in local schemes as `Merge(a, b)`.
    pub(crate) merge_results: rustc_hash::FxHashMap<TyId, (TyId, TyId)>,
    /// For variables with no lower bounds that an operator's result flows
    /// into through such variables: that result, the first to arrive.
    /// Var-var bounds are recorded on the lower side only, so this is
    /// kept as they are added rather than searched for.
    pub(crate) op_inflow: FxHashMap<TyId, TyId>,
    /// Concrete types allocated while inferring a default value (`{ x ? d }`
    /// or `s.a or d`). A default is a value the code falls back to, not a
    /// declared type, so canonicalization's Negative empty-fallback skips
    /// these lower bounds. A bound's TyId flows unchanged through
    /// `constrain`; extrusion marks the copies it makes.
    ///
    /// Stub-declared lower bounds (`val f :: (int|string) -> bool`) are not
    /// marked, so the fallback still expands them.
    pub(crate) default_values: FxHashSet<TyId>,
    /// Literal string types of string literal expressions (`"hi"`). Sound
    /// but noisy to display, so canonicalization widens them to `string`.
    /// Like `default_values`, the mark survives `constrain` (bound TyIds
    /// are unchanged); copies made by compaction and defaults inherit it.
    pub(crate) value_lits: FxHashSet<TyId>,
    /// For variables with instantiation links (`add_link`): their other
    /// upper bounds. Extrusion copies only these, so a scheme used n times
    /// doesn't rescan the links of every earlier use: O(n), not O(n²).
    /// `upper_bounds` keeps everything, in order, for the rest.
    own_upper: FxHashMap<TyId, OwnUpper>,
    /// The variable each link's copy was made from: `copy -> var`.
    link_sources: FxHashMap<TyId, TyId>,
    /// Instances of imported types, by `Frozen::inst`.
    pub(crate) instances: Vec<Instance>,
    /// Name slots a narrowing intersects: their uses under a guard bound
    /// them, not the expression slot `constrain_equal` linked them to.
    pub(crate) narrowed: FxHashSet<TyId>,
}

impl TypeStorage {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            current_level: 0,
            equiv_pairs: Vec::new(),
            op_results: Default::default(),
            merge_results: Default::default(),
            op_inflow: FxHashMap::default(),
            default_values: FxHashSet::default(),
            value_lits: FxHashSet::default(),
            own_upper: FxHashMap::default(),
            link_sources: FxHashMap::default(),
            narrowed: FxHashSet::default(),
            instances: Vec::new(),
        }
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            entries: Vec::with_capacity(cap),
            current_level: 0,
            equiv_pairs: Vec::new(),
            op_results: Default::default(),
            merge_results: Default::default(),
            op_inflow: FxHashMap::default(),
            default_values: FxHashSet::default(),
            value_lits: FxHashSet::default(),
            own_upper: FxHashMap::default(),
            link_sources: FxHashMap::default(),
            narrowed: FxHashSet::default(),
            instances: Vec::new(),
        }
    }

    /// Record that `a` and `b` are considered equal by `constrain_equal`.
    /// Self-pairs are dropped (no-op for the DSU).
    pub fn record_equiv(&mut self, a: TyId, b: TyId) {
        if a != b {
            self.equiv_pairs.push((a, b));
        }
    }

    /// Mark `id` as (part of) a default value. Idempotent.
    pub fn mark_default_value(&mut self, id: TyId) {
        self.default_values.insert(id);
    }

    /// True iff `id` was marked by `mark_default_value`.
    pub fn is_default_value(&self, id: TyId) -> bool {
        self.default_values.contains(&id)
    }

    pub fn mark_value_lit(&mut self, id: TyId) {
        self.value_lits.insert(id);
    }

    /// True iff `id` is the literal type of a string literal expression.
    pub fn is_value_lit(&self, id: TyId) -> bool {
        self.value_lits.contains(&id)
    }

    /// Give `to`, a copy of `from`, `from`'s value-literal mark.
    pub fn copy_value_lit_mark(&mut self, from: TyId, to: TyId) {
        if self.is_value_lit(from) {
            self.mark_value_lit(to);
        }
    }

    /// Allocate a fresh type variable at the current level.
    pub fn new_var(&mut self) -> TyId {
        let id = TyId(self.entries.len() as u32);
        self.entries.push(TypeEntry::Variable(TypeVariable {
            lower_bounds: SmallVec::new(),
            upper_bounds: SmallVec::new(),
            level: self.current_level,
            carries_op: false,
        }));
        id
    }

    /// A fresh type variable at `level`, or the current level if lower.
    pub fn new_var_at(&mut self, level: u32) -> TyId {
        let id = self.new_var();
        self.set_var_level(id, level.min(self.current_level));
        id
    }

    /// A new instance of the type at `root`, whose variables live at `level`.
    pub(crate) fn new_instance(&mut self, level: u32, root: lang_ty::SRef) -> u32 {
        let inst = self.instances.len() as u32;
        self.instances.push(Instance {
            level,
            root,
            vars: None,
        });
        inst
    }

    /// Move `inst` and the instances nested in it to `level` where `move_to`
    /// says so, pushing the variables of those it moved onto `vars`.
    pub(crate) fn relevel_instance(
        &mut self,
        inst: u32,
        level: u32,
        move_to: fn(u32, u32) -> bool,
        vars: &mut Vec<TyId>,
    ) {
        let mut stack = vec![inst];
        while let Some(inst) = stack.pop() {
            let inst = self.instance_mut(inst);
            if !move_to(inst.level, level) {
                continue;
            }
            inst.level = level;
            let Some(iv) = &inst.vars else {
                continue;
            };
            vars.extend(iv.vars.values());
            stack.extend(iv.nested.values().copied());
        }
    }

    pub(crate) fn instance(&self, inst: u32) -> &Instance {
        &self.instances[inst as usize]
    }

    pub(crate) fn instance_mut(&mut self, inst: u32) -> &mut Instance {
        &mut self.instances[inst as usize]
    }

    /// Store a concrete (non-variable) type and return its TyId.
    pub fn new_concrete(&mut self, ty: Ty<TyId>) -> TyId {
        let id = TyId(self.entries.len() as u32);
        self.entries.push(TypeEntry::Concrete(ty));
        id
    }

    /// Get the entry for a TyId.
    pub fn get(&self, id: TyId) -> &TypeEntry {
        &self.entries[id.0 as usize]
    }

    /// Get a mutable reference to the entry. Used internally.
    fn get_mut(&mut self, id: TyId) -> &mut TypeEntry {
        &mut self.entries[id.0 as usize]
    }

    /// If `id` is a variable, return a reference to its TypeVariable.
    pub fn get_var(&self, id: TyId) -> Option<&TypeVariable> {
        match self.get(id) {
            TypeEntry::Variable(v) => Some(v),
            TypeEntry::Concrete(_) => None,
        }
    }

    /// Bound lists up to this length are deduplicated on insert (linear scan).
    /// Beyond it, duplicates are accepted: the O(refs²) accumulation this
    /// guards against comes from many references each re-adding a few bounds
    /// (short lists), while vars with hundreds of bounds (16K-field attrset
    /// merges in hackage-packages.nix) have mostly-distinct bounds where the
    /// scan itself becomes the quadratic cost.
    const BOUND_DEDUP_SCAN_LIMIT: usize = 32;

    /// Record that `bound` is a lower bound of variable `var` (bound <: var).
    /// Idempotent for short bound lists — see [`Self::BOUND_DEDUP_SCAN_LIMIT`].
    pub fn add_lower_bound(&mut self, var: TyId, bound: TyId) {
        match self.get_mut(var) {
            TypeEntry::Variable(v) => {
                if v.lower_bounds.len() > Self::BOUND_DEDUP_SCAN_LIMIT
                    || !v.lower_bounds.contains(&bound)
                {
                    v.lower_bounds.push(bound);
                }
            }
            TypeEntry::Concrete(_) => {
                debug_assert!(false, "add_lower_bound called on concrete type {var:?}");
            }
        }
    }

    /// Record that `bound` is an upper bound of variable `var` (var <: bound).
    /// Idempotent for short bound lists — see [`Self::BOUND_DEDUP_SCAN_LIMIT`].
    pub fn add_upper_bound(&mut self, var: TyId, bound: TyId) {
        if !self.push_upper(var, bound) {
            return;
        }
        if let Some(own) = self.own_upper.get_mut(&var) {
            own.bounds.push(bound);
        }
        if self.get_var(var).is_some_and(|v| v.carries_op) {
            let result = self.op_inflow.get(&var).copied().unwrap_or(var);
            self.spread_inflow(result, bound);
        }
    }

    /// Record `ret` as the result of `op(lhs, rhs)`.
    pub(crate) fn set_op_result(&mut self, ret: TyId, op: (lang_ast::OverloadBinOp, TyId, TyId)) {
        self.op_results.insert(ret, op);
        self.spread_from(ret);
    }

    /// Record `ret` as the result of `lhs // rhs`.
    pub(crate) fn set_merge_result(&mut self, ret: TyId, operands: (TyId, TyId)) {
        self.merge_results.insert(ret, operands);
        self.spread_from(ret);
    }

    /// Carry `result` from `ret` to the variables already above it.
    fn spread_from(&mut self, ret: TyId) {
        let TypeEntry::Variable(v) = &mut self.entries[ret.0 as usize] else {
            return;
        };
        v.carries_op = true;
        let uppers: SmallVec<[TyId; 4]> = self.upper_bounds_below(ret, 0).iter().copied().collect();
        for upper in uppers {
            self.spread_inflow(ret, upper);
        }
    }

    /// Mark `var` as carrying `result` if nothing else flows into it yet.
    fn take_inflow(&mut self, result: TyId, var: TyId) -> bool {
        let TypeEntry::Variable(v) = &mut self.entries[var.0 as usize] else {
            return false;
        };
        if v.carries_op || !v.lower_bounds.is_empty() {
            return false;
        }
        v.carries_op = true;
        self.op_inflow.insert(var, result);
        true
    }

    /// Carry `result` into `var` and on up through variables with no lower
    /// bounds, not across instantiation links: a copy is another use.
    fn spread_inflow(&mut self, result: TyId, var: TyId) {
        if !self.take_inflow(result, var) {
            return;
        }
        let mut todo: SmallVec<[TyId; 8]> = SmallVec::from_slice(self.upper_bounds_below(var, 0));
        while let Some(var) = todo.pop() {
            if self.take_inflow(result, var) {
                todo.extend_from_slice(self.upper_bounds_below(var, 0));
            }
        }
    }

    /// Record the instantiation link `var <: copy`, where `copy` is a
    /// variable extrusion made from `var`. An upper bound like any other,
    /// except that [`Self::upper_bounds_below`] can leave it out.
    pub fn add_link(&mut self, var: TyId, copy: TyId) {
        let entry = &self.entries[var.0 as usize];
        if let (Entry::Vacant(slot), TypeEntry::Variable(v)) = (self.own_upper.entry(var), entry) {
            slot.insert(OwnUpper {
                bounds: v.upper_bounds.clone(),
                first_link: copy,
            });
        }
        self.push_upper(var, copy);
        self.link_sources.insert(copy, var);
    }

    /// The upper bounds of `var` an extrusion copying those below `end`
    /// must look at, in order: all of them if `var` has a link below `end`
    /// (it belongs to an earlier scheme too, whose copies' links count
    /// here), else those other than links.
    pub fn upper_bounds_below(&self, var: TyId, end: usize) -> &[TyId] {
        if let Some(own) = self.own_upper.get(&var) {
            // Links are fresh variables, so the first is the lowest.
            if usize::from(own.first_link) >= end {
                return &own.bounds;
            }
        }
        self.get_var(var).map_or(&[], |v| &v.upper_bounds)
    }

    /// Push `bound` onto `var`'s upper bounds unless already there (short
    /// lists only). Returns whether it was pushed.
    fn push_upper(&mut self, var: TyId, bound: TyId) -> bool {
        match self.get_mut(var) {
            TypeEntry::Variable(v) => {
                let new = v.upper_bounds.len() > Self::BOUND_DEDUP_SCAN_LIMIT
                    || !v.upper_bounds.contains(&bound);
                if new {
                    v.upper_bounds.push(bound);
                }
                new
            }
            TypeEntry::Concrete(_) => {
                debug_assert!(false, "add_upper_bound called on concrete type {var:?}");
                false
            }
        }
    }

    /// Update the level of a variable. Used to lift pre-allocated vars
    /// to the SCC group level so they are correctly generalizable.
    pub fn set_var_level(&mut self, id: TyId, level: u32) {
        match self.get_mut(id) {
            TypeEntry::Variable(v) => v.level = level,
            TypeEntry::Concrete(_) => {
                debug_assert!(false, "set_var_level called on concrete type {id:?}");
            }
        }
    }

    /// Set the level new variables are created at; returns the previous one.
    pub fn set_level(&mut self, level: u32) -> u32 {
        std::mem::replace(&mut self.current_level, level)
    }

    /// Replace a Variable entry with a Concrete entry in-place.
    ///
    /// The TyId remains valid — all existing references (bounds, caches) that
    /// point to this slot now see a Concrete type instead of a Variable. This
    /// is the core primitive for bounds graph compaction: fully-determined
    /// variables (pinned between identical concrete bounds) become constants.
    pub fn replace_var_with_concrete(&mut self, id: TyId, ty: Ty<TyId>) {
        debug_assert!(matches!(self.get(id), TypeEntry::Variable(_)));
        *self.get_mut(id) = TypeEntry::Concrete(ty);
        self.own_upper.remove(&id);

        // A link's copy turned concrete is a concrete upper bound of its
        // source like any other: pinning sees it.
        if let Some(source) = self.link_sources.remove(&id) {
            if let Some(own) = self.own_upper.get_mut(&source) {
                own.bounds.push(id);
            }
        }
    }

    /// Sort and deduplicate the bounds vectors of a variable. No-op for
    /// concrete entries. Reduces memory and speeds up subsequent bounds walks
    /// (extrusion, constraint propagation) by removing redundant entries.
    pub fn dedup_bounds(&mut self, id: TyId) {
        if let TypeEntry::Variable(v) = self.get_mut(id) {
            v.lower_bounds.sort_unstable_by_key(|t| t.0);
            v.lower_bounds.dedup();
            v.upper_bounds.sort_unstable_by_key(|t| t.0);
            v.upper_bounds.dedup();
        }
        if let Some(own) = self.own_upper.get_mut(&id) {
            own.bounds.sort_unstable_by_key(|t| t.0);
            own.bounds.dedup();
        }
    }

    /// Number of entries (variables + concrete types) in the storage.
    pub fn len(&self) -> usize {
        self.entries.len()
    }
}
