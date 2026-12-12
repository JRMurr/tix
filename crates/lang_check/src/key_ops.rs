// ==============================================================================
// Key operators — `Keys(R)`, `Pick(R, K)`, `Omit(R, K)`, `Record(K, T)`
// ==============================================================================
//
// Variance is documented on `lang_ty::KeyOp`. Every operator over a concrete
// argument is rewritten when interned: `Keys` to a union of literal keys (or
// `string`), the others to plain records. A `Ty::KeyOp` node survives only
// while its record argument (`Keys`/`Pick`/`Omit`) or key argument (`Record`)
// is not concrete, typically a variable of a generic signature.
//
// On such a node, `constrain` turns a constraint into an upper bound on the
// argument, as `Map` does (all rules are monotone: they never inspect a
// variable's current bounds):
//
// - `Keys(r) <: T`: `r` may only have the keys in `T`'s strings. `T ⊇ string`
//   bounds `r` by `{ ... }`; literals `"a" | "b"` by the closed `{ a?, b? }`.
// - `Pick(r, K) <: S` / `Omit(r, K) <: S`: `r` gets `S`'s fields that survive
//   the operator. A required field of `S` the operator removes is an error.
// - `Record(k, T) <: S`: `T` flows into each field of `S`; a closed `S`
//   bounds `k` by its field names.
// - `sub <: Record(k, T)`: `sub`'s fields flow into `T`, its names into `k`.
//
// What the rules can't express is accepted (permissive, never order
// dependent): a literal or record flowing into `Keys`/`Pick`/`Omit` of a
// variable, a `Pick(r, K) <: S` with `S` closed not rejecting `r`'s keys in
// `K` that `S` lacks, and `Record(k, T)` not detecting a required field of
// `S` missing from `k`. In positive position, display expands the argument's
// lower bounds and rewrites the operator.

use comment_parser::{ParsedTy, ParsedTyRef};
use lang_ty::{AttrSetTy, KeyOp, KeySet, OutputTy, PrimitiveTy, RecordKeys, Ty, TyRef, TypeArena};
use rustc_hash::FxHashSet;
use smol_str::SmolStr;

use crate::storage::TypeEntry;
use crate::type_table::LitOrigin;
use crate::{CheckCtx, InferenceError, TyId};

// ==============================================================================
// Key sets
// ==============================================================================

/// `op` with its `Pick`/`Omit` key argument resolved through `lookup` to a
/// literal key set. `None` if it is not one.
pub(crate) fn parsed_key_sets<'a>(
    op: &KeyOp<ParsedTyRef, ParsedTyRef>,
    lookup: &impl Fn(&str) -> Option<&'a ParsedTy>,
) -> Option<KeyOp<ParsedTyRef>> {
    let keys = match op.key_set() {
        Some(keys) => Some(parsed_key_set(&keys.0, lookup)?),
        None => None,
    };
    Some(op.map_both(ParsedTyRef::clone, |_| {
        keys.clone().expect("key argument resolved above")
    }))
}

fn parsed_key_set<'a>(
    ty: &ParsedTy,
    lookup: &impl Fn(&str) -> Option<&'a ParsedTy>,
) -> Option<KeySet> {
    match &*ty.resolve_alias(lookup) {
        ParsedTy::StrLit(text) => Some(KeySet::from([text.clone()])),
        ParsedTy::Union(members) => {
            let mut keys = KeySet::new();
            for member in members {
                keys.extend(parsed_key_set(&member.0, lookup)?);
            }
            Some(keys)
        }
        ParsedTy::KeyOp(KeyOp::Keys(src)) => match &*src.0.resolve_alias(lookup) {
            ParsedTy::AttrSet(attr) => match attr.record_keys() {
                RecordKeys::Named(keys) => Some(keys),
                RecordKeys::Any => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// How `key_bound` treats a non-string atom (`int`, `bool`, ...).
#[derive(Clone, Copy)]
enum NonString {
    /// Contains no keys: a bound on keys.
    NoKeys,
    /// Not a key type: an argument that must be keys.
    Reject,
}

impl CheckCtx<'_> {
    // ==========================================================================
    // Interning
    // ==========================================================================

    /// `op` with `Pick`/`Omit`'s key argument `keys` (an interned type),
    /// reduced when its arguments are concrete. Keys that are not a literal
    /// union degrade to ⊤.
    pub(crate) fn intern_key_op(&mut self, op: KeyOp<TyId, TyId>) -> TyId {
        let keys = match op.key_set() {
            Some(&keys) => match self.literal_keys(keys) {
                Some(keys) => Some(keys),
                None => {
                    log::debug!("{} keys {keys:?} are not literal strings", op.keyword());
                    return self.new_var();
                }
            },
            None => None,
        };
        let op = op.map_both(|&arg| arg, |_| keys.clone().expect("resolved above"));

        // `Record`'s keys are not bounded by `string`: a positive variable
        // with an atom upper bound displays as the atom, losing `k` in
        // `[k] -> (k -> a) -> Record(k, a)`.
        match self.reduce_key_op(&op) {
            Some(reduced) => reduced,
            None => self.alloc_concrete(Ty::KeyOp(op)),
        }
    }

    /// `op` rewritten when its argument is concrete.
    pub(crate) fn reduce_key_op(&mut self, op: &KeyOp<TyId>) -> Option<TyId> {
        if let KeyOp::Record { keys, value } = *op {
            let keys = self.key_bound(keys, NonString::Reject)?;
            return Some(self.alloc_concrete(Ty::AttrSet(AttrSetTy::of_keys(&keys, value))));
        }

        let src = *op.src().expect("Keys/Pick/Omit have a record argument");
        let record = self.map_src_record(src)?;
        Some(match op {
            KeyOp::Keys(_) => {
                let keys = record.record_keys();
                self.alloc_record_keys(&keys)
            }
            KeyOp::Pick(_, keys) => {
                let picked = record.pick(keys, || self.new_var());
                self.alloc_concrete(Ty::AttrSet(picked))
            }
            KeyOp::Omit(_, keys) => self.alloc_concrete(Ty::AttrSet(record.omit(keys))),
            KeyOp::Record { .. } => unreachable!("handled above"),
        })
    }

    /// The literal key set `ty` stands for, through aliases.
    fn literal_keys(&self, ty: TyId) -> Option<KeySet> {
        match self.key_bound(ty, NonString::Reject)? {
            RecordKeys::Named(keys) => Some(keys),
            RecordKeys::Any => None,
        }
    }

    /// The strings in a concrete type, for keys. `None` for a variable, a
    /// record, a list or a function.
    fn key_bound(&self, ty: TyId, non_string: NonString) -> Option<RecordKeys> {
        lang_ast::stack::with_stack(|| match self.types.storage.get(ty) {
            TypeEntry::Variable(_) => None,
            TypeEntry::Concrete(concrete) => match concrete {
                Ty::StrLit(text) => Some(RecordKeys::Named(KeySet::from([text.clone()]))),
                Ty::Primitive(PrimitiveTy::String) => Some(RecordKeys::Any),
                Ty::Primitive(_) | Ty::Pred(_) => match non_string {
                    NonString::NoKeys => Some(RecordKeys::Named(KeySet::new())),
                    NonString::Reject => None,
                },
                Ty::Union(a, b) => {
                    let (a, b) = (*a, *b);
                    let a = self.key_bound(a, non_string)?;
                    Some(a.union(self.key_bound(b, non_string)?))
                }
                Ty::Named(_, inner) => self.key_bound(*inner, non_string),
                _ => None,
            },
        })
    }

    /// `Keys` of a record with `keys`: a union of declared literals, `string`,
    /// or ⊥ (an unbounded variable) for none.
    fn alloc_record_keys(&mut self, keys: &RecordKeys) -> TyId {
        let RecordKeys::Named(names) = keys else {
            return self.alloc_prim(PrimitiveTy::String);
        };
        names
            .iter()
            .map(|name| self.types.alloc_str_lit(name.clone(), LitOrigin::Declared))
            .collect::<Vec<_>>()
            .into_iter()
            .reduce(|acc, lit| self.alloc_concrete(Ty::Union(acc, lit)))
            .unwrap_or_else(|| self.new_var())
    }

    // ==========================================================================
    // Constrain rules
    // ==========================================================================

    /// `op <: sup`, `sup` not an intersection.
    pub(crate) fn constrain_key_op_sub(
        &mut self,
        sub_id: TyId,
        op: &KeyOp<TyId>,
        sup_id: TyId,
        sup: &Ty<TyId>,
    ) -> Result<(), InferenceError> {
        if let Some(reduced) = self.reduce_key_op(op) {
            return self.constrain(reduced, sup_id);
        }

        let mismatch = || {
            Err(InferenceError::TypeMismatch(Box::new((
                Ty::KeyOp(op.clone()),
                sup.clone(),
            ))))
        };

        match (op, sup) {
            (_, &Ty::Union(a, b)) if self.key_bound(sup_id, NonString::NoKeys).is_none() => {
                self.constrain_rhs_union(&Ty::KeyOp(op.clone()), a, b, sub_id)
            }
            (&KeyOp::Keys(src), _) => match self.key_bound(sup_id, NonString::NoKeys) {
                Some(bound) => self.constrain_keys_within(src, bound),
                // Keys of two non-concrete records can't be compared.
                None if matches!(sup, Ty::KeyOp(KeyOp::Keys(_)) | Ty::Neg(_)) => Ok(()),
                None => mismatch(),
            },
            (KeyOp::Pick(src, keys), Ty::AttrSet(sup)) => self.constrain_pick(*src, keys, sup),
            (KeyOp::Omit(src, keys), Ty::AttrSet(sup)) => self.constrain_omit(*src, keys, sup),
            (&KeyOp::Record { keys, value }, Ty::AttrSet(sup)) => {
                self.constrain_record(keys, value, sup)
            }
            // Approximation: records whose fields depend on a variable are
            // not related to each other.
            (_, Ty::Map { .. } | Ty::KeyOp(_) | Ty::Neg(_)) if op.is_record() => Ok(()),
            _ => mismatch(),
        }
    }

    /// `sub <: op`, `sub` not a union, an intersection or a key operator.
    pub(crate) fn constrain_key_op_sup(
        &mut self,
        sub: &Ty<TyId>,
        sub_id: TyId,
        op: &KeyOp<TyId>,
    ) -> Result<(), InferenceError> {
        if let Some(reduced) = self.reduce_key_op(op) {
            return self.constrain(sub_id, reduced);
        }

        match (sub, op) {
            (Ty::AttrSet(attr), &KeyOp::Record { keys, value }) => {
                self.constrain_into_record(attr, keys, value)
            }
            // Approximation: which keys a variable record has is unknown.
            (Ty::StrLit(_) | Ty::Primitive(PrimitiveTy::String) | Ty::Neg(_), KeyOp::Keys(_)) => {
                Ok(())
            }
            (Ty::AttrSet(_) | Ty::Map { .. } | Ty::Neg(_), _) if op.is_record() => Ok(()),
            _ => Err(InferenceError::TypeMismatch(Box::new((
                sub.clone(),
                Ty::KeyOp(op.clone()),
            )))),
        }
    }

    /// `Keys(src) <: bound`: `src` has no other keys.
    fn constrain_keys_within(
        &mut self,
        src: TyId,
        bound: RecordKeys,
    ) -> Result<(), InferenceError> {
        let shape = match bound {
            RecordKeys::Any => AttrSetTy {
                open: true,
                ..AttrSetTy::new()
            },
            RecordKeys::Named(keys) => {
                let fields = keys.iter().map(|key| (key.clone(), self.new_var()));
                AttrSetTy {
                    fields: fields.collect(),
                    optional_fields: keys,
                    ..AttrSetTy::new()
                }
            }
        };
        let shape = self.alloc_concrete(Ty::AttrSet(shape));
        self.constrain(src, shape)
    }

    /// `Pick(src, keys) <: sup`: each picked field of `sup` is `src`'s; a
    /// picked key `sup` doesn't name falls under its dyn field.
    fn constrain_pick(
        &mut self,
        src: TyId,
        keys: &KeySet,
        sup: &AttrSetTy<TyId>,
    ) -> Result<(), InferenceError> {
        if let Some(field) = removed_required_field(sup, |key| !keys.contains(key)) {
            return Err(InferenceError::MissingField {
                field,
                available: keys.iter().cloned().collect(),
            });
        }

        let mut shape = AttrSetTy {
            open: true,
            ..AttrSetTy::new()
        };
        for key in keys {
            let field = match (sup.fields.get(key), sup.dyn_ty) {
                (Some(&field), _) => field,
                (None, Some(dyn_ty)) => dyn_ty,
                (None, None) => continue,
            };
            if !sup.fields.contains_key(key) || sup.optional_fields.contains(key) {
                shape.optional_fields.insert(key.clone());
            }
            shape.fields.insert(key.clone(), field);
        }

        let shape = self.alloc_concrete(Ty::AttrSet(shape));
        self.constrain(src, shape)
    }

    /// `Omit(src, keys) <: sup`: `src` is `sup` with the omitted keys free.
    fn constrain_omit(
        &mut self,
        src: TyId,
        keys: &KeySet,
        sup: &AttrSetTy<TyId>,
    ) -> Result<(), InferenceError> {
        if let Some(field) = removed_required_field(sup, |key| keys.contains(key)) {
            return Err(InferenceError::MissingField {
                field,
                available: Vec::new(),
            });
        }

        let mut shape = sup.omit(keys);
        // A closed `sup` still lets `src` have the omitted keys.
        if !sup.open {
            for key in keys {
                shape.fields.insert(key.clone(), self.new_var());
                shape.optional_fields.insert(key.clone());
            }
        }

        let shape = self.alloc_concrete(Ty::AttrSet(shape));
        self.constrain(src, shape)
    }

    /// `Record(keys, value) <: sup`.
    fn constrain_record(
        &mut self,
        keys: TyId,
        value: TyId,
        sup: &AttrSetTy<TyId>,
    ) -> Result<(), InferenceError> {
        for &field in sup.fields.values().chain(sup.dyn_ty.iter()) {
            self.constrain(value, field)?;
        }

        if sup.open || sup.dyn_ty.is_some() || sup.fields.is_empty() {
            return Ok(());
        }
        let names =
            self.alloc_record_keys(&RecordKeys::Named(sup.fields.keys().cloned().collect()));
        self.constrain(keys, names)
    }

    /// `sub <: Record(keys, value)`.
    fn constrain_into_record(
        &mut self,
        sub: &AttrSetTy<TyId>,
        keys: TyId,
        value: TyId,
    ) -> Result<(), InferenceError> {
        for &field in sub.fields.values().chain(sub.dyn_ty.iter()) {
            self.constrain(field, value)?;
        }

        if let RecordKeys::Named(names) = sub.record_keys() {
            if names.is_empty() {
                return Ok(());
            }
        }
        let names = self.alloc_record_keys(&sub.record_keys());
        self.constrain(names, keys)
    }
}

/// A required field of `sup` that `removed` drops.
fn removed_required_field(
    sup: &AttrSetTy<TyId>,
    removed: impl Fn(&SmolStr) -> bool,
) -> Option<SmolStr> {
    sup.fields
        .keys()
        .find(|key| removed(key) && !sup.optional_fields.contains(*key))
        .cloned()
}

// ==============================================================================
// Output-level reduction (canonicalization)
// ==============================================================================

/// `op` rewritten when its record argument is a record or a union of
/// records. `record_keys` is `Record`'s key set, computed by the caller (it
/// must see literals that display widens to `string`).
pub(crate) fn reduce_output_key_op(
    arena: &mut TypeArena,
    op: &KeyOp<TyRef>,
    record_keys: Option<RecordKeys>,
) -> Option<TyRef> {
    if let KeyOp::Record { value, .. } = *op {
        let record = AttrSetTy::of_keys(&record_keys?, value);
        return Some(arena.intern(OutputTy::AttrSet(record)));
    }

    let src = *op.src().expect("Keys/Pick/Omit have a record argument");
    let records = output_records(arena, src)?;
    let reduced: Vec<TyRef> = records
        .iter()
        .map(|record| match op {
            KeyOp::Keys(_) => output_record_keys(arena, &record.record_keys()),
            KeyOp::Pick(_, keys) => {
                let picked = record.pick(keys, || arena.intern(OutputTy::Top));
                arena.intern(OutputTy::AttrSet(picked))
            }
            KeyOp::Omit(_, keys) => arena.intern(OutputTy::AttrSet(record.omit(keys))),
            KeyOp::Record { .. } => unreachable!("handled above"),
        })
        .collect();

    Some(match reduced.as_slice() {
        [single] => *single,
        _ => arena.intern(OutputTy::Union(reduced)),
    })
}

/// `ty` as records: one, or a union's members.
fn output_records(arena: &TypeArena, ty: TyRef) -> Option<Vec<AttrSetTy<TyRef>>> {
    match &arena[arena.unwrap_named(ty)] {
        OutputTy::AttrSet(attr) => Some(vec![attr.clone()]),
        OutputTy::Union(members) => {
            let mut records = Vec::new();
            for &member in members {
                records.extend(output_records(arena, member)?);
            }
            Some(records)
        }
        _ => None,
    }
}

fn output_record_keys(arena: &mut TypeArena, keys: &RecordKeys) -> TyRef {
    let RecordKeys::Named(names) = keys else {
        return arena.intern(OutputTy::Primitive(PrimitiveTy::String));
    };
    let lits: Vec<TyRef> = names
        .iter()
        .map(|name| arena.intern(OutputTy::StrLit(name.clone())))
        .collect();
    match lits.as_slice() {
        [] => arena.intern(OutputTy::Bottom),
        [single] => *single,
        _ => arena.intern(OutputTy::Union(lits)),
    }
}

/// The keys among `ty`'s lower bounds, for `Record`'s display. `None` while
/// a bound is not a string type, or `ty` has no bounds.
pub(crate) fn lower_record_keys(
    storage: &crate::storage::TypeStorage,
    ty: TyId,
) -> Option<RecordKeys> {
    let mut visited = FxHashSet::default();
    let mut keys = RecordKeys::Named(KeySet::new());
    collect_lower_keys(storage, ty, &mut visited, &mut keys)?;
    match &keys {
        RecordKeys::Named(names) if names.is_empty() => None,
        _ => Some(keys),
    }
}

/// Adds `ty`'s keys to `keys`. `None` for a non-string.
fn collect_lower_keys(
    storage: &crate::storage::TypeStorage,
    ty: TyId,
    visited: &mut FxHashSet<TyId>,
    keys: &mut RecordKeys,
) -> Option<()> {
    if !visited.insert(ty) {
        return Some(());
    }
    lang_ast::stack::with_stack(|| match storage.get(ty) {
        TypeEntry::Variable(var) => {
            for &bound in &var.lower_bounds {
                collect_lower_keys(storage, bound, visited, keys)?;
            }
            Some(())
        }
        TypeEntry::Concrete(Ty::StrLit(text)) => {
            if let RecordKeys::Named(names) = keys {
                names.insert(text.clone());
            }
            Some(())
        }
        TypeEntry::Concrete(Ty::Primitive(PrimitiveTy::String)) => {
            *keys = RecordKeys::Any;
            Some(())
        }
        TypeEntry::Concrete(Ty::Union(a, b)) => {
            let (a, b) = (*a, *b);
            collect_lower_keys(storage, a, visited, keys)?;
            collect_lower_keys(storage, b, visited, keys)
        }
        TypeEntry::Concrete(Ty::Named(_, inner)) => {
            let inner = *inner;
            collect_lower_keys(storage, inner, visited, keys)
        }
        TypeEntry::Concrete(_) => None,
    })
}
