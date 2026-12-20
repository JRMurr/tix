// ==============================================================================
// Mapped types — `Map(src, k -> a -> T)`, `Partial(src)`, `Required(src)`
// ==============================================================================
//
// `Map(R, M)` is `R`'s fields, each of type `T[k := "key", a := field]`
// (`k := string` for the dyn field).
// Optionality and openness come from `R`. `Partial(R)`/`Required(R)` are a Map
// with the identity mapper whose `MapMods` make every named field
// optional/required.
//
// The mapper `M` is a template: variables local to it (occurring nowhere else
// in the annotation) are interned as `Ty::TyVar` quantifiers and replaced per
// field (`instantiate`). Variables shared with the enclosing signature are
// ordinary inference variables, so they are not copied. Polymorphism of the
// whole signature still goes through extrusion, which treats quantifiers as
// leaves.
//
// When `R` is a concrete record the Map is rewritten to a plain record. A Map
// node only survives while `R` is (or contains) a type variable; `constrain`
// then relates it to record supertypes through `R`'s upper bound.

use comment_parser::{ParsedTy, TypeVarValue};
use lang_ty::TyNode;
use lang_ty::{AttrSetTy, MapMods, PrimitiveTy, SArena, SNode, SRef, Ty};
use rustc_hash::{FxHashMap, FxHashSet};
use smol_str::SmolStr;

use crate::storage::TypeEntry;
use crate::type_table::LitOrigin;
use crate::{CheckCtx, InferenceError, TyId};

/// Quantifier substitution for one mapper instance.
type Instance = FxHashMap<TyId, TyId>;

/// The parts of a `Ty::Map` node.
#[derive(Clone, Copy, Debug)]
pub(crate) struct MapTy {
    pub src: TyId,
    pub mapper: TyId,
    pub mods: MapMods,
}

impl MapTy {
    pub fn new(src: TyId, mapper: TyId, mods: MapMods) -> Self {
        Self { src, mapper, mods }
    }

    fn ty(self) -> Ty<TyId> {
        Ty::Map {
            src: self.src,
            mapper: self.mapper,
            mods: self.mods,
        }
    }
}

impl CheckCtx<'_> {
    /// A mapper-local type variable. Its reserved slot gives it an id of its
    /// own in canonicalized output.
    pub(crate) fn new_mapper_local(&mut self) -> TyId {
        let slot = self.new_var();
        self.alloc_concrete(Ty::TyVar(slot.0))
    }

    /// `Map(src, mapper)`: a plain record when `src` is a concrete one. A
    /// mapper that is not `k -> a -> T` (an alias to something else) degrades
    /// to ⊤.
    pub(crate) fn intern_map(&mut self, src: TyId, mapper: TyId, mods: MapMods) -> TyId {
        if self.mapper_parts(mapper).is_none() {
            log::debug!("Map mapper {mapper:?} is not a function type");
            return self.new_var();
        }

        let Some(record) = self.map_src_record(src) else {
            return self.alloc_concrete(Ty::Map { src, mapper, mods });
        };

        // A mapper param that rejects a field type (`k -> int -> T` over a
        // string field) degrades to ⊤ as well.
        self.map_record(&record, mapper, mods)
            .unwrap_or_else(|err| {
                log::debug!("Map over a concrete record failed: {err:?}");
                self.new_var()
            })
    }

    /// `Map(src, mapper)` for each record `src` may be. `None` unless `src`
    /// has members and all are records.
    pub(crate) fn map_members(
        &mut self,
        src: TyId,
        mapper: TyId,
        mods: MapMods,
    ) -> Option<Vec<TyId>> {
        let members = self.operand_members(src, Self::resolve_operand_concrete);
        if members.is_empty() {
            return None;
        }

        members
            .into_iter()
            .map(|member| match member {
                Ty::AttrSet(record) => self.map_record(&record, mapper, mods).ok(),
                _ => None,
            })
            .collect()
    }

    /// `src` as a concrete record, following aliases and materializing
    /// frozen imports. `None` while it is a variable or a set operation.
    pub(crate) fn map_src_record(&mut self, src: TyId) -> Option<AttrSetTy<TyId>> {
        match self.types.storage.get(src) {
            TypeEntry::Variable(_) => None,
            TypeEntry::Concrete(Ty::AttrSet(attr)) => Some(attr.clone()),
            TypeEntry::Concrete(Ty::Named(_, inner)) => {
                let inner = *inner;
                self.map_src_record(inner)
            }
            TypeEntry::Concrete(Ty::Frozen(frozen)) => {
                let frozen = frozen.clone();
                let root = frozen.ty.arena().unwrap_named(frozen.ty.node);
                if !matches!(frozen.ty.arena().get(root), SNode::AttrSet(_)) {
                    return None;
                }
                let materialized = self.materialize(&frozen);
                self.map_src_record(materialized)
            }
            TypeEntry::Concrete(_) => None,
        }
    }

    /// The record `Map(record, mapper)` with `mods` applied.
    pub(crate) fn map_record(
        &mut self,
        record: &AttrSetTy<TyId>,
        mapper: TyId,
        mods: MapMods,
    ) -> Result<TyId, InferenceError> {
        let mut fields = lang_ty::FieldMap::new();
        for (key, &field) in &record.fields {
            fields.insert(key.clone(), self.apply_mapper(mapper, Some(key), field)?);
        }
        let dyn_ty = match record.dyn_ty {
            Some(field) => Some(self.apply_mapper(mapper, None, field)?),
            None => None,
        };

        Ok(self.alloc_concrete(Ty::AttrSet(AttrSetTy {
            fields,
            dyn_ty,
            open: record.open,
            extras: lang_ty::Extras::new(mods.optional_fields(record), Default::default()),
        })))
    }

    /// `Map(src, mapper) <: sup` for a variable `src`: `src` gets `sup`'s
    /// field set as an upper bound, with a fresh β per field, and each mapped
    /// β flows into `sup`'s field. Under `Required`, `src` may omit any.
    pub(crate) fn constrain_map_attrset(
        &mut self,
        map: MapTy,
        sup: &AttrSetTy<TyId>,
    ) -> Result<(), InferenceError> {
        let MapTy { src, mapper, mods } = map;
        let optional = match mods {
            MapMods::AllRequired => sup.fields.keys().cloned().collect(),
            _ => sup.optional_fields().clone(),
        };
        let src_fields: lang_ty::FieldMap<_> = sup
            .fields
            .keys()
            .map(|key| (key.clone(), self.new_var()))
            .collect();
        let src_dyn = sup.dyn_ty.map(|_| self.new_var());
        let src_shape = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
            fields: src_fields.clone(),
            dyn_ty: src_dyn,
            open: sup.open,
            extras: lang_ty::Extras::new(optional, Default::default()),
        }));
        self.constrain(src, src_shape)?;

        for (key, &src_field) in &src_fields {
            let mapped = self.apply_mapper(mapper, Some(key), src_field)?;
            self.constrain(mapped, sup.fields[key])?;
        }
        if let (Some(src_dyn), Some(sup_dyn)) = (src_dyn, sup.dyn_ty) {
            let mapped = self.apply_mapper(mapper, None, src_dyn)?;
            self.constrain(mapped, sup_dyn)?;
        }

        Ok(())
    }

    /// The mapper's result for one field: `T[k := "name", a := field]`, with
    /// the mapper's other local variables fresh. The dyn field (`name` is
    /// `None`) has `k := string`. A param that is not a bare local
    /// (`string -> { .. } -> T`) is checked against its argument.
    fn apply_mapper(
        &mut self,
        mapper: TyId,
        name: Option<&SmolStr>,
        field: TyId,
    ) -> Result<TyId, InferenceError> {
        let Some((key, value, body)) = self.mapper_parts(mapper) else {
            return Ok(self.new_var());
        };

        let mut instance = Instance::default();
        let key_ty = match name {
            Some(name) => self.types.alloc_str_lit(name.clone(), LitOrigin::Declared),
            None => self.alloc_prim(PrimitiveTy::String),
        };
        self.bind_mapper_param(key, key_ty, &mut instance)?;
        self.bind_mapper_param(value, field, &mut instance)?;

        Ok(self.instantiate(body, &mut instance))
    }

    fn bind_mapper_param(
        &mut self,
        param: TyId,
        arg: TyId,
        instance: &mut Instance,
    ) -> Result<(), InferenceError> {
        if self.is_mapper_local(param) && !instance.contains_key(&param) {
            instance.insert(param, arg);
            return Ok(());
        }

        let param = self.instantiate(param, instance);
        self.constrain(arg, param)
    }

    /// `(k, a, T)` of a mapper `k -> a -> T`, through aliases.
    fn mapper_parts(&self, mapper: TyId) -> Option<(TyId, TyId, TyId)> {
        let (key, rest) = self.lambda_parts(mapper)?;
        let (value, body) = self.lambda_parts(rest)?;
        Some((key, value, body))
    }

    fn lambda_parts(&self, ty: TyId) -> Option<(TyId, TyId)> {
        match self.types.storage.get(ty) {
            TypeEntry::Concrete(Ty::Lambda { param, body }) => Some((*param, *body)),
            TypeEntry::Concrete(Ty::Named(_, inner)) => self.lambda_parts(*inner),
            _ => None,
        }
    }

    fn is_mapper_local(&self, ty: TyId) -> bool {
        matches!(
            self.types.storage.get(ty),
            TypeEntry::Concrete(Ty::TyVar(_))
        )
    }

    /// Copy `ty`, replacing mapper locals per `instance` (fresh variables for
    /// those not yet bound). Subtrees without locals are shared. A nested
    /// Map's mapper is left alone: its locals are its own.
    fn instantiate(&mut self, ty: TyId, instance: &mut Instance) -> TyId {
        if let Some(&done) = instance.get(&ty) {
            return done;
        }

        let concrete = match self.types.storage.get(ty) {
            TypeEntry::Variable(_) => return ty,
            TypeEntry::Concrete(Ty::TyVar(_)) => {
                let fresh = self.new_var();
                instance.insert(ty, fresh);
                return fresh;
            }
            TypeEntry::Concrete(
                Ty::Primitive(_) | Ty::Top | Ty::Bottom | Ty::StrLit(_) | Ty::Frozen(_),
            ) => return ty,
            TypeEntry::Concrete(concrete) => concrete.clone(),
        };

        // Guards against cycles (compaction can pin a recursive alias's
        // placeholder). Locals are never on a cycle.
        instance.insert(ty, ty);

        let mut go = |this: &mut Self, child: TyId| this.instantiate(child, instance);
        let copy = match concrete.clone() {
            Ty::List(elem) => Ty::List(go(self, elem)),
            Ty::Lambda { param, body } => Ty::Lambda {
                param: go(self, param),
                body: go(self, body),
            },
            Ty::AttrSet(attr) => Ty::AttrSet(AttrSetTy {
                fields: attr
                    .fields
                    .iter()
                    .map(|(key, &field)| (key.clone(), go(self, field)))
                    .collect(),
                dyn_ty: attr.dyn_ty.map(|d| go(self, d)),
                open: attr.open,
                extras: lang_ty::Extras::new(
                    attr.optional_fields().clone(),
                    attr.defaults()
                        .map(|(key, &default)| (key.clone(), go(self, default)))
                        .collect(),
                ),
            }),
            Ty::Neg(inner) => Ty::Neg(go(self, inner)),
            Ty::Pred(inner) => Ty::Pred(go(self, inner)),
            Ty::Inter(a, b) => Ty::Inter(go(self, a), go(self, b)),
            Ty::Union(a, b) => Ty::Union(go(self, a), go(self, b)),
            Ty::Named(name, inner) => Ty::Named(name, go(self, inner)),
            Ty::Map { src, mapper, mods } => Ty::Map {
                src: go(self, src),
                mapper,
                mods,
            },
            Ty::KeyOp(op) => Ty::KeyOp(op.map(|&arg| go(self, arg))),
            Ty::TyVar(_)
            | Ty::Primitive(_)
            | Ty::Top
            | Ty::Bottom
            | Ty::StrLit(_)
            | Ty::Frozen(_) => {
                unreachable!("handled above")
            }
        };

        let copy = if copy == concrete {
            ty
        } else {
            self.alloc_concrete(copy)
        };
        instance.insert(ty, copy);
        copy
    }
}

// ==============================================================================
// Mapper-local variables
// ==============================================================================
//
// A variable is local to a mapper when every occurrence is inside that mapper
// and not inside a nested Map's mapper (it is then local to the nested one).
// A variable whose occurrences span two mappers, or a mapper and the rest of
// the type, is shared.

/// Innermost mapper owning a variable's occurrences.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Owner<Id> {
    Outside,
    Mapper(Id),
}

/// Owners seen for one variable: one, or several (shared).
#[derive(Clone, Copy)]
enum Ownership<Id> {
    Single(Owner<Id>),
    Shared,
}

fn record_owner<V: std::hash::Hash + Eq, Id: Copy + Eq>(
    owners: &mut FxHashMap<V, Ownership<Id>>,
    var: V,
    owner: Owner<Id>,
) {
    owners
        .entry(var)
        .and_modify(|seen| {
            if let Ownership::Single(prev) = seen {
                if *prev != owner {
                    *seen = Ownership::Shared;
                }
            }
        })
        .or_insert(Ownership::Single(owner));
}

fn locals<V: Clone, Id>(owners: FxHashMap<V, Ownership<Id>>) -> Vec<V> {
    owners
        .into_iter()
        .filter(|(_, ownership)| matches!(ownership, Ownership::Single(Owner::Mapper(_))))
        .map(|(var, _)| var)
        .collect()
}

/// Generics of `ty` local to one of its mappers.
pub(crate) fn parsed_mapper_locals(ty: &ParsedTy) -> Vec<TypeVarValue> {
    let mut owners = FxHashMap::default();
    walk_parsed(ty, Owner::Outside, &mut owners);
    locals(owners)
}

fn walk_parsed(
    ty: &ParsedTy,
    owner: Owner<*const ParsedTy>,
    owners: &mut FxHashMap<TypeVarValue, Ownership<*const ParsedTy>>,
) {
    let mut go = |child: &ParsedTy| walk_parsed(child, owner, owners);
    match ty {
        ParsedTy::TyVar(var @ TypeVarValue::Generic(_)) => record_owner(owners, var.clone(), owner),
        ParsedTy::Map { src, mapper, .. } => {
            go(&src.0);
            walk_parsed(&mapper.0, Owner::Mapper(ty as *const _), owners);
        }
        ParsedTy::List(inner)
        | ParsedTy::Pred(inner)
        | ParsedTy::Neg(inner)
        | ParsedTy::Param(inner)
        | ParsedTy::Return(inner)
        | ParsedTy::FieldAccess(inner, _) => go(&inner.0),
        ParsedTy::Lambda { param, body } => {
            go(&param.0);
            go(&body.0);
        }
        ParsedTy::KeyOp(op) => op.args().chain(op.key_set()).for_each(|arg| go(&arg.0)),
        ParsedTy::Op(op) => op.args.iter().for_each(|arg| go(&arg.0)),
        ParsedTy::AttrSet(attr) => {
            attr.fields.values().for_each(|field| go(&field.0));
            if let Some(dyn_ty) = &attr.dyn_ty {
                go(&dyn_ty.0);
            }
        }
        ParsedTy::Union(members) | ParsedTy::Intersection(members) => {
            members.iter().for_each(|member| go(&member.0));
        }
        ParsedTy::Abs { body, .. } => go(&body.0),
        ParsedTy::App { args, .. } => args.iter().for_each(|arg| go(&arg.0)),
        ParsedTy::TyVar(TypeVarValue::Reference(_))
        | ParsedTy::Primitive(_)
        | ParsedTy::StrLit(_)
        | ParsedTy::Top
        | ParsedTy::Bottom
        | ParsedTy::TypeOf(_)
        | ParsedTy::TypeOfImport(_)
        | ParsedTy::ImportType(..) => {}
    }
}

/// `TyVar`s of `scheme`'s node `ty` local to one of its mappers, cached in
/// the scheme.
pub(crate) fn output_mapper_locals(scheme: &lang_ty::Scheme, ty: SRef) -> std::sync::Arc<[u32]> {
    let arena = scheme.arena();
    // Cached either way: `ty` is a whole instance, walked per part.
    scheme.mapper_locals(ty, || {
        if !arena.any_imported_node(ty, &|node| matches!(node, SNode::Map { .. })) {
            return Vec::new();
        }
        let mut owners = FxHashMap::default();
        let mut visited = FxHashSet::default();
        walk_output(arena, ty, Owner::Outside, &mut owners, &mut visited);
        locals(owners)
    })
}

fn walk_output(
    arena: &SArena,
    ty: SRef,
    owner: Owner<SRef>,
    owners: &mut FxHashMap<u32, Ownership<SRef>>,
    visited: &mut FxHashSet<(SRef, Owner<SRef>)>,
) {
    if !visited.insert((ty, owner)) {
        return;
    }

    match &arena[ty] {
        SNode::TyVar(var) => record_owner(owners, *var, owner),
        SNode::Map { src, mapper, .. } => {
            let (src, mapper) = (*src, *mapper);
            walk_output(arena, src, owner, owners, visited);
            walk_output(arena, mapper, Owner::Mapper(ty), owners, visited);
        }
        node => {
            let mut children = Vec::new();
            node.for_each_child(&mut |child| children.push(child));
            for child in children {
                lang_ast::stack::with_stack(|| walk_output(arena, child, owner, owners, visited));
            }
        }
    }
}

// ==============================================================================
// Output-level mapping (canonicalization)
// ==============================================================================

/// `Map(src, mapper)` as a record when `src` is a record or a union of
/// records: each field `T[k := "name", a := field]`, optionality per `mods`.
/// `None` otherwise.
pub(crate) fn map_output_record(
    arena: &mut SArena,
    src: SRef,
    mapper: SRef,
    mods: MapMods,
) -> Option<SRef> {
    let (key, value, body) = output_mapper_parts(arena, mapper)?;
    let mapper = OutputMapper {
        key,
        value,
        body,
        mods,
    };
    map_output_src(arena, src, mapper)
}

/// A mapper `key -> value -> body` and its `mods`.
#[derive(Clone, Copy)]
struct OutputMapper {
    key: SRef,
    value: SRef,
    body: SRef,
    mods: MapMods,
}

fn map_output_src(arena: &mut SArena, src: SRef, mapper: OutputMapper) -> Option<SRef> {
    let OutputMapper {
        key,
        value,
        body,
        mods,
    } = mapper;
    let src = arena.unwrap_named(src);
    match arena.get(src).clone() {
        SNode::AttrSet(attr) => {
            // `name` is `None` for the dyn field: `k := string`.
            let apply = |arena: &mut SArena, name: Option<&SmolStr>, field: SRef| {
                let mut subst = FxHashMap::default();
                if let SNode::TyVar(k) = arena[key] {
                    let key_ty = match name {
                        Some(name) => SNode::StrLit(name.clone(), LitOrigin::Declared),
                        None => SNode::Primitive(PrimitiveTy::String),
                    };
                    subst.insert(k, arena.intern(key_ty));
                }
                bind_value(arena, value, field, &mut subst);
                arena.substitute_vars(body, &subst)
            };
            let fields = attr
                .fields
                .iter()
                .map(|(name, &field)| (name.clone(), apply(arena, Some(name), field)))
                .collect();
            let dyn_ty = attr.dyn_ty.map(|field| apply(arena, None, field));
            Some(arena.intern(SNode::AttrSet(AttrSetTy {
                fields,
                dyn_ty,
                open: attr.open,
                extras: lang_ty::Extras::new(mods.optional_fields(&attr), Default::default()),
            })))
        }
        SNode::Union(members) => {
            let mapped = members
                .iter()
                .map(|&member| map_output_src(arena, member, mapper))
                .collect::<Option<Vec<_>>>()?;
            Some(arena.intern(SNode::Union(mapped)))
        }
        _ => None,
    }
}

/// Bind the locals of the mapper's value param to the parts of `field`
/// they match, as `field <: value` does in inference (`apply_mapper`): `a`
/// is the field itself, `[e]` the element of a list field. A local matched
/// by several parts (a union field) is their union.
fn bind_value(arena: &mut SArena, value: SRef, field: SRef, subst: &mut FxHashMap<u32, SRef>) {
    let mut parts: FxHashMap<u32, Vec<SRef>> = FxHashMap::default();
    match_value(arena, value, field, &mut parts);
    for (var, parts) in parts {
        let bound = match parts.as_slice() {
            [one] => *one,
            _ => arena.intern(SNode::Union(parts)),
        };
        subst.insert(var, bound);
    }
}

fn match_value(arena: &SArena, pattern: SRef, field: SRef, parts: &mut FxHashMap<u32, Vec<SRef>>) {
    let pattern = arena.unwrap_named(pattern);
    if let SNode::TyVar(var) = arena[pattern] {
        parts.entry(var).or_default().push(field);
        return;
    }
    match (&arena[pattern], &arena[arena.unwrap_named(field)]) {
        (_, SNode::Union(members)) => {
            for &member in members {
                match_value(arena, pattern, member, parts);
            }
        }
        (&SNode::List(pattern), &SNode::List(field)) => match_value(arena, pattern, field, parts),
        (SNode::AttrSet(pattern), SNode::AttrSet(field)) => {
            for (name, &pattern) in &pattern.fields {
                if let Some(&field) = field.fields.get(name) {
                    match_value(arena, pattern, field, parts);
                }
            }
        }
        _ => {}
    }
}

fn output_mapper_parts(arena: &SArena, mapper: SRef) -> Option<(SRef, SRef, SRef)> {
    let SNode::Lambda { param: key, body } = arena[arena.unwrap_named(mapper)] else {
        return None;
    };
    let SNode::Lambda { param: value, body } = arena[arena.unwrap_named(body)] else {
        return None;
    };
    Some((key, value, body))
}

// ==============================================================================
// Constrain rules
// ==============================================================================

impl CheckCtx<'_> {
    /// `Map(src, mapper) <: sup`, `sup` not an intersection.
    pub(crate) fn constrain_map_sub(
        &mut self,
        sub_id: TyId,
        map: MapTy,
        sup_id: TyId,
        sup: &Ty<TyId>,
    ) -> Result<(), InferenceError> {
        if let Some(record) = self.map_src_record(map.src) {
            let record = self.map_record(&record, map.mapper, map.mods)?;
            return self.constrain(record, sup_id);
        }

        match sup {
            // Approximation: a `Partial` field meets a required one.
            Ty::AttrSet(attr) => self.constrain_map_attrset(map, attr),
            &Ty::Map {
                src: sup_src,
                mapper: sup_mapper,
                mods: sup_mods,
            } => {
                if let Some(record) = self.map_src_record(sup_src) {
                    let record = self.map_record(&record, sup_mapper, sup_mods)?;
                    return self.constrain(sub_id, record);
                }
                // Approximation: Maps over two variables are not related (the
                // mappers can't be compared), so this never rejects.
                Ok(())
            }
            // A Map is a record: not a function, list or primitive.
            _ => Err(InferenceError::TypeMismatch(Box::new((
                map.ty(),
                sup.clone(),
            )))),
        }
    }

    /// `sub <: Map(src, mapper)`, `sub` not a Map or an intersection.
    pub(crate) fn constrain_map_sup(
        &mut self,
        sub: &Ty<TyId>,
        sub_id: TyId,
        map: MapTy,
    ) -> Result<(), InferenceError> {
        if let Some(record) = self.map_src_record(map.src) {
            let record = self.map_record(&record, map.mapper, map.mods)?;
            return self.constrain(sub_id, record);
        }

        match sub {
            Ty::AttrSet(attr) if map.mods == MapMods::AllOptional => {
                self.constrain_into_partial(attr, map.src)
            }
            // Approximation: a mapper can't be inverted to bound `src` by
            // `sub`'s fields, so a record (or a set op over one) is accepted.
            Ty::AttrSet(_) | Ty::Union(..) | Ty::Neg(_) => Ok(()),
            _ => Err(InferenceError::TypeMismatch(Box::new((
                sub.clone(),
                map.ty(),
            )))),
        }
    }

    /// `sub <: Partial(src)`: every field of `sub` is one of `src`'s, so `src`
    /// gets them as an upper bound. Their types are not related: the
    /// identity mapper would need a lower bound on `src`'s fields.
    fn constrain_into_partial(
        &mut self,
        sub: &AttrSetTy<TyId>,
        src: TyId,
    ) -> Result<(), InferenceError> {
        let fields = sub
            .fields
            .keys()
            .map(|key| (key.clone(), self.new_var()))
            .collect();
        let shape = self.alloc_concrete(Ty::AttrSet(AttrSetTy {
            fields,
            dyn_ty: None,
            open: true,
            extras: Default::default(),
        }));
        self.constrain(src, shape)
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lang_ty::{Owned, PrimitiveTy, SArena, SNode, Scheme};

    /// Materializing walks an instance's whole type per part: a type
    /// without a `Map` must be walked once, not per part.
    #[test]
    fn map_free_locals_are_cached() {
        let mut arena = SArena::new();
        let int = arena.intern(SNode::Primitive(PrimitiveTy::Int));
        let root = arena.intern(SNode::List(int));
        let scheme = Scheme::wrap(Owned::new(Arc::new(arena), root));

        assert!(super::output_mapper_locals(&scheme, root).is_empty());
        let cached = scheme.mapper_locals(root, || panic!("walked again"));
        assert!(cached.is_empty());
    }
}
