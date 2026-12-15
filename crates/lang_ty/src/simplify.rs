// ==============================================================================
// Co-occurrence Simplification (SimpleSub §4.2)
// ==============================================================================
//
// Simplifies canonicalized OutputTy by:
// 1. Polarity analysis — track which polarities each variable appears in
// 2. Co-occurrence grouping — merge variables that always appear together
// 3. Apply and collapse — substitute merged vars, remove polar-only vars
//
// Polar co-occurrence (step 2): if every negative occurrence of `a` and `b`
// is in the same intersections (`a & b & ..`), they merge; likewise for
// positive occurrences in unions. Sound: `(a & b) -> { x: a, y: b }` is an
// instance of `c -> { x: c, y: c }` (c := a & b) and vice versa (a, b := c).
// Intersections in positive position (unions in negative) don't qualify.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::arena::TyRef;
use crate::{KeyOp, OutputTy, TypeArena};

// ==============================================================================
// Polarity tracking
// ==============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Polarity {
    Positive,
    Negative,
    Both,
}

impl Polarity {
    fn merge(self, other: Polarity) -> Polarity {
        if self == other {
            self
        } else {
            Polarity::Both
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct TypePath(Vec<PathSegment>);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum PathSegment {
    LambdaParam,
    LambdaBody,
    ListElem,
    AttrField(smol_str::SmolStr),
    AttrDyn,
    AttrDefault(smol_str::SmolStr),
    UnionMember(usize),
    IntersectionMember(usize),
    MapSrc,
    MapMapper,
    KeyOpArg(usize),
}

/// Where a variable occurs, for polar co-occurrence.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Site {
    /// A direct member of the union (positive) or intersection (negative)
    /// at this path, shared with its other members.
    Shared(TypePath),
    /// Anywhere else: this var's own occurrence path.
    Alone(TypePath),
}

/// Whether a node is a direct member of a union in positive position or an
/// intersection in negative position.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Parent<'a> {
    /// Holds all members of the set op.
    PolarSetOp(&'a [TyRef]),
    Other,
}

#[derive(Debug, Default)]
struct VarInfo {
    polarity: Option<Polarity>,
    occurrences: BTreeSet<TypePath>,
    positive_sites: BTreeSet<Site>,
    negative_sites: BTreeSet<Site>,
    /// Non-var members sharing every positive site; `None` before the first.
    positive_partners: Option<FxHashSet<TyRef>>,
    /// Non-var members sharing every negative site; `None` before the first.
    negative_partners: Option<FxHashSet<TyRef>>,
    /// A direct member of a union in negative position.
    in_negative_union: bool,
}

impl VarInfo {
    fn record(
        &mut self,
        arena: &TypeArena,
        pol: Polarity,
        path: &[PathSegment],
        parent: Parent<'_>,
    ) {
        self.polarity = Some(self.polarity.map_or(pol, |p| p.merge(pol)));
        self.occurrences.insert(TypePath(path.to_vec()));

        let (site, partners) = match parent {
            Parent::PolarSetOp(members) => (
                Site::Shared(TypePath(path[..path.len() - 1].to_vec())),
                members
                    .iter()
                    .copied()
                    .filter(|&m| !matches!(arena[m], OutputTy::TyVar(_)))
                    .collect(),
            ),
            Parent::Other => (Site::Alone(TypePath(path.to_vec())), FxHashSet::default()),
        };
        let (sites, common) = match pol {
            Polarity::Positive => (&mut self.positive_sites, &mut self.positive_partners),
            _ => (&mut self.negative_sites, &mut self.negative_partners),
        };
        sites.insert(site);
        *common = Some(match common.take() {
            Some(prev) => prev.intersection(&partners).copied().collect(),
            None => partners,
        });
    }

    /// Occurs in both polarities, always beside one same type `T` (`a | T`
    /// and `a & T`): `a` adds nothing and can go (SimpleSub §4.2).
    fn is_sandwiched(&self) -> bool {
        let (Some(pos), Some(neg)) = (&self.positive_partners, &self.negative_partners) else {
            return false;
        };
        pos.iter().any(|t| neg.contains(t))
    }

    /// Only negative, as a union member: it stands for any type there, so
    /// dropping it would narrow the union.
    fn widens_union(&self) -> bool {
        self.polarity == Some(Polarity::Negative) && self.in_negative_union
    }

    fn is_both(&self) -> bool {
        self.polarity == Some(Polarity::Both)
    }
}

// ==============================================================================
// Analysis pass
// ==============================================================================

fn analyze(
    arena: &TypeArena,
    ty: TyRef,
    positive: bool,
    path: &mut Vec<PathSegment>,
    vars: &mut FxHashMap<u32, VarInfo>,
) {
    analyze_in(arena, ty, positive, Parent::Other, path, vars);
}

fn analyze_in(
    arena: &TypeArena,
    ty: TyRef,
    positive: bool,
    parent: Parent<'_>,
    path: &mut Vec<PathSegment>,
    vars: &mut FxHashMap<u32, VarInfo>,
) {
    crate::stack::with_stack(|| {
        let pol = if positive {
            Polarity::Positive
        } else {
            Polarity::Negative
        };

        match &arena[ty] {
            OutputTy::TyVar(v) => {
                vars.entry(*v).or_default().record(arena, pol, path, parent);
            }
            OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Bottom
            | OutputTy::Top
            | OutputTy::Extern(_) => {}
            OutputTy::List(inner) => {
                let inner = *inner;
                path.push(PathSegment::ListElem);
                analyze(arena, inner, positive, path, vars);
                path.pop();
            }
            OutputTy::Lambda { param, body } => {
                let (param, body) = (*param, *body);
                path.push(PathSegment::LambdaParam);
                analyze(arena, param, !positive, path, vars);
                path.pop();

                path.push(PathSegment::LambdaBody);
                analyze(arena, body, positive, path, vars);
                path.pop();
            }
            OutputTy::AttrSet(attr) => {
                let fields: Vec<_> = attr.fields.iter().map(|(k, &v)| (k.clone(), v)).collect();
                let dyn_ty = attr.dyn_ty;
                let defaults: Vec<_> = attr.defaults().map(|(k, &v)| (k.clone(), v)).collect();
                for (k, v) in fields {
                    path.push(PathSegment::AttrField(k));
                    analyze(arena, v, positive, path, vars);
                    path.pop();
                }
                if let Some(dyn_ty) = dyn_ty {
                    path.push(PathSegment::AttrDyn);
                    analyze(arena, dyn_ty, positive, path, vars);
                    path.pop();
                }
                // A default flows into its field: flipped like a lambda param.
                for (k, v) in defaults {
                    path.push(PathSegment::AttrDefault(k));
                    analyze(arena, v, !positive, path, vars);
                    path.pop();
                }
            }
            OutputTy::Union(members) => {
                let members: Vec<_> = members.clone();
                let parent = match positive {
                    true => Parent::PolarSetOp(&members),
                    false => Parent::Other,
                };
                for (i, m) in members.iter().enumerate() {
                    if let (false, OutputTy::TyVar(v)) = (positive, &arena[*m]) {
                        vars.entry(*v).or_default().in_negative_union = true;
                    }
                    path.push(PathSegment::UnionMember(i));
                    analyze_in(arena, *m, positive, parent, path, vars);
                    path.pop();
                }
            }
            OutputTy::Intersection(members) => {
                let members: Vec<_> = members.clone();
                let parent = match positive {
                    true => Parent::Other,
                    false => Parent::PolarSetOp(&members),
                };
                for (i, m) in members.iter().enumerate() {
                    path.push(PathSegment::IntersectionMember(i));
                    analyze_in(arena, *m, positive, parent, path, vars);
                    path.pop();
                }
            }
            // An alias displays as its name: vars inside it are not seen, so
            // they neither keep a var nor get rewritten.
            OutputTy::Named(..) => {}
            OutputTy::Pred(inner) => {
                let inner = *inner;
                analyze(arena, inner, positive, path, vars);
            }
            OutputTy::Neg(inner) => {
                let inner = *inner;
                analyze(arena, inner, !positive, path, vars);
            }
            // The mapper is applied like a function in the Map's position.
            OutputTy::Map { src, mapper, .. } => {
                let (src, mapper) = (*src, *mapper);
                path.push(PathSegment::MapSrc);
                analyze(arena, src, positive, path, vars);
                path.pop();

                path.push(PathSegment::MapMapper);
                analyze(arena, mapper, positive, path, vars);
                path.pop();
            }
            // `Record`'s keys are invariant: both polarities.
            OutputTy::KeyOp(op) => {
                let invariant_keys = matches!(op, KeyOp::Record { .. });
                for (i, &arg) in op.args().enumerate() {
                    path.push(PathSegment::KeyOpArg(i));
                    analyze(arena, arg, positive, path, vars);
                    if invariant_keys && i == 0 {
                        analyze(arena, arg, !positive, path, vars);
                    }
                    path.pop();
                }
            }
        }
    });
}

// ==============================================================================
// Co-occurrence grouping
// ==============================================================================

fn build_cooccurrence_substitution(vars: &FxHashMap<u32, VarInfo>) -> FxHashMap<u32, u32> {
    let both = || vars.iter().filter(|(_, info)| info.is_both());

    let mut groups = Vec::new();
    groups.extend(group_by(both().map(|(&v, info)| (v, &info.occurrences))));
    groups.extend(group_by(both().map(|(&v, info)| (v, &info.negative_sites))));
    groups.extend(group_by(both().map(|(&v, info)| (v, &info.positive_sites))));
    groups.sort();

    // A var merges in at most one group per round: merges of overlapping
    // groups are each sound but not together. `simplify` iterates.
    let mut merged = FxHashSet::default();
    let mut substitution = FxHashMap::default();
    for group in groups {
        let group: Vec<u32> = group.into_iter().filter(|v| !merged.contains(v)).collect();
        if group.len() <= 1 {
            continue;
        }

        let representative = group[0];
        for &var in &group[1..] {
            substitution.insert(var, representative);
        }
        merged.extend(group);
    }
    substitution
}

/// Vars with equal keys, as sorted groups of two or more.
fn group_by<'a, K: Eq + std::hash::Hash + 'a>(
    vars: impl Iterator<Item = (u32, &'a K)>,
) -> Vec<Vec<u32>> {
    let mut groups: FxHashMap<&K, Vec<u32>> = FxHashMap::default();
    for (var, key) in vars {
        groups.entry(key).or_default().push(var);
    }

    groups
        .into_values()
        .filter(|group| group.len() > 1)
        .map(|mut group| {
            group.sort();
            group
        })
        .collect()
}

// ==============================================================================
// Apply substitution and collapse
// ==============================================================================

/// Polar-only vars, plus sandwiched vars not merged with others.
fn removable_vars(
    vars: &FxHashMap<u32, VarInfo>,
    substitution: &FxHashMap<u32, u32>,
) -> FxHashSet<u32> {
    let merged: FxHashSet<u32> = substitution
        .iter()
        .flat_map(|(&var, &rep)| [var, rep])
        .collect();
    vars.iter()
        .filter(|(_, info)| !info.widens_union())
        .filter(|(var, info)| !info.is_both() || (info.is_sandwiched() && !merged.contains(var)))
        .map(|(&var, _)| var)
        .collect()
}

fn is_removable_var_member(
    arena: &TypeArena,
    ty: &OutputTy,
    substitution: &FxHashMap<u32, u32>,
    removable: &FxHashSet<u32>,
) -> bool {
    match ty {
        OutputTy::TyVar(v) => {
            let resolved = substitution.get(v).copied().unwrap_or(*v);
            removable.contains(&resolved)
        }
        OutputTy::Neg(inner) => {
            if let OutputTy::TyVar(v) = &arena[*inner] {
                let resolved = substitution.get(v).copied().unwrap_or(*v);
                removable.contains(&resolved)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Remove duplicate set-op members, keeping first occurrences in order.
/// TyRefs are hash-consed, so ref equality is node equality; the members are
/// not sorted here, so plain `dedup()` (adjacent-only) would miss duplicates.
fn dedup_members(members: &mut Vec<TyRef>) {
    let mut seen = FxHashSet::default();
    members.retain(|&m| seen.insert(m));
}

/// Memoization cache for `apply_simplification`, keyed by node identity plus
/// whether the empty-removable fallback set is in effect (the only way
/// `removable` varies within one pass). The arena is a hash-consed DAG, so
/// shared nodes would otherwise be re-simplified exponentially often.
type SimplifyCache = FxHashMap<(TyRef, bool), TyRef>;

fn apply_simplification(
    arena: &mut TypeArena,
    ty: TyRef,
    substitution: &FxHashMap<u32, u32>,
    removable: &FxHashSet<u32>,
    cache: &mut SimplifyCache,
) -> TyRef {
    let key = (ty, removable.is_empty());
    if let Some(&cached) = cache.get(&key) {
        return cached;
    }
    let result = apply_simplification_uncached(arena, ty, substitution, removable, cache);
    cache.insert(key, result);
    result
}

fn apply_simplification_uncached(
    arena: &mut TypeArena,
    ty: TyRef,
    substitution: &FxHashMap<u32, u32>,
    removable: &FxHashSet<u32>,
    cache: &mut SimplifyCache,
) -> TyRef {
    let node = arena[ty].clone();
    crate::stack::with_stack(|| match &node {
        OutputTy::TyVar(v) => {
            let resolved = substitution.get(v).copied().unwrap_or(*v);
            arena.intern(OutputTy::TyVar(resolved))
        }
        OutputTy::Primitive(_)
        | OutputTy::StrLit(_)
        | OutputTy::Bottom
        | OutputTy::Top
        | OutputTy::Extern(_) => ty,
        OutputTy::List(inner) => {
            let new_inner = apply_simplification(arena, *inner, substitution, removable, cache);
            arena.intern(OutputTy::List(new_inner))
        }
        OutputTy::Lambda { param, body } => {
            let new_param = apply_simplification(arena, *param, substitution, removable, cache);
            let new_body = apply_simplification(arena, *body, substitution, removable, cache);
            arena.intern(OutputTy::Lambda {
                param: new_param,
                body: new_body,
            })
        }
        OutputTy::AttrSet(attr) => {
            let fields: Vec<_> = attr.fields.iter().map(|(k, &v)| (k.clone(), v)).collect();
            let dyn_ty = attr.dyn_ty;
            let optional_fields = attr.optional_fields().clone();
            let defaults: Vec<_> = attr.defaults().map(|(k, &v)| (k.clone(), v)).collect();
            let open = attr.open;

            let new_fields = fields
                .into_iter()
                .map(|(k, v)| {
                    (
                        k,
                        apply_simplification(arena, v, substitution, removable, cache),
                    )
                })
                .collect();
            let new_dyn_ty =
                dyn_ty.map(|d| apply_simplification(arena, d, substitution, removable, cache));
            let new_defaults = defaults
                .into_iter()
                .map(|(k, v)| {
                    (
                        k,
                        apply_simplification(arena, v, substitution, removable, cache),
                    )
                })
                .collect();
            arena.intern(OutputTy::AttrSet(crate::AttrSetTy {
                fields: new_fields,
                dyn_ty: new_dyn_ty,
                open,
                extras: crate::Extras::new(optional_fields, new_defaults),
            }))
        }
        OutputTy::Union(members) => {
            let members = members.clone();
            let simplified: Vec<TyRef> = members
                .iter()
                .filter_map(|&m| {
                    if is_removable_var_member(arena, &arena[m], substitution, removable) {
                        return None;
                    }
                    let s = apply_simplification(arena, m, substitution, removable, cache);
                    if matches!(&arena[s], OutputTy::Bottom) {
                        return None;
                    }
                    if matches!(&arena[s], OutputTy::Top) {
                        return Some(arena.intern(OutputTy::Top));
                    }
                    Some(s)
                })
                .collect();

            if simplified
                .iter()
                .any(|&m| matches!(arena[m], OutputTy::Top))
            {
                return arena.intern(OutputTy::Top);
            }

            // Flatten nested unions
            let mut flat = Vec::with_capacity(simplified.len());
            for &m in &simplified {
                if let OutputTy::Union(inner) = &arena[m] {
                    flat.extend(inner.iter().copied());
                } else {
                    flat.push(m);
                }
            }
            dedup_members(&mut flat);

            match flat.len() {
                0 => apply_simplification(
                    arena,
                    members[0],
                    substitution,
                    &FxHashSet::default(),
                    cache,
                ),
                1 => flat[0],
                _ => arena.intern(OutputTy::Union(flat)),
            }
        }
        OutputTy::Intersection(members) => {
            let members = members.clone();
            let simplified: Vec<TyRef> = members
                .iter()
                .filter_map(|&m| {
                    if is_removable_var_member(arena, &arena[m], substitution, removable) {
                        return None;
                    }
                    let s = apply_simplification(arena, m, substitution, removable, cache);
                    if matches!(&arena[s], OutputTy::Top) {
                        return None;
                    }
                    Some(s)
                })
                .collect();

            if simplified
                .iter()
                .any(|&m| matches!(arena[m], OutputTy::Bottom))
            {
                return arena.intern(OutputTy::Bottom);
            }

            // Flatten nested intersections
            let mut flat = Vec::with_capacity(simplified.len());
            for &m in &simplified {
                if let OutputTy::Intersection(inner) = &arena[m] {
                    flat.extend(inner.iter().copied());
                } else {
                    flat.push(m);
                }
            }
            dedup_members(&mut flat);

            match flat.len() {
                0 => apply_simplification(
                    arena,
                    members[0],
                    substitution,
                    &FxHashSet::default(),
                    cache,
                ),
                1 => flat[0],
                _ => arena.intern(OutputTy::Intersection(flat)),
            }
        }
        // Vars inside an alias are not analyzed, so leave them alone; only
        // normalize (dedup, flatten) the inner type.
        OutputTy::Named(name, inner) => {
            let name = name.clone();
            let none = FxHashMap::default();
            let new_inner = apply_simplification(
                arena,
                *inner,
                &none,
                &FxHashSet::default(),
                &mut SimplifyCache::default(),
            );
            arena.intern(OutputTy::Named(name, new_inner))
        }
        OutputTy::Neg(inner) => {
            let new_inner = apply_simplification(arena, *inner, substitution, removable, cache);
            arena.intern(OutputTy::Neg(new_inner))
        }
        OutputTy::Pred(inner) => {
            let new_inner = apply_simplification(arena, *inner, substitution, removable, cache);
            arena.intern(OutputTy::Pred(new_inner))
        }
        OutputTy::Map { src, mapper, mods } => {
            let mods = *mods;
            let src = apply_simplification(arena, *src, substitution, removable, cache);
            let mapper = apply_simplification(arena, *mapper, substitution, removable, cache);
            arena.intern(OutputTy::Map { src, mapper, mods })
        }
        OutputTy::KeyOp(op) => {
            let op =
                op.map(|&arg| apply_simplification(arena, arg, substitution, removable, cache));
            arena.intern(OutputTy::KeyOp(op))
        }
    })
}

// ==============================================================================
// Public API
// ==============================================================================

/// Simplify a type using co-occurrence analysis. Takes a mutable arena
/// because simplification may intern new type nodes.
pub fn simplify(arena: &mut TypeArena, ty: TyRef) -> TyRef {
    let mut result = simplify_once(arena, ty);
    for _ in 0..5 {
        let next = simplify_once(arena, result);
        if next == result {
            break;
        }
        result = next;
    }
    result
}

fn simplify_once(arena: &mut TypeArena, ty: TyRef) -> TyRef {
    let mut vars = FxHashMap::default();
    let mut path = Vec::new();
    analyze(arena, ty, true, &mut path, &mut vars);

    let substitution = if vars.is_empty() {
        FxHashMap::default()
    } else {
        build_cooccurrence_substitution(&vars)
    };
    let removable = if vars.is_empty() {
        FxHashSet::default()
    } else {
        removable_vars(&vars, &substitution)
    };

    let mut cache = SimplifyCache::default();
    apply_simplification(arena, ty, &substitution, &removable, &mut cache)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arc_ty;

    #[test]
    fn simplify_identity_fn() {
        let mut arena = TypeArena::new();
        let ty = arc_ty!(&mut arena, (# 0) -> (# 0));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_removes_positive_only_var_from_union() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let var_ref = arena.intern(OutputTy::TyVar(42));
        let ty = arena.intern(OutputTy::Union(vec![int_ref, var_ref]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, int_ref);
    }

    /// `(a & bool) -> a | bool` is `bool -> bool`: `a` always sits beside
    /// `bool`.
    #[test]
    fn simplify_removes_sandwiched_var() {
        let mut arena = TypeArena::new();
        let bool_ref = arc_ty!(&mut arena, Bool);
        let var_ref = arena.intern(OutputTy::TyVar(0));
        let param = arena.intern(OutputTy::Intersection(vec![var_ref, bool_ref]));
        let body = arena.intern(OutputTy::Union(vec![var_ref, bool_ref]));
        let ty = arena.intern(OutputTy::Lambda { param, body });
        let result = simplify(&mut arena, ty);
        assert_eq!(result, arc_ty!(&mut arena, Bool -> Bool));
    }

    /// A negative-only var in a union is kept: `(a | int) -> int` accepts
    /// anything, `int -> int` does not.
    #[test]
    fn simplify_keeps_negative_var_in_union() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let var_ref = arena.intern(OutputTy::TyVar(0));
        let param = arena.intern(OutputTy::Union(vec![var_ref, int_ref]));
        let ty = arena.intern(OutputTy::Lambda {
            param,
            body: int_ref,
        });
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    /// A var alone in one polarity is not sandwiched: `(a & number) -> a`.
    #[test]
    fn simplify_keeps_var_alone_in_one_polarity() {
        let mut arena = TypeArena::new();
        let number_ref = arc_ty!(&mut arena, Number);
        let var_ref = arena.intern(OutputTy::TyVar(0));
        let param = arena.intern(OutputTy::Intersection(vec![var_ref, number_ref]));
        let ty = arena.intern(OutputTy::Lambda {
            param,
            body: var_ref,
        });
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_does_not_merge_different_occurrences() {
        let mut arena = TypeArena::new();
        let ty = arc_ty!(&mut arena, ((# 0) -> (# 1)) -> ((# 0) -> (# 1)));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_all_intersection_members_removable() {
        let mut arena = TypeArena::new();
        let v10 = arena.intern(OutputTy::TyVar(10));
        let v11 = arena.intern(OutputTy::TyVar(11));
        let ty = arena.intern(OutputTy::Intersection(vec![v10, v11]));
        let result = simplify(&mut arena, ty);
        assert_eq!(arena[result], OutputTy::TyVar(10));
    }

    #[test]
    fn simplify_all_union_members_removable() {
        let mut arena = TypeArena::new();
        let v20 = arena.intern(OutputTy::TyVar(20));
        let v21 = arena.intern(OutputTy::TyVar(21));
        let ty = arena.intern(OutputTy::Union(vec![v20, v21]));
        let result = simplify(&mut arena, ty);
        assert_eq!(arena[result], OutputTy::TyVar(20));
    }

    #[test]
    fn simplify_preserves_different_occurrence_vars() {
        let mut arena = TypeArena::new();
        let ty = arc_ty!(&mut arena, (# 0) -> (# 1));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_neg_flips_polarity_in_union() {
        let mut arena = TypeArena::new();
        let neg_var = arc_ty!(&mut arena, neg!(# 5));
        let int_ref = arc_ty!(&mut arena, Int);
        let ty = arena.intern(OutputTy::Union(vec![neg_var, int_ref]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, int_ref);
    }

    #[test]
    fn simplify_neg_both_polarities_preserved() {
        let mut arena = TypeArena::new();
        let v3 = arena.intern(OutputTy::TyVar(3));
        let neg_v3 = arena.intern(OutputTy::Neg(v3));
        let ty = arena.intern(OutputTy::Intersection(vec![v3, neg_v3]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_neg_in_intersection_removed() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let neg_var = arc_ty!(&mut arena, neg!(# 7));
        let ty = arena.intern(OutputTy::Intersection(vec![int_ref, neg_var]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, int_ref);
    }

    #[test]
    fn simplify_neg_preserves_concrete() {
        let mut arena = TypeArena::new();
        let ty = arc_ty!(&mut arena, neg!(Null));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, ty);
    }

    #[test]
    fn simplify_top_absorbing_for_union() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let top_ref = arc_ty!(&mut arena, Top);
        let ty = arena.intern(OutputTy::Union(vec![int_ref, top_ref]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, top_ref);
    }

    #[test]
    fn simplify_top_identity_for_intersection() {
        let mut arena = TypeArena::new();
        let int_ref = arc_ty!(&mut arena, Int);
        let top_ref = arc_ty!(&mut arena, Top);
        let ty = arena.intern(OutputTy::Intersection(vec![int_ref, top_ref]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, int_ref);
    }

    #[test]
    fn simplify_top_alone_in_intersection() {
        let mut arena = TypeArena::new();
        let top_ref = arc_ty!(&mut arena, Top);
        let v42 = arena.intern(OutputTy::TyVar(42));
        let ty = arena.intern(OutputTy::Intersection(vec![top_ref, v42]));
        let result = simplify(&mut arena, ty);
        assert_eq!(result, top_ref);
    }

    fn var(arena: &mut TypeArena, v: u32) -> TyRef {
        arena.intern(OutputTy::TyVar(v))
    }

    fn record(arena: &mut TypeArena, fields: &[(&str, TyRef)]) -> TyRef {
        arena.intern(OutputTy::AttrSet(crate::AttrSetTy {
            fields: fields.iter().map(|&(k, v)| (k.into(), v)).collect(),
            dyn_ty: None,
            open: false,
            extras: Default::default(),
        }))
    }

    fn lambda(arena: &mut TypeArena, param: TyRef, body: TyRef) -> TyRef {
        arena.intern(OutputTy::Lambda { param, body })
    }

    fn show(arena: &mut TypeArena, ty: TyRef) -> String {
        let result = simplify(arena, ty);
        arena.display(result).to_string()
    }

    /// `(a & b) -> { x: a, y: b }` is `a -> { x: a, y: a }`: every negative
    /// occurrence of `a` is next to `b` in an intersection and vice versa.
    #[test]
    fn merges_vars_always_intersected() {
        let mut arena = TypeArena::new();
        let (a, b) = (var(&mut arena, 0), var(&mut arena, 1));
        let param = arena.intern(OutputTy::Intersection(vec![a, b]));
        let body = record(&mut arena, &[("x", a), ("y", b)]);
        let ty = lambda(&mut arena, param, body);

        let mut expected_arena = TypeArena::new();
        let a = var(&mut expected_arena, 0);
        let body = record(&mut expected_arena, &[("x", a), ("y", a)]);
        let expected = lambda(&mut expected_arena, a, body);

        assert_eq!(show(&mut arena, ty), show(&mut expected_arena, expected));
    }

    /// `{ x: a, y: b } -> (a | b)` is `{ x: a, y: a } -> a`.
    #[test]
    fn merges_vars_always_united() {
        let mut arena = TypeArena::new();
        let (a, b) = (var(&mut arena, 0), var(&mut arena, 1));
        let param = record(&mut arena, &[("x", a), ("y", b)]);
        let body = arena.intern(OutputTy::Union(vec![a, b]));
        let ty = lambda(&mut arena, param, body);

        let mut expected_arena = TypeArena::new();
        let a = var(&mut expected_arena, 0);
        let param = record(&mut expected_arena, &[("x", a), ("y", a)]);
        let expected = lambda(&mut expected_arena, param, a);

        assert_eq!(show(&mut arena, ty), show(&mut expected_arena, expected));
    }

    /// `(a & b) -> a -> { x: a, y: b }`: `a` also occurs negatively without
    /// `b`, so the two stay apart.
    #[test]
    fn keeps_vars_apart_elsewhere() {
        let mut arena = TypeArena::new();
        let (a, b) = (var(&mut arena, 0), var(&mut arena, 1));
        let param = arena.intern(OutputTy::Intersection(vec![a, b]));
        let fields = record(&mut arena, &[("x", a), ("y", b)]);
        let inner = lambda(&mut arena, a, fields);
        let ty = lambda(&mut arena, param, inner);

        let before = arena.display(ty).to_string();
        assert_eq!(show(&mut arena, ty), before);
    }

    /// `{ x: a, y: b } -> (a & b)`: an intersection in positive position
    /// doesn't license a merge (`a & b` is not `a`).
    #[test]
    fn keeps_positive_intersection() {
        let mut arena = TypeArena::new();
        let (a, b) = (var(&mut arena, 0), var(&mut arena, 1));
        let param = record(&mut arena, &[("x", a), ("y", b)]);
        let body = arena.intern(OutputTy::Intersection(vec![a, b]));
        let ty = lambda(&mut arena, param, body);

        let before = arena.display(ty).to_string();
        assert_eq!(show(&mut arena, ty), before);
    }
}

#[cfg(test)]
mod hegel_tests {
    use super::*;
    use crate::hegel_gen::raw_tys;
    use crate::raw_ty::intern_raw;

    const DEPTH: u32 = 4;

    fn interned(tc: &hegel::TestCase) -> (TypeArena, TyRef) {
        let raw = tc.draw(raw_tys(DEPTH));
        let mut arena = TypeArena::new();
        let root = intern_raw(&mut arena, &raw);
        (arena, root)
    }

    #[hegel::test]
    fn simplify_idempotent(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let once = simplify(&mut arena, ty);
        let twice = simplify(&mut arena, once);
        assert_eq!(
            arena.display(once).to_string(),
            arena.display(twice).to_string()
        );
    }

    /// `simplify` caps its loop at 5 rounds; the result must still be a fixpoint
    /// of `simplify_once`, or the cap is silently hiding non-convergence.
    #[hegel::test]
    fn simplify_reaches_fixpoint(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let result = simplify(&mut arena, ty);
        let again = simplify_once(&mut arena, result);
        assert_eq!(
            arena.display(result).to_string(),
            arena.display(again).to_string()
        );
    }

    /// After simplify, no Union/Intersection anywhere in the result may hold
    /// the same member twice (TyRefs are hash-consed, so ref equality is
    /// node equality).
    #[hegel::test]
    fn simplify_leaves_no_duplicate_members(tc: hegel::TestCase) {
        fn assert_no_dups(arena: &TypeArena, ty: TyRef, seen: &mut FxHashSet<TyRef>) {
            if !seen.insert(ty) {
                return;
            }
            if let OutputTy::Union(members) | OutputTy::Intersection(members) = &arena[ty] {
                let unique: FxHashSet<TyRef> = members.iter().copied().collect();
                assert_eq!(
                    unique.len(),
                    members.len(),
                    "duplicate members in {}",
                    arena.display(ty)
                );
            }
            arena[ty].for_each_child(&mut |child| assert_no_dups(arena, child, seen));
        }

        let (mut arena, ty) = interned(&tc);
        let result = simplify(&mut arena, ty);
        assert_no_dups(&arena, result, &mut FxHashSet::default());
    }

    #[hegel::test]
    fn simplify_never_introduces_vars(tc: hegel::TestCase) {
        let (mut arena, ty) = interned(&tc);
        let before: std::collections::BTreeSet<u32> =
            arena.free_type_vars(ty).into_iter().collect();
        let result = simplify(&mut arena, ty);
        let after: std::collections::BTreeSet<u32> =
            arena.free_type_vars(result).into_iter().collect();
        assert!(
            after.is_subset(&before),
            "before={before:?} after={after:?}"
        );
    }
}
