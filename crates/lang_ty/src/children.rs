// ==============================================================================
// Child traversal on `Ty`
// ==============================================================================
//
// One exhaustive match per access mode (shared, mutable), so passes over the
// type graph don't each re-derive which children a variant has, in which
// order, and which of them flip polarity.

use std::ops::ControlFlow;

use crate::{RefType, Ty};

/// How a child varies with its parent: a subtype's child is a subtype of the
/// other's child (covariant) or a supertype (contravariant).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Variance {
    Covariant,
    /// A lambda param, a pattern default (it flows into its field), a negated type.
    Contravariant,
}

impl<R: RefType + Copy, V: Clone> Ty<R, V> {
    /// Visit each direct child with its variance, in a fixed order: param
    /// before body; fields, dyn field, then defaults; `src` before `mapper`;
    /// key operator arguments as written. `Map` and key operator arguments
    /// count as covariant: passes copy them at the operator's own polarity.
    pub fn try_for_each_child<B>(
        &self,
        mut f: impl FnMut(R, Variance) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        use Variance::*;
        match self {
            Ty::TyVar(_) | Ty::Primitive(_) | Ty::StrLit(_) | Ty::Frozen(_) => {
                ControlFlow::Continue(())
            }
            Ty::List(inner) | Ty::Pred(inner) | Ty::Named(_, inner) => f(*inner, Covariant),
            Ty::Neg(inner) => f(*inner, Contravariant),
            Ty::Lambda { param, body } => {
                f(*param, Contravariant)?;
                f(*body, Covariant)
            }
            Ty::AttrSet(attr) => attr.try_for_each_child(&mut |&child, v| f(child, v)),
            Ty::Inter(a, b)
            | Ty::Union(a, b)
            | Ty::Map {
                src: a, mapper: b, ..
            } => {
                f(*a, Covariant)?;
                f(*b, Covariant)
            }
            Ty::KeyOp(op) => op.args().try_for_each(|&arg| f(arg, Covariant)),
        }
    }

    /// `try_for_each_child` without early exit.
    pub fn for_each_child(&self, mut f: impl FnMut(R, Variance)) {
        let _ = self.try_for_each_child(|child, v| {
            f(child, v);
            ControlFlow::<()>::Continue(())
        });
    }

    /// Whether `pred` holds for every direct child.
    pub fn all_children(&self, mut pred: impl FnMut(R) -> bool) -> bool {
        self.try_for_each_child(|child, _| match pred(child) {
            true => ControlFlow::Continue(()),
            false => ControlFlow::Break(()),
        })
        .is_continue()
    }

    /// Replace each direct child in place, in `try_for_each_child` order.
    pub fn for_each_child_mut(&mut self, mut f: impl FnMut(&mut R, Variance)) {
        use Variance::*;
        match self {
            Ty::TyVar(_) | Ty::Primitive(_) | Ty::StrLit(_) | Ty::Frozen(_) => {}
            Ty::List(inner) | Ty::Pred(inner) | Ty::Named(_, inner) => f(inner, Covariant),
            Ty::Neg(inner) => f(inner, Contravariant),
            Ty::Lambda { param, body } => {
                f(param, Contravariant);
                f(body, Covariant);
            }
            Ty::AttrSet(attr) => attr.for_each_child_mut(&mut f),
            Ty::Inter(a, b)
            | Ty::Union(a, b)
            | Ty::Map {
                src: a, mapper: b, ..
            } => {
                f(a, Covariant);
                f(b, Covariant);
            }
            Ty::KeyOp(op) => op.args_mut().for_each(|arg| f(arg, Covariant)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AttrSetTy, Extras, PrimitiveTy};

    type TestTy = Ty<u32>;

    fn children(ty: &TestTy) -> Vec<(u32, Variance)> {
        let mut out = Vec::new();
        ty.for_each_child(|child, v| out.push((child, v)));
        out
    }

    #[test]
    fn lambda_param_is_contravariant() {
        let ty: TestTy = Ty::Lambda { param: 1, body: 2 };
        assert_eq!(
            children(&ty),
            [(1, Variance::Contravariant), (2, Variance::Covariant)]
        );
    }

    #[test]
    fn attrset_defaults_come_last_and_flip() {
        let mut attr = AttrSetTy::from_fields([("a".into(), 1), ("b".into(), 2)].into());
        attr.dyn_ty = Some(3);
        attr.extras = Extras::new(["a".into()].into(), [("a".into(), 4)].into());
        let ty: TestTy = Ty::AttrSet(attr);
        assert_eq!(
            children(&ty),
            [
                (1, Variance::Covariant),
                (2, Variance::Covariant),
                (3, Variance::Covariant),
                (4, Variance::Contravariant),
            ]
        );
    }

    #[test]
    fn mut_walk_matches_shared_walk() {
        let mut attr = AttrSetTy::from_fields([("a".into(), 1)].into());
        attr.extras = Extras::new(["a".into()].into(), [("a".into(), 2)].into());
        let tys: [TestTy; 4] = [
            Ty::AttrSet(attr),
            Ty::Neg(5),
            Ty::Map {
                src: 6,
                mapper: 7,
                mods: Default::default(),
            },
            Ty::Primitive(PrimitiveTy::Int),
        ];
        for ty in tys {
            let mut copy = ty.clone();
            let mut seen = Vec::new();
            copy.for_each_child_mut(|child, v| {
                seen.push((*child, v));
                *child += 100;
            });
            assert_eq!(seen, children(&ty));
            let shifted: Vec<_> = children(&ty).iter().map(|&(c, v)| (c + 100, v)).collect();
            assert_eq!(children(&copy), shifted);
        }
    }

    #[test]
    fn all_children_stops_at_first_failure() {
        let ty: TestTy = Ty::Union(1, 2);
        let mut visited = Vec::new();
        assert!(!ty.all_children(|c| {
            visited.push(c);
            c != 1
        }));
        assert_eq!(visited, [1]);
    }
}
