// ==============================================================================
// Operator types — `Add(a, b)`, `Mul(a, b)`, ...
// ==============================================================================
//
// The type of an arithmetic expression whose operands are not known where it
// is generalized: resolved at each use (and in each importing file) once the
// operands are.

use derive_more::Debug;

use crate::{PrimitiveTy, SArena, SNode, SRef};

#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum OpKind {
    /// `a + b`: numbers, or string/path concatenation.
    Add,
    Sub,
    Mul,
    Div,
    /// `a // b`.
    Merge,
}

impl OpKind {
    pub fn keyword(self) -> &'static str {
        match self {
            OpKind::Add => "Add",
            OpKind::Sub => "Sub",
            OpKind::Mul => "Mul",
            OpKind::Div => "Div",
            OpKind::Merge => "Merge",
        }
    }

    /// The kind an annotation writes as `keyword`: `Add` or `Merge`, the
    /// ones a display shows.
    pub fn written(keyword: &str) -> Option<OpKind> {
        [OpKind::Add, OpKind::Merge]
            .into_iter()
            .find(|kind| kind.keyword() == keyword)
    }

    /// `- * /`: numbers only.
    pub fn is_numeric(self) -> bool {
        matches!(self, OpKind::Sub | OpKind::Mul | OpKind::Div)
    }
}

/// An operator applied to two type arguments.
#[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OpTy<R> {
    pub kind: OpKind,
    pub args: [R; 2],
}

impl<R> OpTy<R> {
    pub fn new(kind: OpKind, lhs: R, rhs: R) -> Self {
        OpTy {
            kind,
            args: [lhs, rhs],
        }
    }

    /// The same operator over `f`'s results.
    pub fn map<S>(&self, mut f: impl FnMut(&R) -> S) -> OpTy<S> {
        OpTy {
            kind: self.kind,
            args: [f(&self.args[0]), f(&self.args[1])],
        }
    }
}

/// What a display shows for `op`, when it can say more than the operator:
/// `- * /` give a `number`, and so does `+` with a number operand; `+` with
/// a string or path lhs gives that. `None` to show the operator.
pub fn display_prim(arena: &SArena, op: &OpTy<SRef>) -> Option<PrimitiveTy> {
    if op.kind == OpKind::Merge {
        return None;
    }
    if op.kind.is_numeric() {
        return Some(PrimitiveTy::Number);
    }
    let prim = |ty: SRef| match &arena[arena.unwrap_named(ty)] {
        SNode::Primitive(prim) => Some(*prim),
        SNode::StrLit(..) => Some(PrimitiveTy::String),
        _ => None,
    };
    match (prim(op.args[0]), prim(op.args[1])) {
        (Some(l), _) if matches!(l, PrimitiveTy::String | PrimitiveTy::Path) => Some(l),
        (Some(l), _) | (_, Some(l)) if l.is_number() => Some(PrimitiveTy::Number),
        _ => None,
    }
}
