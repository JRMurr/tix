use std::ops::ControlFlow;

use derive_more::Debug;
use rustc_hash::FxHashMap;

use crate::{AttrSetTy, PrimitiveTy};

// Re-export TyRef from arena module.
pub use crate::arena::TyRef;

// ==============================================================================
// OutputTy — the canonical output representation of types
// ==============================================================================
//
// During inference we use `Ty<TyId>`, whose binary `Inter`/`Union` nodes and
// type variables live in a bounds graph. Canonicalization produces scheme
// nodes (`SNode`), which may point into other files' schemes; `OutputTy` is
// the display form rendered from them, imports inlined.
//
// TyRef is now `la_arena::Idx<OutputTy>` — a 4-byte Copy index into a TypeArena.
// All TyRef children are meaningless without their owning arena.

/// Variants are declared in display sort order: derived `Ord` sorts union
/// members by it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum OutputTy {
    /// The uninhabited (bottom) type. Displayed as `never`.
    #[debug("Bottom")]
    Bottom,

    /// The universal (top) type. Displayed as `any`.
    #[debug("Top")]
    Top,

    #[debug("{_0:?}")]
    Primitive(PrimitiveTy),

    #[debug("TyVar({_0:?})")]
    TyVar(u32),

    #[debug("List({_0:?})")]
    List(TyRef),

    #[debug("Lambda({param:?} -> {body:?})")]
    Lambda { param: TyRef, body: TyRef },

    #[debug("{_0:?}")]
    AttrSet(AttrSetTy<TyRef>),

    /// A union of types (e.g. `int | string`).
    #[debug("Union({_0:?})")]
    Union(Vec<TyRef>),

    /// An intersection of types (e.g. `(int -> int) & (string -> string)`).
    #[debug("Intersection({_0:?})")]
    Intersection(Vec<TyRef>),

    /// A type alias name wrapping the fully expanded inner type.
    #[debug("Named({_0:?}, {_1:?})")]
    Named(smol_str::SmolStr, TyRef),

    /// Negation type — `~T`.
    #[debug("Neg({_0:?})")]
    Neg(TyRef),

    /// Predicate type — `bool` that is `true` iff the enclosing `Lambda`'s
    /// argument is a `T`. Displayed as `a -> a is T` under a `Lambda`,
    /// `bool` elsewhere.
    #[debug("Pred({_0:?})")]
    Pred(TyRef),

    /// Mapped type `Map(src, k -> a -> T)` whose `src` is not a record.
    /// Type variables only in `mapper` are its own (fresh per field).
    #[debug("Map({src:?}, {mapper:?}, {mods:?})")]
    Map {
        src: TyRef,
        mapper: TyRef,
        mods: crate::MapMods,
    },

    /// Literal string type `"a"`. Displayed quoted, with `"` and `\\` escaped.
    #[debug("StrLit({_0:?})")]
    StrLit(smol_str::SmolStr),

    /// Key operator whose arguments are not concrete.
    #[debug("{_0:?}")]
    KeyOp(crate::KeyOp<TyRef>),

    /// Arithmetic whose operands are not known: `Add(a, b)`.
    #[debug("{_0:?}")]
    Op(crate::OpTy<TyRef>),

    /// Back-edge of a recursive alias: the nearest enclosing `Named` of
    /// this name. Displayed as the name.
    #[debug("Rec({_0:?})")]
    Rec(smol_str::SmolStr),
}

pub type Substitutions = FxHashMap<u32, u32>;

// ==============================================================================
// Display helpers — used by arena.rs display code
// ==============================================================================

/// Sentinel index for type variables that should display as `?` (unknown type).
pub(crate) const UNKNOWN_TYVAR: u32 = u32::MAX;

/// Convert a type variable index to a letter-based name: 0→a, 1→b, ..., 25→z, 26→a1, ...
pub(crate) fn tyvar_name(idx: u32) -> String {
    if idx == UNKNOWN_TYVAR {
        return "?".to_string();
    }
    let letter = (b'a' + (idx % 26) as u8) as char;
    let suffix = idx / 26;
    if suffix == 0 {
        letter.to_string()
    } else {
        format!("{letter}{suffix}")
    }
}

/// Whether a field name must be quoted in type syntax: it doesn't match the
/// grammar's `identifier` rule, or is `_` (the dynamic field).
pub fn needs_quoting(name: &str) -> bool {
    if name.is_empty() || name == "_" {
        return true;
    }
    let first = name.as_bytes()[0];
    let valid_first = first.is_ascii_alphabetic() || first == b'_' || first.is_ascii_digit();
    if !valid_first {
        return true;
    }
    name.bytes()
        .skip(1)
        .any(|b| !b.is_ascii_alphanumeric() && b != b'_' && b != b'\'' && b != b'-')
}

/// A field name as written in type syntax, quoted when it isn't an identifier.
pub fn field_name(name: &str) -> String {
    if needs_quoting(name) {
        format!("\"{name}\"")
    } else {
        name.to_string()
    }
}

/// `"a\"b"`: a literal string type as written in type syntax.
pub fn quote_str_lit(text: &str) -> String {
    let mut quoted = String::with_capacity(text.len() + 2);
    quoted.push('"');
    for c in text.chars() {
        if matches!(c, '"' | '\\') {
            quoted.push('\\');
        }
        quoted.push(c);
    }
    quoted.push('"');
    quoted
}

/// Lambda params need parens if they are themselves lambdas, unions, or intersections.
pub(crate) fn needs_parens_in_lambda_param(ty: &OutputTy) -> bool {
    matches!(
        ty,
        OutputTy::Lambda { .. } | OutputTy::Union(_) | OutputTy::Intersection(_)
    )
}

/// Union members need parens if they are lambdas.
pub(crate) fn needs_parens_in_union_member(ty: &OutputTy) -> bool {
    matches!(ty, OutputTy::Lambda { .. })
}

/// Intersection members need parens if they are lambdas or unions.
pub(crate) fn needs_parens_in_intersection_member(ty: &OutputTy) -> bool {
    matches!(ty, OutputTy::Lambda { .. } | OutputTy::Union(_))
}

/// The asserted type of `a -> a is T` needs parens if it is a lambda.
pub(crate) fn needs_parens_in_pred(ty: &OutputTy) -> bool {
    matches!(ty, OutputTy::Lambda { .. })
}

/// Subject of a displayed predicate when the param is not a type variable.
pub const PRED_ANON_SUBJECT: &str = "_";

/// Negation operands need parens if they are unions, intersections, or lambdas.
pub(crate) fn needs_parens_in_neg(ty: &OutputTy) -> bool {
    matches!(
        ty,
        OutputTy::Union(_) | OutputTy::Intersection(_) | OutputTy::Lambda { .. }
    )
}

// ==============================================================================
// DisplayConfig — controls truncation for large types
// ==============================================================================

#[derive(Debug, Clone, Copy)]
pub struct DisplayConfig {
    pub max_fields: usize,
    pub max_members: usize,
    pub max_depth: usize,
    pub max_chars: usize,
}

impl DisplayConfig {
    pub fn full() -> Self {
        Self {
            max_fields: 0,
            max_members: 0,
            max_depth: 0,
            max_chars: 0,
        }
    }

    pub fn cli() -> Self {
        Self {
            max_fields: 10,
            max_members: 8,
            max_depth: 5,
            max_chars: 2000,
        }
    }

    pub fn hover() -> Self {
        Self {
            max_fields: 15,
            max_members: 8,
            max_depth: 6,
            max_chars: 4000,
        }
    }

    pub fn inlay() -> Self {
        Self {
            max_fields: 3,
            max_members: 3,
            max_depth: 2,
            max_chars: 80,
        }
    }

    pub fn completion() -> Self {
        Self {
            max_fields: 3,
            max_members: 3,
            max_depth: 2,
            max_chars: 120,
        }
    }

    pub fn diagnostic() -> Self {
        Self {
            max_fields: 8,
            max_members: 5,
            max_depth: 4,
            max_chars: 500,
        }
    }
}

// ==============================================================================
// Child traversal
// ==============================================================================

impl crate::arena::TyNode for OutputTy {
    fn try_for_each_child(&self, f: &mut impl FnMut(TyRef) -> ControlFlow<()>) -> ControlFlow<()> {
        match self {
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Rec(_)
            | OutputTy::Bottom
            | OutputTy::Top => ControlFlow::Continue(()),
            OutputTy::List(inner)
            | OutputTy::Named(_, inner)
            | OutputTy::Neg(inner)
            | OutputTy::Pred(inner) => f(*inner),
            OutputTy::Lambda { param: a, body: b }
            | OutputTy::Map {
                src: a, mapper: b, ..
            } => {
                f(*a)?;
                f(*b)
            }
            OutputTy::AttrSet(attr) => attr.try_for_each_child(&mut |&child| f(child)),
            OutputTy::Union(members) | OutputTy::Intersection(members) => {
                members.iter().try_for_each(|&m| f(m))
            }
            OutputTy::KeyOp(op) => op.args().try_for_each(|&arg| f(arg)),
            OutputTy::Op(op) => op.args.iter().try_for_each(|&arg| f(arg)),
        }
    }

    fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut TyRef)) {
        match self {
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Rec(_)
            | OutputTy::Bottom
            | OutputTy::Top => {}
            OutputTy::List(inner)
            | OutputTy::Named(_, inner)
            | OutputTy::Neg(inner)
            | OutputTy::Pred(inner) => f(inner),
            OutputTy::Lambda { param: a, body: b }
            | OutputTy::Map {
                src: a, mapper: b, ..
            } => {
                f(a);
                f(b);
            }
            OutputTy::AttrSet(attr) => attr.for_each_child_mut(&mut |child| f(child)),
            OutputTy::Union(members) | OutputTy::Intersection(members) => {
                members.iter_mut().for_each(f)
            }
            OutputTy::KeyOp(op) => op.args_mut().for_each(f),
            OutputTy::Op(op) => op.args.iter_mut().for_each(f),
        }
    }

    fn var(&self) -> Option<u32> {
        match self {
            OutputTy::TyVar(var) => Some(*var),
            _ => None,
        }
    }

    fn of_var(var: u32) -> Self {
        OutputTy::TyVar(var)
    }

    fn named_inner(&self) -> Option<TyRef> {
        match self {
            OutputTy::Named(_, inner) => Some(*inner),
            _ => None,
        }
    }
}

impl std::fmt::Display for PrimitiveTy {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            PrimitiveTy::Null => write!(f, "null"),
            PrimitiveTy::Bool => write!(f, "bool"),
            PrimitiveTy::Int => write!(f, "int"),
            PrimitiveTy::Float => write!(f, "float"),
            PrimitiveTy::String => write!(f, "string"),
            PrimitiveTy::Path => write!(f, "path"),
            PrimitiveTy::Uri => write!(f, "uri"),
            PrimitiveTy::Number => write!(f, "number"),
        }
    }
}
