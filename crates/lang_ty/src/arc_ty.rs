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
// type variables live in a bounds graph. Canonicalization produces `OutputTy`:
// n-ary `Union`/`Intersection`, `Top`/`Bottom`, and imports as `Extern`.
//
// TyRef is now `la_arena::Idx<OutputTy>` — a 4-byte Copy index into a TypeArena.
// All TyRef children are meaningless without their owning arena.

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OutputTy {
    #[debug("TyVar({_0:?})")]
    TyVar(u32),

    #[debug("{_0:?}")]
    Primitive(PrimitiveTy),

    /// Literal string type `"a"`. Displayed quoted, with `"` and `\\` escaped.
    #[debug("StrLit({_0:?})")]
    StrLit(smol_str::SmolStr),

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

    /// Back-edge of a recursive alias: the nearest enclosing `Named` of
    /// this name. Displayed as the name.
    #[debug("Rec({_0:?})")]
    Rec(smol_str::SmolStr),

    /// The uninhabited (bottom) type. Displayed as `never`.
    #[debug("Bottom")]
    Bottom,

    /// The universal (top) type. Displayed as `any`.
    #[debug("Top")]
    Top,

    /// A node of another file's arena (zero-copy import), see [`ExternTy`].
    /// Its only children in the owning arena are its args.
    #[debug("Extern({_0:?})")]
    Extern(ExternTy),

    /// Mapped type `Map(src, k -> a -> T)` whose `src` is not a record.
    /// Type variables only in `mapper` are its own (fresh per field).
    #[debug("Map({src:?}, {mapper:?}, {mods:?})")]
    Map {
        src: TyRef,
        mapper: TyRef,
        mods: crate::MapMods,
    },

    /// Key operator whose arguments are not concrete.
    #[debug("{_0:?}")]
    KeyOp(crate::KeyOp<TyRef>),
}

/// Node `ty.root` of another arena, as instance `slot` of that arena's
/// type. `Extern`s of one slot in a type share the instance's variables;
/// other slots have their own. `args` are the variables this type
/// constrained, sorted by `var`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[debug("{ty:?}#{slot}{args:?}")]
pub struct ExternTy {
    pub ty: crate::scheme::SchemeRef,
    pub slot: u32,
    pub args: Box<[ExternArg]>,
}

/// Variable `var` of an [`ExternTy`]'s arena: `pos` where it occurs
/// positively, `neg` where negatively. Both are in the owning arena.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[debug("{var}: {pos:?}/{neg:?}")]
pub struct ExternArg {
    pub var: u32,
    pub pos: TyRef,
    pub neg: TyRef,
}

impl ExternTy {
    /// The slot of an `Extern` that shares variables with no other.
    pub const OWN_SLOT: u32 = u32::MAX;

    /// `ty` as a type of its own: no variable shared or substituted.
    pub fn whole(ty: impl Into<crate::scheme::SchemeRef>) -> Self {
        Self {
            ty: ty.into(),
            slot: Self::OWN_SLOT,
            args: Box::default(),
        }
    }

    /// Neither shares nor substitutes a variable: the type it points to.
    pub fn is_whole(&self) -> bool {
        self.slot == Self::OWN_SLOT && self.args.is_empty()
    }

    pub fn arg(&self, var: u32) -> Option<&ExternArg> {
        let i = self.args.binary_search_by_key(&var, |arg| arg.var).ok()?;
        Some(&self.args[i])
    }
}

impl PartialOrd for OutputTy {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OutputTy {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;

        /// Discriminant index for ordering OutputTy variants.
        fn disc(ty: &OutputTy) -> u8 {
            match ty {
                OutputTy::Bottom => 0,
                OutputTy::Top => 1,
                OutputTy::Primitive(_) => 2,
                OutputTy::TyVar(_) => 3,
                OutputTy::List(_) => 4,
                OutputTy::Lambda { .. } => 5,
                OutputTy::AttrSet(_) => 6,
                OutputTy::Union(_) => 7,
                OutputTy::Intersection(_) => 8,
                OutputTy::Named(..) => 9,
                OutputTy::Neg(_) => 10,
                OutputTy::Extern(_) => 11,
                OutputTy::Pred(_) => 12,
                OutputTy::Map { .. } => 13,
                OutputTy::StrLit(_) => 14,
                OutputTy::KeyOp(_) => 15,
                OutputTy::Rec(_) => 16,
            }
        }

        let d = disc(self).cmp(&disc(other));
        if d != Ordering::Equal {
            return d;
        }

        match (self, other) {
            (OutputTy::Bottom, OutputTy::Bottom) | (OutputTy::Top, OutputTy::Top) => {
                Ordering::Equal
            }
            (OutputTy::Primitive(a), OutputTy::Primitive(b)) => a.cmp(b),
            (OutputTy::StrLit(a), OutputTy::StrLit(b)) | (OutputTy::Rec(a), OutputTy::Rec(b)) => {
                a.cmp(b)
            }
            (OutputTy::TyVar(a), OutputTy::TyVar(b)) => a.cmp(b),
            (OutputTy::List(a), OutputTy::List(b)) => a.cmp(b),
            (
                OutputTy::Lambda {
                    param: pa,
                    body: ba,
                },
                OutputTy::Lambda {
                    param: pb,
                    body: bb,
                },
            ) => pa.cmp(pb).then_with(|| ba.cmp(bb)),
            (OutputTy::AttrSet(a), OutputTy::AttrSet(b)) => a.cmp(b),
            (OutputTy::Union(a), OutputTy::Union(b))
            | (OutputTy::Intersection(a), OutputTy::Intersection(b)) => a.cmp(b),
            (OutputTy::Named(na, ta), OutputTy::Named(nb, tb)) => {
                na.cmp(nb).then_with(|| ta.cmp(tb))
            }
            (OutputTy::Neg(a), OutputTy::Neg(b)) => a.cmp(b),
            (OutputTy::Pred(a), OutputTy::Pred(b)) => a.cmp(b),
            (
                OutputTy::Map {
                    src: sa,
                    mapper: ma,
                    mods: da,
                },
                OutputTy::Map {
                    src: sb,
                    mapper: mb,
                    mods: db,
                },
            ) => sa.cmp(sb).then_with(|| ma.cmp(mb)).then_with(|| da.cmp(db)),
            (OutputTy::Extern(a), OutputTy::Extern(b)) => a.cmp(b),
            (OutputTy::KeyOp(a), OutputTy::KeyOp(b)) => a.cmp(b),
            _ => unreachable!(),
        }
    }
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
// Child traversal helpers on OutputTy
// ==============================================================================
//
// These iterate over the direct TyRef children stored in the enum variants.
// They do NOT need the arena — children are TyRef (Idx) values embedded in
// the variant. Only RESOLVING a TyRef to its OutputTy requires the arena.

impl OutputTy {
    /// Apply `f` to every direct child TyRef, producing a new OutputTy with the
    /// same variant structure.
    pub fn map_children(&self, f: &mut impl FnMut(TyRef) -> TyRef) -> OutputTy {
        let mut out = self.clone();
        out.for_each_child_mut(&mut |child| *child = f(*child));
        out
    }

    /// Visit every direct child TyRef for read-only inspection.
    pub fn for_each_child(&self, f: &mut impl FnMut(TyRef)) {
        let _ = self.try_for_each_child(&mut |child| {
            f(child);
            ControlFlow::Continue(())
        });
    }

    /// Visit every direct child TyRef, stopping at the first `Break`. Order:
    /// param before body; fields, dyn field, then defaults; members in order.
    pub(crate) fn try_for_each_child(
        &self,
        f: &mut impl FnMut(TyRef) -> ControlFlow<()>,
    ) -> ControlFlow<()> {
        match self {
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Rec(_)
            | OutputTy::Bottom
            | OutputTy::Top => ControlFlow::Continue(()),
            OutputTy::Extern(ext) => ext.args.iter().try_for_each(|arg| {
                f(arg.pos)?;
                f(arg.neg)
            }),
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
        }
    }

    /// `try_for_each_child`, mutably.
    fn for_each_child_mut(&mut self, f: &mut impl FnMut(&mut TyRef)) {
        match self {
            OutputTy::TyVar(_)
            | OutputTy::Primitive(_)
            | OutputTy::StrLit(_)
            | OutputTy::Rec(_)
            | OutputTy::Bottom
            | OutputTy::Top => {}
            OutputTy::Extern(ext) => ext.args.iter_mut().for_each(|arg| {
                f(&mut arg.pos);
                f(&mut arg.neg);
            }),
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
