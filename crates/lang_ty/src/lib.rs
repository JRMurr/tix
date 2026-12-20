pub mod arc_ty;
pub mod arena;
mod attrset;
mod children;
pub mod disjoint;
mod display;
mod field_map;
mod key_op;
pub mod op;
pub mod render;
pub mod scheme;
pub mod simplify;
pub mod stack;

#[cfg(any(test, feature = "hegel_support"))]
pub mod hegel_gen;
#[cfg(any(test, feature = "hegel_support"))]
pub mod raw_ty;

pub use arc_ty::{
    field_name, needs_quoting, quote_str_lit, DisplayConfig, OutputTy, Substitutions, TyRef,
    PRED_ANON_SUBJECT,
};
pub use arena::{
    import_from_arena, import_node_from_arena, NodeArena, Occurs, Owned, OwnedTy, TyNode,
    TypeArena, TypeDisplay,
};
pub use attrset::{AttrSetTy, Extras, MapMods};
use derive_more::Debug;
pub use field_map::FieldMap;
pub use key_op::{display_key_set, KeyOp, KeySet, RecordKeys};
pub use op::{OpKind, OpTy};
pub use primitive::PrimitiveTy;
pub use render::{render, Renderer};
pub use scheme::{
    LitOrigin, Occurrences, SArena, SNode, SRef, Scheme, SchemeRef, ValueLits, OWN_SLOT,
};

mod primitive;

// just to make it easy to share the constraints...
pub trait RefType: Eq + std::hash::Hash {}
impl<T> RefType for T where T: Eq + std::hash::Hash {}

// The mono type — used during inference. Inter/Union are first-class
// during inference (MLstruct-style); canonicalization converts them to
// the OutputTy Union/Intersection representation for display.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty<R, VarType = u32>
where
    R: RefType,
{
    // TODO: should specify whats a unification var vs type var
    /// A type quantifier (ie the `a` in `a -> a`)
    #[allow(clippy::enum_variant_names)]
    #[debug("TyVar({_0:?})")]
    TyVar(VarType),

    #[debug("{_0:?}")]
    Primitive(PrimitiveTy),

    /// ⊤: every value.
    #[debug("Top")]
    Top,

    /// ⊥: no value.
    #[debug("Bottom")]
    Bottom,

    /// Literal string type `"a"`: a subtype of `string` holding only `a`.
    #[debug("StrLit({_0:?})")]
    StrLit(smol_str::SmolStr),

    #[debug("List({_0:?})")]
    List(R),
    #[debug("Lambda({param:?} -> {body:?})")]
    Lambda { param: R, body: R },
    #[debug("{_0:?}")]
    AttrSet(AttrSetTy<R>),

    /// Negation type — `¬T`. Used in Boolean-Algebraic Subtyping (BAS) for
    /// precise else-branch narrowing: when `isNull x` is false, x gets type
    /// `α ∧ ¬Null` instead of a bare fresh variable.
    #[debug("Neg({_0:?})")]
    Neg(R),

    /// Intersection type — `A ∧ B`. Produced by narrowing: `Inter(α, ¬T)`
    /// means "α but not T". First-class during inference so intersections
    /// survive extrusion/generalization (MLstruct-style). Binary — multi-member
    /// composites nest: `Inter(a, Inter(b, c))`.
    #[debug("Inter({_0:?}, {_1:?})")]
    Inter(R, R),

    /// Union type — `A ∨ B`. Produced by the "annoying" constraint
    /// decomposition: `Inter(α, C) <: U` becomes `α <: Union(U, ¬C)`.
    /// Binary — multi-member composites nest.
    #[debug("Union({_0:?}, {_1:?})")]
    Union(R, R),

    /// Named type — a transparent alias wrapper. `Named(name, inner)` is
    /// semantically identical to `inner` for all type operations. Constrain
    /// unwraps it. Extrude re-wraps it. Canonicalize converts it to
    /// `OutputTy::Named`.
    #[debug("Named({_0:?}, {_1:?})")]
    Named(smol_str::SmolStr, R),

    /// Predicate type — `bool` that is `true` iff the argument of the
    /// enclosing `Lambda` is a `T` (written `a -> a is T`). Only meaningful
    /// as a `Lambda` body; everywhere else, and for all subtyping, it is
    /// `bool`. See docs/internal/predicate-types-design.md.
    #[debug("Pred({_0:?})")]
    Pred(R),

    /// A part of an imported type, not yet converted to inference TyIds.
    /// Parts are materialized on demand when constrain encounters them.
    #[debug("Frozen({_0:?})")]
    Frozen(Frozen),

    /// Mapped type — `Map(src, k -> a -> T)`: `src`'s fields, each of type
    /// `T` with `k` the key (`string`) and `a` the field's type. Optionality
    /// and openness come from `src`. Only kept while `src` is not a concrete
    /// record. In `mapper`, `TyVar`s are its own variables (fresh per field);
    /// type variables are shared with the enclosing signature. `mods` sets
    /// field optionality: `Partial(R)`/`Required(R)` are an identity mapper
    /// with `AllOptional`/`AllRequired`.
    #[debug("Map({src:?}, {mapper:?}, {mods:?})")]
    Map { src: R, mapper: R, mods: MapMods },

    /// Key operator — `Keys(R)`, `Pick(R, K)`, `Omit(R, K)`, `Record(K, T)`.
    /// Only kept while an argument is not concrete. See `key_op` for variance.
    #[debug("{_0:?}")]
    KeyOp(KeyOp<R>),
}

/// A node of an imported type in one instance of it. All parts of an
/// instance share its variables.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[debug("{ty:?}#{inst}")]
pub struct Frozen {
    pub ty: crate::scheme::SchemeRef,
    pub inst: u32,
}

/// Macro for constructing display types in a TypeArena. Returns TyRef
/// (arena index).
///
/// First argument must be a `&mut TypeArena` expression.
///
/// NOTE: This macro is structurally duplicated as `known_ty!` in `comment_parser`.
/// If more variants are added, consider extracting a shared `impl_ty_macro!` helper.
#[macro_export]
macro_rules! arc_ty {
    ($arena:expr, $($ty:tt)*) => { $crate::node_ty!(OutputTy; $arena, $($ty)*) };
}

/// [`arc_ty!`] for scheme nodes, in an `SArena`.
#[macro_export]
macro_rules! s_ty {
    ($arena:expr, $($ty:tt)*) => { $crate::node_ty!(SNode; $arena, $($ty)*) };
}

/// [`arc_ty!`] for the node type named by its first argument.
#[doc(hidden)]
#[macro_export]
macro_rules! node_ty {
    // -- Match on known primitives -----------------------------------------
    ($N:ident; $arena:expr, Null) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Null))
    };
    ($N:ident; $arena:expr, Bool) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Bool))
    };
    ($N:ident; $arena:expr, Int) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Int))
    };
    ($N:ident; $arena:expr, Float) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Float))
    };
    ($N:ident; $arena:expr, String) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::String))
    };
    ($N:ident; $arena:expr, Path) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Path))
    };
    ($N:ident; $arena:expr, Uri) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Uri))
    };
    ($N:ident; $arena:expr, Number) => {
        $arena.intern($crate::$N::Primitive($crate::PrimitiveTy::Number))
    };
    // -- Bottom / Top -------------------------------------------------------
    ($N:ident; $arena:expr, Bottom) => {
        $arena.intern($crate::$N::Bottom)
    };
    ($N:ident; $arena:expr, Top) => {
        $arena.intern($crate::$N::Top)
    };
    // -- TyVar syntax: TyVar(N) or # N ------------------------------------
    ($N:ident; $arena:expr, # $n:expr) => {
        $arena.intern($crate::$N::TyVar($n))
    };
    ($N:ident; $arena:expr, TyVar($n:expr)) => {
        $arena.intern($crate::$N::TyVar($n))
    };

    ($N:ident; $arena:expr, ($($inner:tt)*)) => { $crate::node_ty!($N; $arena, $($inner)*) };
    ($N:ident; $arena:expr, [$($inner:tt)*]) => {{
        let inner = $crate::node_ty!($N; $arena, $($inner)*);
        $arena.intern($crate::$N::List(inner))
    }};

    // -- Closed attrset: { "key": ty, ... }
    ($N:ident; $arena:expr, { $($key:literal : $ty:tt),* $(,)? }) => {{
        let attrset = $crate::AttrSetTy::from_internal(
            [$(($key, $crate::node_ty!($N; $arena, $ty)),)*],
            false,
        );
        $arena.intern($crate::$N::AttrSet(attrset))
    }};

    // -- Open attrset: { "key": ty, ... ; ... }
    ($N:ident; $arena:expr, { $($key:literal : $ty:tt),* $(,)?; ... }) => {{
        let attrset = $crate::AttrSetTy::from_internal(
            [$(($key, $crate::node_ty!($N; $arena, $ty)),)*],
            true,
        );
        $arena.intern($crate::$N::AttrSet(attrset))
    }};

    // -- Union: union!(ty1, ty2, ...)
    ($N:ident; $arena:expr, union!($($member:tt),+ $(,)?)) => {{
        let members = vec![$($crate::node_ty!($N; $arena, $member),)+];
        $arena.intern($crate::$N::Union(members))
    }};

    // -- Intersection: isect!(ty1, ty2, ...)
    ($N:ident; $arena:expr, isect!($($member:tt),+ $(,)?)) => {{
        $arena.intern($crate::$N::Intersection(vec![
            $($crate::node_ty!($N; $arena, $member),)+
        ]))
    }};

    // -- Named alias: named!("AliasName", inner_ty)
    ($N:ident; $arena:expr, named!($name:expr, $inner:tt)) => {{
        let inner = $crate::node_ty!($N; $arena, $inner);
        $arena.intern($crate::$N::Named(
            smol_str::SmolStr::new($name),
            inner,
        ))
    }};

    // -- Negation: neg!(ty)
    ($N:ident; $arena:expr, neg!($($inner:tt)*)) => {{
        let inner = $crate::node_ty!($N; $arena, $($inner)*);
        $arena.intern($crate::$N::Neg(inner))
    }};

    ($N:ident; $arena:expr, $arg:tt -> $($ret:tt)*) => {{
        let param = $crate::node_ty!($N; $arena, $arg);
        let body = $crate::node_ty!($N; $arena, $($ret)*);
        $arena.intern($crate::$N::Lambda {
            param,
            body,
        })
    }};
}
