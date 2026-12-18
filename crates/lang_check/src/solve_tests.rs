//! The normal-form solver, including constraints that the union routing and
//! intersection heuristics it replaced rejected.

use indoc::indoc;

use crate::tests::{check_str, get_inferred_root};

fn check(src: &str) {
    let (_module, result) = check_str(src);
    if let Err(err) = result {
        panic!("{src}\nunexpected error: {err:?}");
    }
}

fn root(src: &str) -> String {
    get_inferred_root(src).to_string()
}

/// `string <: "lit" ∨ α` must not be routed to `"lit"`.
#[test]
fn not_equal_literal_accepts_any_string() {
    check(indoc! {r#"
        let g = name: if name == "global" then 0 else builtins.stringLength name;
        in g (builtins.toJSON 1)
    "#});
    check(indoc! {r#"
        let s = builtins.getEnv "X";
        in if s != "" then builtins.stringLength s else 0
    "#});
    check(indoc! {r#"
        let f = n: if n != "*" then builtins.stringLength n else 0;
        in f (builtins.toJSON 1)
    "#});
}

#[test]
fn two_presence_guards_then_select_or() {
    check("(s: s ? a && s ? b && (s.c or true)) { a = 1; b = 2; c = true; }");
}

/// `!(x ? f)` keeps the earlier `x != null`.
#[test]
fn lacks_field_keeps_earlier_narrowing() {
    check(r#"let f = x: if x != null && !(x ? _type) then x.foo else 0; in f null"#);
}

#[test]
fn union_with_type_variable_accepts_member() {
    check(indoc! {r#"
        let
          /** type: f :: (a | null) -> [a] */
          f = x: if x == null then [] else [x];
        in f "s"
    "#});
}

/// The merged union `{ a: ⊤, ... } ∨ { b: γ, ... }` is `{ ... }`; the record
/// must still reach `{ b: γ, ... }` so `x.b`'s type gets `int`.
#[test]
fn presence_guard_chain_keeps_field_flow() {
    let src = "(x: if x ? a then x.a else if x ? b then x.b else null) { b = 1; }";
    assert_eq!(root(src), "null | int");

    let src = r#"(x: if x ? a then x.a else if x ? b then x.b else null) { b = 1; a = "s"; }"#;
    assert_eq!(root(src), "null | string");
}

/// `x ? f` on a record that doesn't list `f` knows nothing of its type.
#[test]
fn presence_guard_field_on_open_record_is_unknown() {
    check("{ name, ... }@pkg: if !pkg ? os || !pkg.os then 1 else 2");
}

/// `α ∧ int <: string` is reported, though `α <: ¬int` would satisfy it.
#[test]
fn narrowed_disjoint_use_is_an_error() {
    let src = "x: if builtins.isInt x then builtins.stringLength x else 0";
    assert!(
        check_str(src).1.is_err(),
        "expected an error for a dead narrowed branch"
    );
}

/// A `Map` over a variable meets a union through its record member.
#[test]
fn opaque_map_into_union() {
    let src = indoc! {r#"
        let
          /** type: f :: r -> Map(r, k -> v -> int) */
          f = r: throw "f";
          /** type: g :: ({ a: int, ... } | null) -> int */
          g = x: 1;
        in r: g (f r)
    "#};
    assert_eq!(root(src), "{ a: a, ... } -> int");

    let src = indoc! {r#"
        let
          /** type: f :: r -> Map(r, k -> v -> int) */
          f = r: throw "f";
          /** type: g :: ({ a: string, ... } | null) -> int */
          g = x: 1;
        in r: g (f r)
    "#};
    assert!(check_str(src).1.is_err(), "int field into string");

    let src = indoc! {r#"
        let
          /** type: f :: r -> Map(r, k -> v -> int) */
          f = r: throw "f";
          /** type: g :: (int | null) -> int */
          g = x: 1;
        in r: g (f r)
    "#};
    assert!(check_str(src).1.is_err(), "a Map is a record");
}

/// `Keys` over a variable within a union of literals bounds the record's keys.
#[test]
fn opaque_keys_into_union() {
    let src = indoc! {r#"
        let
          /** type: f :: r -> Keys(r) */
          f = r: throw "f";
          /** type: g :: ("a" | null) -> int */
          g = x: 1;
        in r: g (f r)
    "#};
    assert_eq!(root(src), "{ a?: a } -> int");
}

/// A record into a union with a `Map` member.
#[test]
fn record_into_union_with_map() {
    let src = indoc! {r#"
        r:
        let
          /** type: g :: (Map(r, k -> v -> int) | null) -> int */
          g = x: 1;
        in g { a = 1; }
    "#};
    check(src);

    let src = indoc! {r#"
        r:
        let
          /** type: g :: (Map(r, k -> v -> int) | null) -> int */
          g = x: 1;
        in g 1
    "#};
    assert!(check_str(src).1.is_err(), "an int is not a Map");
}

mod frozen {
    use std::collections::HashMap;
    use std::sync::Arc;

    use lang_ty::Ty;

    use crate::aliases::TypeAliasRegistry;
    use crate::{CheckCtx, Polarity, TyId};

    fn frozen(ctx: &mut CheckCtx<'_>, ty: &str) -> TyId {
        let (_, parsed) = comment_parser::parse_inline_type_alias(&format!("type T = {ty};"))
            .expect("a type alias");
        let interned = ctx.intern_fresh_ty(parsed);
        let (arena, root) = crate::collect::canonicalize_standalone(
            &ctx.types.storage,
            interned,
            Polarity::Positive,
        );
        ctx.intern_frozen(&lang_ty::Owned::new(Arc::new(arena), root).into())
    }

    fn record(ctx: &mut CheckCtx<'_>, field: TyId) -> TyId {
        ctx.alloc_concrete(Ty::AttrSet(lang_ty::AttrSetTy {
            fields: [("a".into(), field)].into_iter().collect(),
            ..lang_ty::AttrSetTy::new()
        }))
    }

    fn with_ctx(f: impl FnOnce(&mut CheckCtx<'_>)) {
        let r = lang_ast::run_syntax_pipeline("1");
        let mut ctx = CheckCtx::new(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            Arc::new(TypeAliasRegistry::default()),
            HashMap::default(),
            Arc::default(),
        );
        f(&mut ctx);
    }

    fn instance(ctx: &CheckCtx<'_>, id: TyId) -> u32 {
        match ctx.types.storage.get(id) {
            crate::storage::TypeEntry::Concrete(Ty::Frozen(frozen)) => frozen.inst,
            other => panic!("not frozen: {other:?}"),
        }
    }

    /// Into an imported intersection, each member is checked lazily: a big
    /// `callPackage`-style intersection stays frozen.
    #[test]
    fn frozen_intersection_stays_frozen() {
        with_ctx(|ctx| {
            let int = ctx.alloc_prim(lang_ty::PrimitiveTy::Int);
            let string = ctx.alloc_prim(lang_ty::PrimitiveTy::String);

            let imported = frozen(ctx, "{ a: int, ... } & { a: int, c?: a -> a, ... }");
            let inst = instance(ctx, imported);
            let a_int = record(ctx, int);
            assert!(ctx.constrain(a_int, imported).is_ok());
            let iv = ctx.types.storage.instance(inst).vars.as_ref();
            assert!(iv.is_none_or(|iv| iv.vars.is_empty()));

            let imported = frozen(ctx, "{ a: int, ... } & { b: int, ... }");
            let a_string = record(ctx, string);
            assert!(ctx.constrain(a_string, imported).is_err());
        });
    }

    /// Between two imported records, only the fields the supertype names
    /// are materialized: a context arg like `pkgs` passed to an imported
    /// module stays frozen.
    #[test]
    fn frozen_record_into_frozen_record_stays_frozen() {
        with_ctx(|ctx| {
            let sub = frozen(ctx, "{ a: int, b: c -> c }");
            let inst = instance(ctx, sub);
            let sup = frozen(ctx, "{ a: int, ... }");
            assert!(ctx.constrain(sub, sup).is_ok());
            let iv = ctx.types.storage.instance(inst).vars.as_ref();
            assert!(iv.is_none_or(|iv| iv.vars.is_empty()));

            let sub = frozen(ctx, "{ a: string, b: int }");
            let sup = frozen(ctx, "{ a: int, ... }");
            assert!(ctx.constrain(sub, sup).is_err());

            let sub = frozen(ctx, "{ b: int }");
            let sup = frozen(ctx, "{ a: int, ... }");
            assert!(ctx.constrain(sub, sup).is_err());
        });
    }

    /// `x.a or d` demands `x <: { a?: β, ... } ∨ ¬{ ... }`. An imported
    /// record (a context arg like NixOS `config`) stays frozen.
    #[test]
    fn frozen_record_into_selectable_union_stays_frozen() {
        with_ctx(|ctx| {
            let int = ctx.alloc_prim(lang_ty::PrimitiveTy::Int);

            let sub = frozen(ctx, "{ a: int, b: c -> c }");
            let inst = instance(ctx, sub);
            let sup = selectable(ctx, int);
            assert!(ctx.constrain(sub, sup).is_ok());
            let iv = ctx.types.storage.instance(inst).vars.as_ref();
            assert!(iv.is_none_or(|iv| iv.vars.is_empty()));

            let sub = frozen(ctx, "{ a: string, b: int }");
            let sup = selectable(ctx, int);
            assert!(ctx.constrain(sub, sup).is_err());

            let sub = frozen(ctx, "{ b: int }");
            let sup = selectable(ctx, int);
            assert!(ctx.constrain(sub, sup).is_ok());
        });
    }

    /// `{ a?: field, ... } ∨ ¬{ ... }`
    fn selectable(ctx: &mut CheckCtx<'_>, field: TyId) -> TyId {
        let optional = [smol_str::SmolStr::from("a")].into_iter().collect();
        let attr = ctx.alloc_concrete(Ty::AttrSet(lang_ty::AttrSetTy {
            fields: [("a".into(), field)].into_iter().collect(),
            dyn_ty: None,
            open: true,
            extras: lang_ty::Extras::new(optional, Default::default()),
        }));
        let any_attr = ctx.alloc_empty_open_attrset();
        let non_attr = ctx.alloc_concrete(Ty::Neg(any_attr));
        ctx.alloc_concrete(Ty::Union(attr, non_attr))
    }

    /// A frozen import inside a set operation is materialized.
    #[test]
    fn frozen_member_is_materialized() {
        with_ctx(member_is_materialized);
    }

    fn member_is_materialized(ctx: &mut CheckCtx<'_>) {
        let null = ctx.alloc_prim(lang_ty::PrimitiveTy::Null);
        let int = ctx.alloc_prim(lang_ty::PrimitiveTy::Int);
        let string = ctx.alloc_prim(lang_ty::PrimitiveTy::String);

        // { a: int } <: Frozen({ a: int }) | null
        let imported = frozen(ctx, "{ a: int }");
        let sup = ctx.alloc_concrete(Ty::Union(imported, null));
        let good = record(ctx, int);
        assert!(ctx.constrain(good, sup).is_ok());
        let bad = record(ctx, string);
        assert!(ctx.constrain(bad, sup).is_err());

        // Frozen({ a: int }) ∧ ¬null <: { a: int } | { a: string }
        let imported = frozen(ctx, "{ a: int }");
        let not_null = ctx.alloc_concrete(Ty::Neg(null));
        let sub = ctx.alloc_concrete(Ty::Inter(imported, not_null));
        let a_string = record(ctx, string);
        assert!(ctx.constrain(sub, a_string).is_err());
        let a_int = record(ctx, int);
        assert!(ctx.constrain(sub, a_int).is_ok());
    }
}
