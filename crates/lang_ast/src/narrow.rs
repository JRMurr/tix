// ==============================================================================
// Type Narrowing — condition analysis for flow-sensitive typing (AST layer)
// ==============================================================================
//
// Purely syntactic analysis of if-then-else conditions to derive type narrowings
// for each branch. Moved here from lang_check so that the SCC grouping pass
// (nameres::traverse_expr) can detect narrowing scopes during its existing AST
// walk, eliminating a duplicate pre-pass.
//
// These functions only depend on the Module, NameResolution, and binding_exprs
// — they perform no type inference.

use rustc_hash::FxHashMap as HashMap;

use lang_ty::PrimitiveTy;

use crate::nameres::ResolveResult;
use crate::{BinOP, Expr, ExprBinOp, ExprId, Literal, NameId, NormalBinOp};
use smol_str::SmolStr;

/// Maximum depth for tracing through local alias chains when resolving
/// builtin references (e.g. `let isNull = builtins.isNull; in isNull x`).
/// Prevents infinite loops through pathological alias chains.
const MAX_ALIAS_TRACE_DEPTH: u8 = 3;

/// Maximum nesting of user-defined predicates inlined into a condition
/// (e.g. `isNode = v: isCommand v`). Also stops recursive predicates.
const MAX_PREDICATE_INLINE_DEPTH: u8 = 3;

/// What a condition tells us about a variable's type in a given branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NarrowPredicate {
    /// The variable is known to be a specific primitive type.
    /// Covers `isNull x` (IsType(Null)), `isString x` (IsType(String)), etc.
    IsType(PrimitiveTy),
    /// The variable is known to NOT be a specific primitive type.
    /// Covers else-branches of type predicates.
    IsNotType(PrimitiveTy),
    /// The variable is the string literal (from `x == "lit"`).
    IsStrLit(SmolStr),
    /// The variable is not the string literal (else-branch of `x == "lit"`).
    IsNotStrLit(SmolStr),
    /// The variable is known to have a field with this name (from `x ? field`).
    HasField(SmolStr),
    /// The variable is known to NOT have a field (else-branch of `x ? field`).
    NotHasField(SmolStr),
    /// The variable is known to be an attrset (from `isAttrs x`).
    IsAttrSet,
    /// The variable is known to NOT be an attrset.
    IsNotAttrSet,
    /// The variable is known to be a list (from `isList x`).
    IsList,
    /// The variable is known to NOT be a list.
    IsNotList,
    /// The variable is known to be a function (from `isFunction x`).
    IsFunction,
    /// The variable is known to NOT be a function.
    IsNotFunction,
    /// The variable is an attrset whose field passes the inner test
    /// (`{ f: T, ... }`): `x.f == "a"` narrows `x` by its tag.
    Field(SmolStr, Box<NarrowPredicate>),
    /// The variable is not an attrset whose field passes the inner test
    /// (`¬{ f: T, ... }`): the else-branch of `x ? a.b`.
    NotField(SmolStr, Box<NarrowPredicate>),
    /// Both tests hold (`T ∧ U`): one side's facts in a disjunction.
    Both(Box<NarrowPredicate>, Box<NarrowPredicate>),
    /// Either test holds (`T ∨ U`): the then-branch of `isInt x || isString x`.
    Either(Box<NarrowPredicate>, Box<NarrowPredicate>),
    /// `fun x` with a callee the syntax says nothing about. If `fun`'s type
    /// turns out to be a predicate (`a -> a is T`), the variable is a `T`
    /// where the call holds and not a `T` where it fails. Resolved during
    /// inference; narrows nothing for any other callee.
    ByCallee { fun: ExprId, outcome: CallOutcome },
}

/// The result of a predicate call under which a branch is reached.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallOutcome {
    Holds,
    Fails,
}

/// A narrowing derived from a condition expression — binds a path to a
/// predicate that holds in a specific branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NarrowBinding {
    pub name: NameId,
    /// Static field chain from `name`: `[a, b]` for `x.a.b`, empty for `x`.
    pub path: Vec<SmolStr>,
    pub predicate: NarrowPredicate,
}

/// A local name and a static field chain from it: what a fact is about.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Subject {
    name: NameId,
    path: Vec<SmolStr>,
}

impl Subject {
    fn bind(&self, predicate: NarrowPredicate) -> NarrowBinding {
        NarrowBinding {
            name: self.name,
            path: self.path.clone(),
            predicate,
        }
    }

    fn field(&self, key: SmolStr) -> Subject {
        let mut path = self.path.clone();
        path.push(key);
        Subject {
            name: self.name,
            path,
        }
    }

    fn name(name: NameId) -> Subject {
        Subject {
            name,
            path: Vec::new(),
        }
    }

    fn field_chain(&self, keys: &[SmolStr]) -> Subject {
        let mut path = self.path.clone();
        path.extend_from_slice(keys);
        Subject {
            name: self.name,
            path,
        }
    }

    /// `x.a` and `b` for `x.a.b`.
    fn split_last(&self) -> Option<(Subject, SmolStr)> {
        let (last, parent) = self.path.split_last()?;
        let parent = Subject {
            name: self.name,
            path: parent.to_vec(),
        };
        Some((parent, last.clone()))
    }

    /// Facts that every field on the path is present: `x: { a: ⊤ }` and
    /// `x.a: { b: ⊤ }` for `x.a.b`.
    fn presence(&self) -> Vec<NarrowBinding> {
        let mut prefix = Subject {
            name: self.name,
            path: Vec::new(),
        };
        let mut facts = Vec::with_capacity(self.path.len());
        for key in &self.path {
            facts.push(prefix.bind(NarrowPredicate::HasField(key.clone())));
            prefix = prefix.field(key.clone());
        }
        facts
    }
}

/// The narrowings to apply in each branch of an if-then-else.
#[derive(Debug, Clone, Default)]
pub struct NarrowInfo {
    pub then_branch: Vec<NarrowBinding>,
    pub else_branch: Vec<NarrowBinding>,
}

impl NarrowInfo {
    /// The facts of the negated condition.
    fn flip(self) -> Self {
        NarrowInfo {
            then_branch: self.else_branch,
            else_branch: self.then_branch,
        }
    }
}

/// Known library functions where the first argument is a boolean guard
/// and the second argument is only evaluated when the guard is true.
/// For type-narrowing purposes, the second argument is inferred as if
/// it were the then-branch of `if guard then arg else <default>`.
//
// TODO(approach-B): Replace this hardcoded list with an `@inline` annotation
// in .tix stubs. The stub would provide the function body, and the checker
// would inline it to get a real if-then-else that the existing narrowing
// handles. Key files for that:
//   - comment_parser/src/tix_decl.pest  (add @inline + body grammar)
//   - comment_parser/src/tix_collect.rs (parse annotation + body)
//   - lang_check/src/aliases.rs         (store inline bodies in registry)
//   - detect_conditional_fn becomes: lookup inline body → check if it's an
//     if-then-else on the first param → extract narrowing from that
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConditionalFn {
    /// lib.optionalString, lib.strings.optionalString
    OptionalString,
    /// lib.optionalAttrs, lib.attrsets.optionalAttrs
    OptionalAttrs,
    /// lib.optional, lib.lists.optional
    Optional,
    /// lib.optionals, lib.lists.optionals
    Optionals,
    /// lib.mkIf
    MkIf,
}

/// Leaf names that identify conditional library functions.
const CONDITIONAL_FN_NAMES: &[(&str, ConditionalFn)] = &[
    ("optionalString", ConditionalFn::OptionalString),
    ("optionalAttrs", ConditionalFn::OptionalAttrs),
    ("optional", ConditionalFn::Optional),
    ("optionals", ConditionalFn::Optionals),
    ("mkIf", ConditionalFn::MkIf),
];

/// Primitive type predicates: isNull, isString, isInt, etc.
/// Both then-branch and else-branch get narrowing (IsType / IsNotType).
const TYPE_PREDICATES: &[(&str, PrimitiveTy)] = &[
    ("isNull", PrimitiveTy::Null),
    ("isString", PrimitiveTy::String),
    ("isInt", PrimitiveTy::Int),
    ("isFloat", PrimitiveTy::Float),
    ("isBool", PrimitiveTy::Bool),
    ("isPath", PrimitiveTy::Path),
];

/// Compound-type predicates: isAttrs, isList, isFunction, with the
/// then-branch and else-branch narrowing.
const COMPOUND_PREDICATES: &[(&str, NarrowPredicate, NarrowPredicate)] = &[
    (
        "isAttrs",
        NarrowPredicate::IsAttrSet,
        NarrowPredicate::IsNotAttrSet,
    ),
    (
        "isList",
        NarrowPredicate::IsList,
        NarrowPredicate::IsNotList,
    ),
    (
        "isFunction",
        NarrowPredicate::IsFunction,
        NarrowPredicate::IsNotFunction,
    ),
];

/// The test a builtin `is*` function performs on its argument:
/// `isString` → `IsType(string)`, `isAttrs` → `IsAttrSet`.
pub fn builtin_type_test(builtin: &str) -> Option<NarrowPredicate> {
    let on_primitive = TYPE_PREDICATES
        .iter()
        .find(|(name, _)| *name == builtin)
        .map(|&(_, prim)| NarrowPredicate::IsType(prim));

    on_primitive.or_else(|| {
        COMPOUND_PREDICATES
            .iter()
            .find(|(name, ..)| *name == builtin)
            .map(|(_, test, _)| test.clone())
    })
}

/// Look up a narrowing predicate by builtin leaf name and return the
/// corresponding NarrowInfo for the given subject.
fn narrow_info_for_predicate(leaf_name: &str, subject: &Subject) -> Option<NarrowInfo> {
    let (holds, fails) = TYPE_PREDICATES
        .iter()
        .find(|(name, _)| *name == leaf_name)
        .map(|&(_, prim)| {
            (
                NarrowPredicate::IsType(prim),
                NarrowPredicate::IsNotType(prim),
            )
        })
        .or_else(|| {
            COMPOUND_PREDICATES
                .iter()
                .find(|(name, ..)| *name == leaf_name)
                .map(|(_, holds, fails)| (holds.clone(), fails.clone()))
        })?;

    Some(NarrowInfo {
        then_branch: vec![subject.bind(holds)],
        else_branch: vec![subject.bind(fails)],
    })
}

// ==============================================================================
// Module + NameResolution convenience alias
// ==============================================================================

type NameRes = crate::NameResolution;
type Mod = crate::Module;
type BindingExprs = HashMap<NameId, ExprId>;

// ==============================================================================
// Public API — analysis entry points
// ==============================================================================

/// Analyze a condition expression to extract type narrowing information.
///
/// Returns a default (empty) `NarrowInfo` if the condition doesn't match
/// any recognized narrowing pattern. The analysis is purely syntactic — it
/// pattern-matches on the AST structure without evaluating anything.
pub fn analyze_condition(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    cond: ExprId,
) -> NarrowInfo {
    analyze_at(module, name_res, binding_exprs, cond, 0)
}

/// `analyze_condition` at a user-predicate inlining depth.
fn analyze_at(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    cond: ExprId,
    depth: u8,
) -> NarrowInfo {
    crate::stack::with_stack(|| {
        analyze_condition_inner(module, name_res, binding_exprs, cond, depth)
    })
}

fn analyze_condition_inner(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    cond: ExprId,
    depth: u8,
) -> NarrowInfo {
    let analyze = |expr| analyze_at(module, name_res, binding_exprs, expr, depth);

    match &module[cond] {
        // ── p == literal / literal == p / p != literal / literal != p ─
        Expr::BinOp {
            lhs,
            rhs,
            op: BinOP::Normal(NormalBinOp::Expr(op)),
        } if matches!(op, ExprBinOp::Equal | ExprBinOp::NotEqual) => {
            let info = literal_comparison(module, name_res, *lhs, *rhs)
                .or_else(|| literal_comparison(module, name_res, *rhs, *lhs))
                .unwrap_or_default();
            match op {
                ExprBinOp::Equal => info,
                _ => info.flip(),
            }
        }

        // ── p ? a.b — presence along the path ───────────────────────
        Expr::HasAttr { set, attrpath } => {
            let Some(subject) = subject(module, name_res, *set) else {
                return NarrowInfo::default();
            };
            has_attr(module, &subject, attrpath)
        }

        // ── !cond — flip the narrowing ──────────────────────────────
        Expr::UnaryOp {
            op: rnix::ast::UnaryOpKind::Invert,
            expr: inner,
        } => analyze(*inner).flip(),

        // ── a && b — both hold in then-branch ────────────────────────
        Expr::BinOp {
            lhs,
            rhs,
            op: BinOP::Normal(NormalBinOp::Bool(crate::BoolBinOp::And)),
        } => {
            let (a, b) = (analyze(*lhs), analyze(*rhs));
            NarrowInfo {
                else_branch: either(&a.else_branch, &b.else_branch),
                then_branch: [a.then_branch, b.then_branch].concat(),
            }
        }

        // ── a || b — both fail in else-branch ────────────────────────
        Expr::BinOp {
            lhs,
            rhs,
            op: BinOP::Normal(NormalBinOp::Bool(crate::BoolBinOp::Or)),
        } => {
            let a = analyze(*lhs);
            // `a || throw "…"` is true only where `a` is.
            if diverges(module, name_res, binding_exprs, *rhs) {
                return a;
            }
            let b = analyze(*rhs);
            NarrowInfo {
                then_branch: either(&a.then_branch, &b.then_branch),
                else_branch: [a.else_branch, b.else_branch].concat(),
            }
        }

        // ── a -> b — false only where a holds and b fails ───────────
        Expr::BinOp {
            lhs,
            rhs,
            op: BinOP::Normal(NormalBinOp::Bool(crate::BoolBinOp::Implication)),
        } => {
            let (a, b) = (analyze(*lhs), analyze(*rhs));
            NarrowInfo {
                then_branch: either(&a.else_branch, &b.then_branch),
                else_branch: [a.then_branch, b.else_branch].concat(),
            }
        }

        // ── c, let-bound to a condition ─────────────────────────────
        Expr::Reference(_) => {
            if depth >= MAX_PREDICATE_INLINE_DEPTH {
                return NarrowInfo::default();
            }
            let Some(ResolveResult::Definition(name)) = name_res.get(cond) else {
                return NarrowInfo::default();
            };
            let Some(&value) = binding_exprs.get(name) else {
                return NarrowInfo::default();
            };
            analyze_at(module, name_res, binding_exprs, value, depth + 1)
        }

        // ── is* builtins: isNull, isString, isInt, isAttrs, etc. ────
        Expr::Apply { fun, arg } => {
            // Resolve the callee's builtin name once, then a single table
            // lookup — instead of one recursive alias-tracing walk per
            // known predicate name.
            if let Some(callee) = builtin_callee_name(module, name_res, binding_exprs, *fun, 0) {
                if is_predicate_name(&callee) {
                    let Some(subject) = subject(module, name_res, *arg) else {
                        return NarrowInfo::default();
                    };
                    if let Some(info) = narrow_info_for_predicate(&callee, &subject) {
                        return info;
                    }
                }
            }

            // Also check for `builtins.hasAttr "field" x` — a curried
            // two-arg call pattern where the outer Apply has arg=x and
            // fun is itself Apply { fun: hasAttr_ref, arg: string_literal }.
            if let Some(info) =
                try_hasattr_builtin_call(module, name_res, binding_exprs, *fun, *arg)
            {
                return info;
            }

            // Fallback: recognize `lib.*.isString x` etc. by leaf name.
            // This handles nixpkgs patterns like `lib.types.isString`,
            // `lib.trivial.isFunction`, `lib.isAttrs` where the function
            // is a Select chain that doesn't resolve to a builtin.
            if let Some((leaf, subject)) =
                try_select_chain_predicate(module, name_res, binding_exprs, *fun, *arg)
            {
                if let Some(info) = narrow_info_for_predicate(&leaf, &subject) {
                    return info;
                }
            }

            // A branch the inlined body says nothing about (the then-branch
            // of `v: isInt v || isString v`) reads the callee's type.
            let inlined = inline_user_predicate(module, name_res, binding_exprs, *fun, *arg, depth)
                .unwrap_or_default();
            let callee = by_callee(module, name_res, *fun, *arg).unwrap_or_default();
            let or_callee = |inlined: Vec<NarrowBinding>, callee| match inlined.is_empty() {
                true => callee,
                false => inlined,
            };
            NarrowInfo {
                then_branch: or_callee(inlined.then_branch, callee.then_branch),
                else_branch: or_callee(inlined.else_branch, callee.else_branch),
            }
        }

        _ => NarrowInfo::default(),
    }
}

/// Facts of `p ? k1.k2…`: each key present in the then-branch, up to the
/// first dynamic key (whose parent is then an attrset). The else-branch
/// knows the path is missing somewhere, so only a fully static path says
/// anything there.
fn has_attr(module: &Mod, subject: &Subject, attrpath: &[ExprId]) -> NarrowInfo {
    let keys: Vec<SmolStr> = attrpath
        .iter()
        .map_while(|&key| static_key(module, key))
        .collect();

    let mut then_branch = subject.field_chain(&keys).presence();
    if keys.len() < attrpath.len() {
        then_branch.push(subject.field_chain(&keys).bind(NarrowPredicate::IsAttrSet));
    }

    let else_branch = match keys.split_first() {
        Some((first, rest)) if keys.len() == attrpath.len() => {
            let nested = rest.iter().rev().fold(None, |inner, key| {
                Some(match inner {
                    None => NarrowPredicate::HasField(key.clone()),
                    Some(inner) => NarrowPredicate::Field(key.clone(), Box::new(inner)),
                })
            });
            let missing = match nested {
                None => NarrowPredicate::NotHasField(first.clone()),
                Some(inner) => NarrowPredicate::NotField(first.clone(), Box::new(inner)),
            };
            vec![subject.bind(missing)]
        }
        _ => vec![],
    };

    NarrowInfo {
        then_branch,
        else_branch,
    }
}

/// Facts of "`a` or `b` hold", where each is a list of facts. Expressible
/// only when all are about one path and come from the syntax: one fact
/// `T₁ ∧ … ∨ U₁ ∧ …`.
fn either(a: &[NarrowBinding], b: &[NarrowBinding]) -> Vec<NarrowBinding> {
    let (Some(first), Some(_)) = (a.first(), b.first()) else {
        return vec![];
    };
    let same_path = |f: &NarrowBinding| f.name == first.name && f.path == first.path;
    let syntactic = |f: &NarrowBinding| !matches!(f.predicate, NarrowPredicate::ByCallee { .. });
    if !a.iter().chain(b).all(|f| same_path(f) && syntactic(f)) {
        return vec![];
    }

    let all = |facts: &[NarrowBinding]| {
        facts
            .iter()
            .map(|f| f.predicate.clone())
            .reduce(|t, u| NarrowPredicate::Both(Box::new(t), Box::new(u)))
            .expect("non-empty")
    };
    vec![NarrowBinding {
        name: first.name,
        path: first.path.clone(),
        predicate: NarrowPredicate::Either(Box::new(all(a)), Box::new(all(b))),
    }]
}

/// `throw …` or `abort …`: never returns.
fn diverges(module: &Mod, name_res: &NameRes, binding_exprs: &BindingExprs, expr: ExprId) -> bool {
    let Expr::Apply { fun, .. } = &module[expr] else {
        return false;
    };
    is_builtin_call(module, name_res, binding_exprs, *fun, "throw")
        || is_builtin_call(module, name_res, binding_exprs, *fun, "abort")
}

/// `isCommand x` where `isCommand = v: <condition on v>` is a local binding:
/// analyze the predicate's body and move its narrowings from `v` to `x`.
/// Narrowings on other names (captured variables) are dropped.
// TODO: predicates from other files or stubs (e.g. `nargs.isCommand`) need a
// type-level predicate signature; see SESSION.md.
fn inline_user_predicate(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    fun: ExprId,
    arg: ExprId,
    depth: u8,
) -> Option<NarrowInfo> {
    if depth >= MAX_PREDICATE_INLINE_DEPTH {
        return None;
    }

    let Some(ResolveResult::Definition(pred_name)) = name_res.get(fun) else {
        return None;
    };
    // A declared type is the contract: `by_callee` reads it, so `isStr x`
    // and `preds.isStr x` agree.
    if has_type_annotation(module, *pred_name) {
        return None;
    }
    let &pred_expr = binding_exprs.get(pred_name)?;
    let Expr::Lambda {
        param: Some(param),
        pat: None,
        body,
    } = &module[pred_expr]
    else {
        return None;
    };
    let target = subject(module, name_res, arg)?;

    let info = analyze_at(module, name_res, binding_exprs, *body, depth + 1);
    let rebind = |bindings: Vec<NarrowBinding>| {
        bindings
            .into_iter()
            .filter(|b| b.name == *param)
            // A `ByCallee` keeps pointing at the callee inside the
            // predicate's body (`v: isAttrs v && imported.isCmd v`);
            // inference instantiates that callee's type at each use.
            .map(|b| target.field_chain(&b.path).bind(b.predicate))
            .collect()
    };

    Some(NarrowInfo {
        then_branch: rebind(info.then_branch),
        else_branch: rebind(info.else_branch),
    })
}

/// `fun x` for any callee: narrow `x` by whatever predicate type `fun` has.
fn by_callee(module: &Mod, name_res: &NameRes, fun: ExprId, arg: ExprId) -> Option<NarrowInfo> {
    let subject = subject(module, name_res, arg)?;
    let binding = |outcome| subject.bind(NarrowPredicate::ByCallee { fun, outcome });

    Some(NarrowInfo {
        then_branch: vec![binding(CallOutcome::Holds)],
        else_branch: vec![binding(CallOutcome::Fails)],
    })
}

// ==============================================================================
// Predicate shapes — what a lambda body tests about its parameter
// ==============================================================================

/// A lambda body that is, in full, a test on the lambda's parameter: the
/// body is `true` exactly when the parameter satisfies the shape. Inference
/// turns it into the `T` of `a -> a is T`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PredShape {
    /// A recognized test on the parameter: `isString v`, `v ? f`,
    /// `v == null`. Only the positive predicates (`IsType`, `HasField`,
    /// `IsAttrSet`, `IsList`, `IsFunction`) appear here.
    Test(NarrowPredicate),
    /// `g v` for any other callee: whatever `g`'s type asserts, if anything.
    Callee(ExprId),
    And(Box<PredShape>, Box<PredShape>),
    Or(Box<PredShape>, Box<PredShape>),
    Not(Box<PredShape>),
}

/// The shape of `body` as a test on `param`, or `None` if any part of it is
/// not one. Exactness is the point: with an unrecognized conjunct
/// (`isString v && f v 3`) a `false` result proves nothing, so there is no
/// `T` the body is true *iff* the parameter is.
pub fn predicate_shape(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    body: ExprId,
    param: NameId,
) -> Option<PredShape> {
    crate::stack::with_stack(|| {
        let recurse = |expr| predicate_shape(module, name_res, binding_exprs, expr, param);
        let both = |lhs, rhs| Some((Box::new(recurse(lhs)?), Box::new(recurse(rhs)?)));

        match &module[body] {
            Expr::UnaryOp {
                op: rnix::ast::UnaryOpKind::Invert,
                expr: inner,
            } => Some(PredShape::Not(Box::new(recurse(*inner)?))),

            Expr::BinOp {
                lhs,
                rhs,
                op: BinOP::Normal(NormalBinOp::Bool(crate::BoolBinOp::And)),
            } => both(*lhs, *rhs).map(|(a, b)| PredShape::And(a, b)),

            Expr::BinOp {
                lhs,
                rhs,
                op: BinOP::Normal(NormalBinOp::Bool(crate::BoolBinOp::Or)),
            } => both(*lhs, *rhs).map(|(a, b)| PredShape::Or(a, b)),

            Expr::Apply { fun, arg } => {
                // `builtins.hasAttr "f" v`
                if let Some(info) =
                    try_hasattr_builtin_call(module, name_res, binding_exprs, *fun, *arg)
                {
                    return exact_test(&info, param);
                }
                if expr_as_local_name(module, name_res, *arg) != Some(param) {
                    return None;
                }

                let builtin = builtin_callee_name(module, name_res, binding_exprs, *fun, 0)
                    .filter(|name| is_predicate_name(name))
                    .or_else(|| {
                        try_select_chain_predicate(module, name_res, binding_exprs, *fun, *arg)
                            .map(|(leaf, _)| leaf)
                    })
                    .and_then(|name| narrow_info_for_predicate(&name, &Subject::name(param)));

                match builtin {
                    Some(info) => exact_test(&info, param),
                    // Not inlined, unlike `analyze_condition`: an inlined
                    // body cannot tell exact from inexact. The callee's own
                    // inferred type can.
                    None => Some(PredShape::Callee(*fun)),
                }
            }

            // `v == null`, `v ? f`: no user predicates involved, so the
            // condition analysis is exact about what it recognizes.
            Expr::BinOp { .. } | Expr::HasAttr { .. } => {
                let info = analyze_condition(module, name_res, binding_exprs, body);
                exact_test(&info, param)
            }

            _ => None,
        }
    })
}

/// Read a leaf condition's narrowing as an exact test on `param`.
///
/// Exact means the else-branch is the negation of the then-branch
/// (`IsType`/`IsNotType`, `HasField`/`NotHasField`, `IsList`/`IsNotList`).
/// A test on a field (`v.f != null`) is a record test: it holds exactly for
/// `{ f: ~null, ... }`, and any other value gives `false` or throws.
fn exact_test(info: &NarrowInfo, param: NameId) -> Option<PredShape> {
    fn fact_on(
        bindings: &[NarrowBinding],
        param: NameId,
    ) -> Option<(&[SmolStr], &NarrowPredicate)> {
        match bindings {
            [binding] if binding.name == param => Some((&binding.path, &binding.predicate)),
            _ => None,
        }
    }

    let (path, holds) = fact_on(&info.then_branch, param)?;
    let (else_path, fails) = fact_on(&info.else_branch, param)?;
    if path != else_path {
        return None;
    }

    let shape = exact_pair(holds.clone(), fails.clone())?;
    if path.is_empty() {
        return Some(shape);
    }

    let field = path.iter().rev().fold(holds.clone(), |inner, key| {
        NarrowPredicate::Field(key.clone(), Box::new(inner))
    });
    Some(PredShape::Test(field))
}

/// The test whose then-facts are `holds` and else-facts exactly `fails`.
fn exact_pair(holds: NarrowPredicate, fails: NarrowPredicate) -> Option<PredShape> {
    use NarrowPredicate::*;

    let test = |predicate| PredShape::Test(predicate);
    match (holds, fails) {
        (IsType(a), IsNotType(b)) if a == b => Some(test(IsType(a))),
        (IsAttrSet, IsNotAttrSet) => Some(test(IsAttrSet)),
        (IsList, IsNotList) => Some(test(IsList)),
        (IsFunction, IsNotFunction) => Some(test(IsFunction)),
        (IsStrLit(a), IsNotStrLit(b)) if a == b => Some(test(IsStrLit(a))),
        (HasField(a), NotHasField(b)) if a == b => Some(test(HasField(a))),
        // `v != "lit"`
        (IsNotStrLit(a), IsStrLit(b)) if a == b => {
            Some(PredShape::Not(Box::new(test(IsStrLit(a)))))
        }
        // `v != null`
        (IsNotType(a), IsType(b)) if a == b => Some(PredShape::Not(Box::new(test(IsType(a))))),
        _ => None,
    }
}

/// Check whether an expression refers to a known conditional library function
/// (e.g. `lib.optionalString`, `optionalString`, `lib.strings.optionalString`).
///
/// Detection uses the same leaf-name-of-Select approach as
/// `try_select_chain_predicate`: we match on the last segment of a Select
/// chain, or on a bare Reference name.
pub fn detect_conditional_fn(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    expr: ExprId,
) -> Option<ConditionalFn> {
    if origin(module, name_res, binding_exprs, expr, 0) == Origin::Local {
        return None;
    }

    let leaf_name: &str = match &module[expr] {
        // `lib.optionalString`, `lib.strings.optionalString`, etc.
        Expr::Select {
            attrpath,
            default_expr: None,
            ..
        } => {
            let leaf_expr = attrpath.last()?;
            match &module[*leaf_expr] {
                Expr::Literal(Literal::String(name)) => name.as_str(),
                _ => return None,
            }
        }
        // Bare reference: `optionalString` (from `with lib;` or local alias)
        Expr::Reference(name) => name.as_str(),
        _ => return None,
    };

    CONDITIONAL_FN_NAMES
        .iter()
        .find(|(name, _)| *name == leaf_name)
        .map(|(_, cf)| *cf)
}

/// Detect `Apply(conditional_fn, cond)` where conditional_fn is a known
/// conditional library function. If so, analyze `cond` for narrowing and
/// return the NarrowInfo to apply to the body argument.
pub fn detect_conditional_apply_narrowing(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    fun_expr: ExprId,
) -> Option<NarrowInfo> {
    let Expr::Apply {
        fun: inner_fn,
        arg: cond_expr,
    } = &module[fun_expr]
    else {
        return None;
    };

    detect_conditional_fn(module, name_res, binding_exprs, *inner_fn)?;

    let info = analyze_condition(module, name_res, binding_exprs, *cond_expr);
    if info.then_branch.is_empty() {
        return None;
    }
    Some(info)
}

/// The facts that hold wherever a binding with dynamic name `key` is
/// evaluated. A binding named `null` is omitted, so in
/// `{ ${if c then "n" else null} = v; }` the value `v` is only evaluated
/// under `c`'s then-facts.
pub fn dynamic_key_facts(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    key: ExprId,
) -> Vec<NarrowBinding> {
    let Expr::IfThenElse {
        cond,
        then_body,
        else_body,
    } = &module[key]
    else {
        return Vec::new();
    };
    let is_null =
        |e: ExprId| expr_literal_primitive(module, name_res, e) == Some(PrimitiveTy::Null);

    let info = || analyze_condition(module, name_res, binding_exprs, *cond);
    match (is_null(*then_body), is_null(*else_body)) {
        (false, true) => info().then_branch,
        (true, false) => info().else_branch,
        _ => Vec::new(),
    }
}

// ==============================================================================
// Internal helpers
// ==============================================================================

/// The literal side of `p == lit`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum ComparedLit {
    Str(SmolStr),
    Prim(PrimitiveTy),
}

impl ComparedLit {
    fn parse(module: &Mod, name_res: &NameRes, expr: ExprId) -> Option<Self> {
        match &module[expr] {
            Expr::Literal(Literal::String(text)) => Some(ComparedLit::Str(text.clone())),
            _ => Some(ComparedLit::Prim(expr_literal_primitive(
                module, name_res, expr,
            )?)),
        }
    }

    /// Whether two literals are the same value; `None` if the syntax can't
    /// tell (`1` and `2` are both `Prim(Int)`).
    fn same_value(&self, other: &Self) -> Option<bool> {
        use ComparedLit::*;
        match (self, other) {
            (Str(a), Str(b)) => Some(a == b),
            (Prim(PrimitiveTy::Null), Prim(PrimitiveTy::Null)) => Some(true),
            (Prim(PrimitiveTy::Null), Str(_)) | (Str(_), Prim(PrimitiveTy::Null)) => Some(false),
            _ => None,
        }
    }
}

/// Facts of `subject == lit`.
///
/// Only singleton types (null, a string literal) let `p == lit` being false
/// prove `p` is not one: `x == 1` being false doesn't mean `x` isn't an int.
/// A string literal compared on a field is also the parent's tag.
fn equality_facts(subject: &Subject, lit: ComparedLit) -> NarrowInfo {
    let (is_lit, is_not_lit) = match lit {
        ComparedLit::Str(text) => (
            NarrowPredicate::IsStrLit(text.clone()),
            Some(NarrowPredicate::IsNotStrLit(text)),
        ),
        ComparedLit::Prim(prim) => (
            NarrowPredicate::IsType(prim),
            matches!(prim, PrimitiveTy::Null).then_some(NarrowPredicate::IsNotType(prim)),
        ),
    };

    let mut info = NarrowInfo {
        then_branch: vec![subject.bind(is_lit.clone())],
        else_branch: is_not_lit.iter().map(|p| subject.bind(p.clone())).collect(),
    };

    if let (NarrowPredicate::IsStrLit(_), Some((parent, key))) = (&is_lit, subject.split_last()) {
        info.then_branch.push(parent.bind(NarrowPredicate::Field(
            key.clone(),
            Box::new(is_lit.clone()),
        )));
        info.else_branch
            .push(parent.bind(NarrowPredicate::NotField(key, Box::new(is_lit))));
    }
    info
}

/// Facts of `subject_expr == literal_expr`, where the subject is a path or
/// a defaulted select `p.f or D` with a literal `D`.
fn literal_comparison(
    module: &Mod,
    name_res: &NameRes,
    subject_expr: ExprId,
    literal_expr: ExprId,
) -> Option<NarrowInfo> {
    let lit = ComparedLit::parse(module, name_res, literal_expr)?;
    if let Some(subject) = subject(module, name_res, subject_expr) {
        return Some(equality_facts(&subject, lit));
    }

    // `p.f or D == lit`: where the result differs from `D`, `p.f` exists
    // and is what was compared.
    let Expr::Select {
        set,
        attrpath,
        default_expr: Some(default),
    } = &module[subject_expr]
    else {
        return None;
    };
    let keys = static_keys(module, attrpath)?;
    let subject = subject(module, name_res, *set)?.field_chain(&keys);
    let default = ComparedLit::parse(module, name_res, *default)?;

    let facts = equality_facts(&subject, lit.clone());
    let with_presence = |mut facts: Vec<NarrowBinding>| {
        facts.extend(subject.presence());
        facts
    };
    match default.same_value(&lit)? {
        true => Some(NarrowInfo {
            then_branch: vec![],
            else_branch: with_presence(facts.else_branch),
        }),
        false => Some(NarrowInfo {
            then_branch: with_presence(facts.then_branch),
            else_branch: vec![],
        }),
    }
}

/// The keyword `false`, not shadowed.
pub fn is_false(module: &Mod, name_res: &NameRes, expr: ExprId) -> bool {
    let Expr::Reference(name) = &module[expr] else {
        return false;
    };
    if name.as_str() != "false" {
        return false;
    }
    match name_res.get(expr) {
        None => true,
        Some(ResolveResult::Builtin(b)) => *b == "false",
        _ => false,
    }
}

/// If the expression is a literal (or a keyword like null/true/false that
/// is represented as a Reference in the AST), return the corresponding
/// PrimitiveTy.
fn expr_literal_primitive(module: &Mod, name_res: &NameRes, expr: ExprId) -> Option<PrimitiveTy> {
    match &module[expr] {
        // null, true, false are References in the Nix AST (no Literal variant).
        Expr::Reference(name) => {
            let is_keyword = |kw: &str| match name_res.get(expr) {
                None => true,
                Some(ResolveResult::Builtin(b)) => *b == kw,
                _ => false,
            };
            match name.as_str() {
                "null" if is_keyword("null") => Some(PrimitiveTy::Null),
                "true" if is_keyword("true") => Some(PrimitiveTy::Bool),
                "false" if is_keyword("false") => Some(PrimitiveTy::Bool),
                _ => None,
            }
        }
        // Actual Literal nodes in the AST.
        Expr::Literal(lit) => match lit {
            Literal::Integer(_) => Some(PrimitiveTy::Int),
            Literal::Float(_) => Some(PrimitiveTy::Float),
            Literal::String(_) => Some(PrimitiveTy::String),
            Literal::Path(_) => Some(PrimitiveTy::Path),
            Literal::Uri => None,
        },
        _ => None,
    }
}

/// If the expression is a Reference that resolves to a local Definition,
/// return its NameId. Returns None for builtins, with-exprs, or unresolved
/// names — we can only narrow locally-bound names.
fn expr_as_local_name(module: &Mod, name_res: &NameRes, expr: ExprId) -> Option<NameId> {
    match &module[expr] {
        Expr::Reference(_) => match name_res.get(expr)? {
            ResolveResult::Definition(name) => Some(*name),
            _ => None,
        },
        _ => None,
    }
}

/// The path `expr` reads, if it is a local name or a static select chain
/// from one: `x.a.b` → `(x, [a, b])`. Selects with a default don't count:
/// `x.a or d` may not be `x.a`.
fn subject(module: &Mod, name_res: &NameRes, expr: ExprId) -> Option<Subject> {
    match &module[expr] {
        // A name from a single `with env;` reads `env.name`. Under nested
        // `with`s the env supplying it is known only once types are.
        Expr::Reference(name) => match name_res.get(expr) {
            Some(ResolveResult::WithExprs(with, outer)) if outer.is_empty() => {
                let Expr::With { env, .. } = &module[*with] else {
                    return None;
                };
                Some(subject(module, name_res, *env)?.field_chain(std::slice::from_ref(name)))
            }
            _ => expr_as_local_name(module, name_res, expr).map(Subject::name),
        },
        Expr::Select {
            set,
            attrpath,
            default_expr: None,
        } => {
            let keys = static_keys(module, attrpath)?;
            Some(subject(module, name_res, *set)?.field_chain(&keys))
        }
        _ => None,
    }
}

/// The path `expr` reads, as a name and field keys (see `subject`).
pub fn path_of(module: &Mod, name_res: &NameRes, expr: ExprId) -> Option<(NameId, Vec<SmolStr>)> {
    let Subject { name, path } = subject(module, name_res, expr)?;
    Some((name, path))
}

/// `x.a or d`: facts for `d`, which is reached only if `x` lacks `a` (or
/// is not an attrset). Single static keys only: with more, any of them may
/// be the missing one.
pub fn select_default_facts(
    module: &Mod,
    name_res: &NameRes,
    set: ExprId,
    attrpath: &[ExprId],
) -> Vec<NarrowBinding> {
    let (Some(subject), [key]) = (subject(module, name_res, set), attrpath) else {
        return vec![];
    };
    let Some(key) = static_key(module, *key) else {
        return vec![];
    };
    vec![subject.bind(NarrowPredicate::NotHasField(key))]
}

fn static_key(module: &Mod, key: ExprId) -> Option<SmolStr> {
    match &module[key] {
        Expr::Literal(Literal::String(key)) => Some(key.clone()),
        _ => None,
    }
}

/// All keys of `attrpath`, if each is static.
fn static_keys(module: &Mod, attrpath: &[ExprId]) -> Option<Vec<SmolStr>> {
    attrpath
        .iter()
        .map(|&key| static_key(module, key))
        .collect()
}

/// Check for the curried `builtins.hasAttr "field" x` call pattern.
///
/// In the AST this is:
///   Apply { fun: Apply { fun: hasAttr_ref, arg: string_literal }, arg: x }
/// where hasAttr_ref resolves to the `hasAttr` builtin.
fn try_hasattr_builtin_call(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    fun_expr: ExprId,
    arg_expr: ExprId,
) -> Option<NarrowInfo> {
    // fun_expr must itself be an Apply: `hasAttr "field"`
    let Expr::Apply {
        fun: hasattr_ref,
        arg: field_arg,
    } = &module[fun_expr]
    else {
        return None;
    };

    // The inner function must be the `hasAttr` builtin.
    if !is_builtin_call(module, name_res, binding_exprs, *hasattr_ref, "hasAttr") {
        return None;
    }

    // The first argument must be a string literal (the field name).
    let Expr::Literal(Literal::String(field_name)) = &module[*field_arg] else {
        return None;
    };

    let subject = subject(module, name_res, arg_expr)?;

    Some(NarrowInfo {
        then_branch: vec![subject.bind(NarrowPredicate::HasField(field_name.clone()))],
        else_branch: vec![subject.bind(NarrowPredicate::NotHasField(field_name.clone()))],
    })
}

/// Check if `fun_expr` is a Select chain whose **leaf** segment matches a
/// known type predicate name (e.g. `lib.types.isString x` → leaf "isString"),
/// and `arg_expr` is a path. Returns the leaf name and the path.
///
/// This is the fallback for `lib.*.is*` patterns that can't be traced to a
/// builtin — we rely on the naming convention instead. The bare-name and
/// `builtins.*` paths are already handled by `is_builtin_call`, so this only
/// fires for multi-segment Selects rooted on something other than `builtins`,
/// or a same-named alias of one (`inherit (lib) isString`).
fn try_select_chain_predicate(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    fun_expr: ExprId,
    arg_expr: ExprId,
) -> Option<(SmolStr, Subject)> {
    if origin(module, name_res, binding_exprs, fun_expr, 0) == Origin::Local {
        return None;
    }

    let leaf_name = select_leaf(module, fun_expr).or_else(|| {
        let Expr::Reference(alias) = &module[fun_expr] else {
            return None;
        };
        let Some(ResolveResult::Definition(name)) = name_res.get(fun_expr) else {
            return None;
        };
        let leaf = select_leaf(module, *binding_exprs.get(name)?)?;
        (leaf == *alias).then_some(leaf)
    })?;

    let subject = subject(module, name_res, arg_expr)?;
    Some((leaf_name, subject))
}

/// The last key of a static select without default: `isString` in
/// `lib.types.isString`.
fn select_leaf(module: &Mod, expr: ExprId) -> Option<SmolStr> {
    let Expr::Select {
        attrpath,
        default_expr: None,
        ..
    } = &module[expr]
    else {
        return None;
    };
    static_key(module, *attrpath.last()?)
}

/// Where a callee is defined, as far as this file can tell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Origin {
    /// Written in this file (a lambda or attrset literal): its name proves
    /// nothing about what it does.
    Local,
    /// A builtin, a `with` scope, a parameter or an import: trusted to be
    /// the nixpkgs function its name says.
    Foreign,
}

/// Follow references and `Select` roots to where `expr` is defined.
fn origin(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    expr: ExprId,
    depth: u8,
) -> Origin {
    if depth > MAX_ALIAS_TRACE_DEPTH {
        return Origin::Local;
    }

    match &module[expr] {
        Expr::Lambda { .. } | Expr::AttrSet { .. } => Origin::Local,
        Expr::Select { set, .. } => origin(module, name_res, binding_exprs, *set, depth + 1),
        Expr::Reference(_) => {
            let Some(ResolveResult::Definition(name)) = name_res.get(expr) else {
                return Origin::Foreign;
            };
            match binding_exprs.get(name) {
                Some(&value) => origin(module, name_res, binding_exprs, value, depth + 1),
                None => Origin::Foreign,
            }
        }
        _ => Origin::Foreign,
    }
}

/// Whether `name` carries a `type:` doc-comment annotation.
fn has_type_annotation(module: &Mod, name: NameId) -> bool {
    module
        .type_dec_map
        .docs_for_name(name)
        .is_some_and(|docs| docs.iter().any(|doc| doc.contains("type:")))
}

/// Whether `name` is one of the recognized narrowing predicates.
fn is_predicate_name(name: &str) -> bool {
    TYPE_PREDICATES.iter().any(|&(n, _)| n == name)
        || COMPOUND_PREDICATES.iter().any(|(n, ..)| *n == name)
}

/// Resolve the builtin name `expr` refers to, if any: a direct builtin
/// reference (`isNull`), a `builtins.<name>` access, or a same-named local
/// alias chain (`let isNull = builtins.isNull; in isNull x`). Mirrors
/// `is_builtin_expr`'s semantics — an alias only counts when its own name
/// matches the resolved builtin — but resolves the name in one walk instead
/// of one walk per candidate.
fn builtin_callee_name(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    expr: ExprId,
    depth: u8,
) -> Option<SmolStr> {
    if depth > MAX_ALIAS_TRACE_DEPTH {
        return None;
    }

    match &module[expr] {
        Expr::Reference(name) => match name_res.get(expr) {
            Some(ResolveResult::Builtin(b)) if *b == name => Some(SmolStr::from(*b)),
            Some(ResolveResult::Definition(name_id)) => {
                let &binding_expr = binding_exprs.get(name_id)?;
                let resolved =
                    builtin_callee_name(module, name_res, binding_exprs, binding_expr, depth + 1)?;
                // The alias must be named like the builtin it forwards to.
                (resolved == *name).then_some(resolved)
            }
            _ => None,
        },
        Expr::Select {
            set,
            attrpath,
            default_expr: None,
        } => {
            if attrpath.len() != 1 {
                return None;
            }
            let is_builtins_ref =
                matches!(name_res.get(*set), Some(ResolveResult::Builtin("builtins")));
            if !is_builtins_ref {
                return None;
            }
            match &module[attrpath[0]] {
                Expr::Literal(Literal::String(s)) => Some(s.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Check if `fun_expr` is a reference to a specific builtin function.
/// Handles three cases:
///   1. Direct builtin reference: `isNull x`
///   2. Qualified access: `builtins.isNull x`
///   3. Local alias: `let isNull = builtins.isNull; in ... isNull x`
///      (includes `inherit (builtins) isNull`)
fn is_builtin_call(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    fun_expr: ExprId,
    builtin_name: &str,
) -> bool {
    is_builtin_expr(module, name_res, binding_exprs, fun_expr, builtin_name, 0)
}

/// Recursive helper for `is_builtin_call`. The `depth` parameter prevents
/// infinite loops through pathological alias chains.
fn is_builtin_expr(
    module: &Mod,
    name_res: &NameRes,
    binding_exprs: &BindingExprs,
    expr: ExprId,
    builtin_name: &str,
    depth: u8,
) -> bool {
    if depth > MAX_ALIAS_TRACE_DEPTH {
        return false;
    }

    match &module[expr] {
        // Direct reference: `isNull x`
        Expr::Reference(name) if name == builtin_name => {
            match name_res.get(expr) {
                // Case 1: direct builtin reference
                Some(ResolveResult::Builtin(b)) if *b == builtin_name => true,
                // Case 3: local alias — trace through the definition
                Some(ResolveResult::Definition(name_id)) => {
                    if let Some(&binding_expr) = binding_exprs.get(name_id) {
                        is_builtin_expr(
                            module,
                            name_res,
                            binding_exprs,
                            binding_expr,
                            builtin_name,
                            depth + 1,
                        )
                    } else {
                        false
                    }
                }
                // `with builtins;` or `with lib;`
                Some(ResolveResult::WithExprs(innermost, outer)) => std::iter::once(innermost)
                    .chain(outer)
                    .any(|&with| match &module[with] {
                        Expr::With { env, .. } => {
                            builtins_holder(module, name_res, *env, builtin_name).is_some()
                        }
                        _ => false,
                    }),
                _ => false,
            }
        }
        // Case 2: qualified access: `builtins.isNull x`, `lib.attrsets.hasAttr`
        Expr::Select {
            set,
            attrpath,
            default_expr: None,
        } => {
            let Some(holder) = builtins_holder(module, name_res, *set, builtin_name) else {
                return false;
            };
            let names: Option<Vec<&str>> = attrpath
                .iter()
                .map(|&key| match &module[key] {
                    Expr::Literal(Literal::String(s)) => Some(s.as_str()),
                    _ => None,
                })
                .collect();
            let Some((last, modules)) = names.as_deref().and_then(<[&str]>::split_last) else {
                return false;
            };
            *last == builtin_name
                && match (holder, modules) {
                    (_, []) => true,
                    (Holder::Lib(module_names), [lib_module]) => module_names.contains(lib_module),
                    _ => false,
                }
        }
        _ => false,
    }
}

/// A set holding a builtin: `builtins`, or `lib` for the builtins it
/// re-exports (in these modules).
#[derive(Clone, Copy)]
enum Holder {
    Builtins,
    Lib(&'static [&'static str]),
}

/// The lib modules re-exporting a builtin used by narrowing, besides `lib`.
const LIB_REEXPORTS: &[(&str, &[&str])] = &[("hasAttr", &["attrsets"])];

fn builtins_holder(
    module: &Mod,
    name_res: &NameRes,
    set: ExprId,
    builtin_name: &str,
) -> Option<Holder> {
    if matches!(name_res.get(set), Some(ResolveResult::Builtin("builtins"))) {
        return Some(Holder::Builtins);
    }
    let Expr::Reference(name) = &module[set] else {
        return None;
    };
    if name != "lib" {
        return None;
    }
    LIB_REEXPORTS
        .iter()
        .find(|(builtin, _)| *builtin == builtin_name)
        .map(|&(_, modules)| Holder::Lib(modules))
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::find_if_condition;
    use indoc::indoc;

    /// Parse Nix source containing an if-then-else, run analyze_condition
    /// on the condition, and return (NarrowInfo, Module) for assertions.
    fn analyze(src: &str) -> (NarrowInfo, crate::Module) {
        let r = crate::run_syntax_pipeline(src);
        let cond = find_if_condition(&r.module);
        let info = analyze_condition(&r.module, &r.name_res, &r.module_indices.binding_expr, cond);
        (info, r.module)
    }

    /// Assert a single NarrowBinding matches the expected name text and predicate.
    #[track_caller]
    fn assert_binding(
        binding: &NarrowBinding,
        module: &crate::Module,
        name_text: &str,
        pred: &NarrowPredicate,
    ) {
        assert_eq!(
            module[binding.name].text, name_text,
            "wrong variable narrowed"
        );
        assert_eq!(&binding.predicate, pred, "wrong predicate for {name_text}");
    }

    /// The syntax recognized nothing: the only narrowing left is whatever
    /// the callee's type says, one `ByCallee` per branch.
    fn defers_to_callee_type(info: &NarrowInfo) -> bool {
        let outcome_of = |bindings: &[NarrowBinding]| match bindings {
            [NarrowBinding {
                predicate: NarrowPredicate::ByCallee { outcome, .. },
                ..
            }] => Some(*outcome),
            _ => None,
        };

        outcome_of(&info.then_branch) == Some(CallOutcome::Holds)
            && outcome_of(&info.else_branch) == Some(CallOutcome::Fails)
    }

    // ==================================================================
    // Group 1: Null equality (singleton — both branches narrow)
    // ==================================================================

    #[test]
    fn eq_null_narrows_both_branches() {
        let (info, module) = analyze("x: if x == null then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn null_eq_reversed() {
        let (info, module) = analyze("x: if null == x then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn neq_null() {
        let (info, module) = analyze("x: if x != null then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 2: Non-singleton literal equality (then-branch only)
    // ==================================================================

    #[test]
    fn eq_int_literal() {
        let (info, module) = analyze("x: if x == 42 then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Int),
        );
        assert!(
            info.else_branch.is_empty(),
            "int is not a singleton — else should not narrow"
        );
    }

    /// A string literal is a singleton: both branches narrow.
    #[test]
    fn eq_string_literal() {
        let (info, module) = analyze(r#"x: if x == "hello" then x else x"#);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsStrLit("hello".into()),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotStrLit("hello".into()),
        );
    }

    #[test]
    fn eq_bool_literal() {
        let (info, module) = analyze("x: if x == true then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Bool),
        );
        assert!(info.else_branch.is_empty());
    }

    #[test]
    fn eq_float_literal() {
        let (info, module) = analyze("x: if x == 1.0 then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Float),
        );
        assert!(info.else_branch.is_empty());
    }

    // ==================================================================
    // Group 3: HasAttr operator
    // ==================================================================

    #[test]
    fn hasattr_narrows_both() {
        let (info, module) = analyze("x: if x ? name then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::HasField("name".into()),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::NotHasField("name".into()),
        );
    }

    #[test]
    fn hasattr_dynamic_key_proves_attrset() {
        // The key is unknown, but only an attrset has any key.
        let (info, module) = analyze(r#"x: y: if x ? ${y} then x else x"#);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsAttrSet,
        );
        assert!(info.else_branch.is_empty());
    }

    #[test]
    fn hasattr_multi_key_narrows_each_prefix() {
        let (info, module) = analyze("x: if x ? a.b then x else x");
        let then: Vec<_> = info
            .then_branch
            .iter()
            .map(|b| (&b.path, &b.predicate))
            .collect();
        assert_eq!(
            then,
            [
                (&vec![], &NarrowPredicate::HasField("a".into())),
                (&vec!["a".into()], &NarrowPredicate::HasField("b".into())),
            ]
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::NotField("a".into(), Box::new(NarrowPredicate::HasField("b".into()))),
        );
    }

    #[test]
    fn field_test_narrows_path() {
        let (info, module) = analyze("x: if builtins.isString x.a.b then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::String),
        );
        assert_eq!(info.then_branch[0].path, ["a", "b"]);
    }

    #[test]
    fn string_tag_narrows_parent() {
        let (info, _) = analyze(r#"x: if x.type == "a" then x else x"#);
        let lit = || Box::new(NarrowPredicate::IsStrLit("a".into()));
        assert_eq!(
            info.then_branch[1].predicate,
            NarrowPredicate::Field("type".into(), lit())
        );
        assert_eq!(
            info.else_branch[1].predicate,
            NarrowPredicate::NotField("type".into(), lit())
        );
        assert!(info.then_branch[1].path.is_empty());
    }

    #[test]
    fn defaulted_select_compared_to_its_default() {
        // `x.t or "m" == "m"` is false only if `x.t` exists and isn't "m".
        let (info, _) = analyze(r#"x: if x.t or "m" == "m" then x else x"#);
        assert!(info.then_branch.is_empty());
        let preds: Vec<_> = info.else_branch.iter().map(|b| &b.predicate).collect();
        assert!(preds.contains(&&NarrowPredicate::IsNotStrLit("m".into())));
        assert!(preds.contains(&&NarrowPredicate::HasField("t".into())));
    }

    #[test]
    fn let_bound_condition_is_analyzed() {
        let (info, module) = analyze("x: let ok = x != null; in if ok then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn or_throw_keeps_then_facts() {
        let (info, module) = analyze(r#"x: if x != null || throw "no" then x else x"#);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn implication_fails_where_lhs_holds() {
        let (info, module) = analyze("x: if x != null -> x.a == 1 then x else x");
        assert!(info.then_branch.is_empty());
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 4: Negation
    // ==================================================================

    #[test]
    fn negation_flips_branches() {
        let (info, module) = analyze("x: if !(x == null) then x else x");
        // Negation swaps then/else: then gets IsNotType, else gets IsType.
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn nested_negation_double_flip() {
        // Double negation should be equivalent to no negation.
        let (info, module) = analyze("x: if !!(x == null) then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 5: Logical AND
    // ==================================================================

    #[test]
    fn and_combines_then_branches() {
        let (info, module) = analyze("x: if x != null && x ? name then x else x");
        assert_eq!(
            info.then_branch.len(),
            2,
            "AND should concatenate both then-branches"
        );
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
        assert_binding(
            &info.then_branch[1],
            &module,
            "x",
            &NarrowPredicate::HasField("name".into()),
        );
        // Either guard failed.
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::Either(
                Box::new(NarrowPredicate::IsType(PrimitiveTy::Null)),
                Box::new(NarrowPredicate::NotHasField("name".into())),
            ),
        );
    }

    #[test]
    fn and_with_unrecognized_drops_gracefully() {
        // One recognized + one unrecognized: only the recognized one appears.
        let (info, module) = analyze("x: y: if x != null && y > 0 then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 6: Logical OR
    // ==================================================================

    #[test]
    fn or_combines_else_branches() {
        // Both conditions produce else-branch narrowing only for null (singleton).
        let (info, module) = analyze("x: y: if x == null || y == null then x else x");
        assert!(
            info.then_branch.is_empty(),
            "OR can't determine which guard holds"
        );
        assert_eq!(
            info.else_branch.len(),
            2,
            "OR should concatenate both else-branches"
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
        assert_binding(
            &info.else_branch[1],
            &module,
            "y",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 7: Type predicate builtins (builtins.is*)
    // ==================================================================

    #[test]
    fn is_null_builtin() {
        let (info, module) = analyze("x: if builtins.isNull x then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn is_string_builtin() {
        let (info, module) = analyze("x: if builtins.isString x then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::String),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::String),
        );
    }

    #[test]
    fn is_int_builtin() {
        let (info, module) = analyze("x: if builtins.isInt x then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Int),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Int),
        );
    }

    #[test]
    fn is_float_builtin() {
        let (info, module) = analyze("x: if builtins.isFloat x then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Float),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Float),
        );
    }

    #[test]
    fn is_bool_builtin() {
        let (info, module) = analyze("x: if builtins.isBool x then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Bool),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Bool),
        );
    }

    #[test]
    fn is_path_builtin() {
        let (info, module) = analyze("x: if builtins.isPath x then x else x");
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Path),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Path),
        );
    }

    // ==================================================================
    // Group 8: Compound type predicates
    // ==================================================================

    #[track_caller]
    fn assert_compound(src: &str, holds: NarrowPredicate, fails: NarrowPredicate) {
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(&info.then_branch[0], &module, "x", &holds);
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(&info.else_branch[0], &module, "x", &fails);
    }

    #[test]
    fn is_attrs_both_branches() {
        assert_compound(
            "x: if builtins.isAttrs x then x else x",
            NarrowPredicate::IsAttrSet,
            NarrowPredicate::IsNotAttrSet,
        );
    }

    #[test]
    fn is_list_both_branches() {
        assert_compound(
            "x: if builtins.isList x then x else x",
            NarrowPredicate::IsList,
            NarrowPredicate::IsNotList,
        );
    }

    #[test]
    fn is_function_both_branches() {
        assert_compound(
            "x: if builtins.isFunction x then x else x",
            NarrowPredicate::IsFunction,
            NarrowPredicate::IsNotFunction,
        );
    }

    // ==================================================================
    // Group 9: Bare predicate names (resolve as builtins)
    // ==================================================================

    #[test]
    fn bare_is_null() {
        let (info, module) = analyze("x: if isNull x then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    // ==================================================================
    // Group 10: Aliased builtins (traces through binding_exprs)
    // ==================================================================

    #[test]
    fn aliased_builtin_traces_through() {
        // Alias tracing only works when the alias has the same name as the
        // builtin (e.g. `inherit (builtins) isNull` or `let isNull = ...`).
        let src = indoc! {"
            let isNull = builtins.isNull;
            in x: if isNull x then x else x
        "};
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn renamed_alias_no_narrowing() {
        // Renamed aliases don't match — the reference name must equal the builtin name.
        let src = indoc! {"
            let myIsNull = builtins.isNull;
            in x: if myIsNull x then x else x
        "};
        let (info, _module) = analyze(src);
        assert!(defers_to_callee_type(&info), "renamed alias: {info:?}");
    }

    // ==================================================================
    // Group 11: Select chain predicates (fallback via leaf name)
    // ==================================================================

    #[test]
    fn select_chain_predicate() {
        let (info, module) = analyze("x: lib: if lib.isString x then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::String),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::String),
        );
    }

    #[test]
    fn deep_select_chain() {
        let (info, module) = analyze("x: lib: if lib.types.isString x then x else x");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::String),
        );
    }

    /// A user-defined `isString` decides nothing by its name: defer to its
    /// type.
    #[test]
    fn local_select_chain_predicate_defers_to_type() {
        let src = "x: let preds = { isString = v: true; }; in if preds.isString x then x else x";
        let (info, _) = analyze(src);
        assert!(defers_to_callee_type(&info), "got {info:?}");
    }

    #[test]
    fn shadowed_builtins_predicate_defers_to_type() {
        let src =
            "x: let builtins = { isString = v: true; }; in if builtins.isString x then x else x";
        let (info, _) = analyze(src);
        assert!(defers_to_callee_type(&info), "got {info:?}");
    }

    // ==================================================================
    // Group 12: builtins.hasAttr curried call
    // ==================================================================

    #[test]
    fn hasattr_builtin_curried() {
        let src = r#"x: if builtins.hasAttr "name" x then x else x"#;
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::HasField("name".into()),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::NotHasField("name".into()),
        );
    }

    /// lib re-exports `hasAttr`: `lib.hasAttr`, `lib.attrsets.hasAttr`,
    /// `inherit (lib) hasAttr` and `with lib;`.
    #[test]
    fn hasattr_through_lib() {
        for src in [
            r#"lib: x: if lib.hasAttr "name" x then x else x"#,
            r#"lib: x: if lib.attrsets.hasAttr "name" x then x else x"#,
            r#"lib: x: let inherit (lib) hasAttr; in if hasAttr "name" x then x else x"#,
            r#"lib: x: with lib; if hasAttr "name" x then x else x"#,
        ] {
            let (info, module) = analyze(src);
            assert_eq!(info.then_branch.len(), 1, "{src}");
            assert_binding(
                &info.then_branch[0],
                &module,
                "x",
                &NarrowPredicate::HasField("name".into()),
            );
        }
    }

    /// Another set's `hasAttr` is not the builtin.
    #[test]
    fn hasattr_of_other_set_ignored() {
        let (info, _) = analyze(r#"my: x: if my.hasAttr "name" x then x else x"#);
        assert!(
            !info
                .then_branch
                .iter()
                .any(|b| matches!(b.predicate, NarrowPredicate::HasField(_))),
            "{:?}",
            info.then_branch
        );
    }

    /// A name from `with cfg.ui;` is the field path `cfg.ui.name`.
    #[test]
    fn with_name_is_env_field() {
        let (info, module) = analyze("cfg: with cfg.ui; if tab != null then tab else 1");
        assert_eq!(info.then_branch.len(), 1);
        let binding = &info.then_branch[0];
        assert_eq!(binding.path, ["ui", "tab"]);
        assert_binding(
            binding,
            &module,
            "cfg",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    /// Under nested `with`s the env supplying a name isn't known statically.
    #[test]
    fn nested_with_name_ignored() {
        let (info, _) = analyze("a: b: with a; with b; if tab != null then tab else 1");
        assert!(info.then_branch.is_empty(), "{:?}", info.then_branch);
    }

    // ==================================================================
    // Group 13: Unrecognized conditions (negative cases)
    // ==================================================================

    #[test]
    fn unrecognized_condition_empty() {
        let (info, _module) = analyze("x: y: if x > y then x else x");
        assert!(info.then_branch.is_empty());
        assert!(info.else_branch.is_empty());
    }

    // ==================================================================
    // detect_conditional_fn tests
    // ==================================================================

    /// Find the expression to pass to detect_conditional_fn.
    /// Navigates through Lambda wrappers to find the inner expression.
    fn detect_fn(src: &str) -> Option<ConditionalFn> {
        let r = crate::run_syntax_pipeline(src);
        // Navigate through Lambda wrappers to get the body expression.
        let mut expr_id = r.module.entry_expr;
        while let Expr::Lambda { body, .. } = &r.module[expr_id] {
            expr_id = *body;
        }
        detect_conditional_fn(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            expr_id,
        )
    }

    #[test]
    fn detect_optionals() {
        assert_eq!(
            detect_fn("lib: lib.lists.optionals"),
            Some(ConditionalFn::Optionals)
        );
    }

    #[test]
    fn detect_select_chain_optional_string() {
        let result = detect_fn("lib: lib.optionalString");
        assert_eq!(result, Some(ConditionalFn::OptionalString));
    }

    #[test]
    fn detect_select_chain_optional_attrs() {
        let result = detect_fn("lib: lib.optionalAttrs");
        assert_eq!(result, Some(ConditionalFn::OptionalAttrs));
    }

    #[test]
    fn detect_bare_ref_mk_if() {
        let result = detect_fn("mkIf");
        assert_eq!(result, Some(ConditionalFn::MkIf));
    }

    #[test]
    fn detect_deep_select() {
        let result = detect_fn("lib: lib.strings.optionalString");
        assert_eq!(result, Some(ConditionalFn::OptionalString));
    }

    #[test]
    fn detect_unknown_select_none() {
        let result = detect_fn("lib: lib.someOther");
        assert_eq!(result, None);
    }

    // ==================================================================
    // detect_conditional_apply_narrowing tests
    // ==================================================================

    /// Parse Nix source with a curried conditional call (`f cond body`)
    /// and run detect_conditional_apply_narrowing on the inner Apply.
    ///
    /// In curried `f cond body`, the AST is `Apply(Apply(f, cond), body)`.
    /// The function finds the inner `Apply(f, cond)` — the fun_expr of the
    /// outer Apply — which is what `detect_conditional_apply_narrowing` expects.
    fn detect_apply_narrowing(src: &str) -> (Option<NarrowInfo>, crate::Module) {
        let r = crate::run_syntax_pipeline(src);

        // Find the inner Apply of the curried call: the Apply whose fun is
        // also an Apply (outer), then take the outer's fun field (inner).
        let inner_apply = r
            .module
            .exprs()
            .find_map(|(_, e)| match e {
                Expr::Apply { fun, .. } if matches!(&r.module[*fun], Expr::Apply { .. }) => {
                    Some(*fun)
                }
                _ => None,
            })
            .expect("should find curried Apply(Apply(f, cond), body)");

        let info = detect_conditional_apply_narrowing(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            inner_apply,
        );
        (info, r.module)
    }

    #[test]
    fn conditional_apply_optional_string() {
        let src = r#"x: lib: lib.optionalString (x != null) x.name"#;
        let (info, module) = detect_apply_narrowing(src);
        let info = info.expect("should detect conditional narrowing");
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn conditional_apply_no_narrowing_returns_none() {
        let (result, _) = detect_apply_narrowing(r#"lib: lib.optionalString true "hello""#);
        assert!(
            result.is_none(),
            "should return None when condition produces no narrowing"
        );
    }

    #[test]
    fn conditional_apply_local_fn_none() {
        let src = "let optionalString = c: s: s; in x: optionalString (x != null) x";
        let (result, _) = detect_apply_narrowing(src);
        assert!(result.is_none(), "local optionalString must not narrow");
    }

    #[test]
    fn conditional_apply_local_attrset_fn_none() {
        let src = "let lib = { mkIf = c: v: v; }; in x: lib.mkIf (x != null) x";
        let (result, _) = detect_apply_narrowing(src);
        assert!(result.is_none(), "local lib.mkIf must not narrow");
    }

    #[test]
    fn conditional_apply_inherited_from_param() {
        let src = "lib: let inherit (lib) optionalString; in x: optionalString (x != null) x";
        let (result, _) = detect_apply_narrowing(src);
        assert!(
            result.is_some(),
            "optionalString inherited from lib should narrow"
        );
    }

    // ==================================================================
    // Group 14: User-defined predicates (inlined from local lambdas)
    // ==================================================================

    #[test]
    fn user_predicate_inlines_then_branch() {
        let src = indoc! {"
            let isCommand = v: builtins.isAttrs v && v ? _nargs;
            in node: if isCommand node then node else node
        "};
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 2);
        assert_binding(
            &info.then_branch[0],
            &module,
            "node",
            &NarrowPredicate::IsAttrSet,
        );
        assert_binding(
            &info.then_branch[1],
            &module,
            "node",
            &NarrowPredicate::HasField("_nargs".into()),
        );
        assert_binding(
            &info.else_branch[0],
            &module,
            "node",
            &NarrowPredicate::Either(
                Box::new(NarrowPredicate::IsNotAttrSet),
                Box::new(NarrowPredicate::NotHasField("_nargs".into())),
            ),
        );
    }

    #[test]
    fn user_predicate_inlines_else_branch() {
        let src = indoc! {"
            let notNull = v: v != null;
            in x: if notNull x then x else x
        "};
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsNotType(PrimitiveTy::Null),
        );
        assert_eq!(info.else_branch.len(), 1);
        assert_binding(
            &info.else_branch[0],
            &module,
            "x",
            &NarrowPredicate::IsType(PrimitiveTy::Null),
        );
    }

    #[test]
    fn user_predicate_nested() {
        let src = indoc! {"
            let
              isCmd = v: v ? a;
              isNode = v: isCmd v;
            in x: if isNode x then x else x
        "};
        let (info, module) = analyze(src);
        assert_eq!(info.then_branch.len(), 1);
        assert_binding(
            &info.then_branch[0],
            &module,
            "x",
            &NarrowPredicate::HasField("a".into()),
        );
    }

    #[test]
    fn user_predicate_recursive_terminates() {
        let (info, _) = analyze("let p = v: p v; in x: if p x then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
    }

    /// Narrowings on names other than the predicate's param are dropped.
    #[test]
    fn user_predicate_drops_captured_names() {
        let (info, _) = analyze("y: let p = v: y == null; in x: if p x then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
    }

    #[test]
    fn user_predicate_pattern_param_no_narrowing() {
        let (info, _) = analyze("let p = { a }: a == null; in x: if p x then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
    }

    // ==================================================================
    // Group 15: Unknown callees defer to the callee's type
    // ==================================================================

    #[test]
    fn unknown_callee_defers_to_its_type() {
        let (info, module) = analyze("isCommand: x: if isCommand x then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
        assert_eq!(module[info.then_branch[0].name].text, "x");

        let NarrowPredicate::ByCallee { fun, .. } = info.then_branch[0].predicate else {
            unreachable!("checked by defers_to_callee_type");
        };
        assert!(matches!(&module[fun], Expr::Reference(name) if name == "isCommand"));
    }

    #[test]
    fn select_callee_defers_to_its_type() {
        let (info, _) = analyze("nargs: x: if nargs.isCommand x then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
    }

    #[test]
    fn negated_unknown_callee_swaps_outcomes() {
        let (info, _) = analyze("isCommand: x: if !(isCommand x) then x else x");
        let flipped = NarrowInfo {
            then_branch: info.else_branch,
            else_branch: info.then_branch,
        };
        assert!(defers_to_callee_type(&flipped), "{flipped:?}");
    }

    /// A field path is narrowed like a name.
    #[test]
    fn unknown_callee_on_field_defers_to_its_type() {
        let (info, _) = analyze("isCommand: x: if isCommand x.y then x else x");
        assert!(defers_to_callee_type(&info), "{info:?}");
        assert_eq!(info.then_branch[0].path, ["y"]);
    }

    /// Only a path can be narrowed.
    #[test]
    fn unknown_callee_on_non_path_arg_is_ignored() {
        let (info, _) = analyze("isCommand: x: if isCommand (x 1) then x else x");
        assert!(info.then_branch.is_empty() && info.else_branch.is_empty());
    }

    /// A callee inside an inlined predicate body is kept, pointing into the
    /// body: `isNode x` narrows by whatever `isCmd`'s type says.
    #[test]
    fn callee_inside_inlined_predicate_is_kept() {
        let src = indoc! {"
            isCmd:
            let isNode = v: isCmd v;
            in x: if isNode x then x else x
        "};
        let (info, module) = analyze(src);
        assert!(defers_to_callee_type(&info), "{info:?}");

        let NarrowPredicate::ByCallee { fun, .. } = info.then_branch[0].predicate else {
            unreachable!("checked by defers_to_callee_type");
        };
        assert!(matches!(&module[fun], Expr::Reference(name) if name == "isCmd"));
    }

    // ==================================================================
    // Group 16: predicate_shape
    // ==================================================================

    /// Shape of the body of the root lambda `v: body`, as a test on `v`.
    fn shape(src: &str) -> Option<PredShape> {
        let r = crate::run_syntax_pipeline(src);
        let Expr::Lambda {
            param: Some(param),
            body,
            ..
        } = &r.module[r.module.entry_expr]
        else {
            panic!("expected `v: body`");
        };

        predicate_shape(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            *body,
            *param,
        )
    }

    fn test(predicate: NarrowPredicate) -> PredShape {
        PredShape::Test(predicate)
    }

    fn not(shape: PredShape) -> PredShape {
        PredShape::Not(Box::new(shape))
    }

    const IS_NULL: NarrowPredicate = NarrowPredicate::IsType(PrimitiveTy::Null);
    const IS_STRING: NarrowPredicate = NarrowPredicate::IsType(PrimitiveTy::String);

    #[test]
    fn shape_of_builtin_tests() {
        assert_eq!(shape("v: builtins.isString v"), Some(test(IS_STRING)));
        assert_eq!(
            shape("v: builtins.isAttrs v"),
            Some(test(NarrowPredicate::IsAttrSet))
        );
        assert_eq!(
            shape("v: v ? name"),
            Some(test(NarrowPredicate::HasField("name".into())))
        );
        assert_eq!(
            shape(r#"v: builtins.hasAttr "name" v"#),
            Some(test(NarrowPredicate::HasField("name".into())))
        );
    }

    #[test]
    fn shape_of_null_comparisons() {
        assert_eq!(shape("v: v == null"), Some(test(IS_NULL)));
        assert_eq!(shape("v: v != null"), Some(not(test(IS_NULL))));
        assert_eq!(shape("v: !(v == null)"), Some(not(test(IS_NULL))));
    }

    #[test]
    fn shape_of_connectives() {
        let has_nargs = test(NarrowPredicate::HasField("_nargs".into()));
        assert_eq!(
            shape("v: builtins.isAttrs v && v ? _nargs"),
            Some(PredShape::And(
                Box::new(test(NarrowPredicate::IsAttrSet)),
                Box::new(has_nargs)
            ))
        );
        assert_eq!(
            shape("v: builtins.isString v || v == null"),
            Some(PredShape::Or(
                Box::new(test(IS_STRING)),
                Box::new(test(IS_NULL))
            ))
        );
    }

    #[test]
    fn shape_of_unknown_callee() {
        assert!(matches!(
            shape("v: isCommand v"),
            Some(PredShape::Callee(_))
        ));
    }

    /// A local predicate is a `Callee`, not inlined: only its type knows
    /// whether its body was exact.
    #[test]
    fn shape_does_not_inline_local_predicates() {
        let r = crate::run_syntax_pipeline("let p = v: v ? a; in w: p w");
        let (param, body) = r
            .module
            .exprs()
            .find_map(|(_, e)| match e {
                Expr::Lambda {
                    param: Some(param),
                    body,
                    ..
                } if r.module[*param].text == "w" => Some((*param, *body)),
                _ => None,
            })
            .expect("lambda `w: …`");

        let shape = predicate_shape(
            &r.module,
            &r.name_res,
            &r.module_indices.binding_expr,
            body,
            param,
        );
        assert!(matches!(shape, Some(PredShape::Callee(_))), "{shape:?}");
    }

    #[test]
    fn inexact_bodies_have_no_shape() {
        // Unrecognized conjunct.
        assert_eq!(
            shape("v: builtins.isString v && builtins.stringLength v > 3"),
            None
        );
        // Non-singleton comparison: `v == 1` false does not rule out int.
        assert_eq!(shape("v: v == 1"), None);
        // Not a condition at all.
        assert_eq!(shape("v: v"), None);
    }

    #[test]
    fn tests_on_other_names_have_no_shape() {
        assert_eq!(shape("v: y: v == null"), None);
        assert_eq!(shape("v: isCommand other"), None);
        assert_eq!(shape("v: builtins.isString other"), None);
    }
}
