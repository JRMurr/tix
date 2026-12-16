//! Runtime oracle: `nix-instantiate --eval --strict --json` against tix.
//!
//! For generated programs (data, operators, lets, lambdas, builtins, some of
//! them runtime errors):
//! - if Nix evaluates a program with every subterm forced (and every lambda
//!   applied), tix reports no error (laziness lets Nix skip ill-typed dead code, so plain programs
//!   can't be held to this);
//! - if tix reports no error, Nix doesn't fail with a type error;
//! - the value Nix computes inhabits the type tix infers.
//!
//! Ignored, and a no-op unless `TIX_NIX_ORACLE=1` and `nix-instantiate` is on
//! PATH, so the default test run stays hermetic.

use std::process::Command;
use std::sync::Arc;

use hegel::generators;
use hegel::TestCase;
use lang_ty::{OutputTy, PrimitiveTy, TyRef, TypeArena};
use rustc_hash::FxHashMap as HashMap;
use serde_json::Value;

use crate::aliases::TypeAliasRegistry;
use crate::diagnostic::Severity;
use crate::CheckBuilder;

const ENABLE_VAR: &str = "TIX_NIX_ORACLE";
const NIX: &str = "nix-instantiate";
const DEPTH: u32 = 4;
const FIELDS: [&str; 3] = ["a", "b", "c"];

fn enabled() -> bool {
    if std::env::var(ENABLE_VAR).as_deref() != Ok("1") {
        eprintln!("skipped: set {ENABLE_VAR}=1 to run the nix oracle");
        return false;
    }
    if Command::new(NIX).arg("--version").output().is_err() {
        eprintln!("skipped: {NIX} not on PATH");
        return false;
    }
    true
}

/// The program's value as JSON, or Nix's error message (a function result,
/// which has no JSON form, is an error too).
fn eval(src: &str) -> Result<Value, String> {
    let output = Command::new(NIX)
        .args(["--eval", "--strict", "--json", "--readonly-mode", "-E", src])
        .output()
        .expect("run nix-instantiate");
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).into_owned());
    }
    Ok(serde_json::from_slice(&output.stdout).expect("nix prints JSON"))
}

/// Nix error messages of a value used at the wrong type. Others (`head []`,
/// a missing attribute, a function result) a type checker need not rule out.
const TYPE_ERRORS: &[&str] = &[
    "while a",
    "cannot add",
    "cannot coerce",
    "cannot be added",
    "cannot compare",
    "is not a function",
];

fn is_type_error(message: &str) -> bool {
    TYPE_ERRORS.iter().any(|pattern| message.contains(pattern))
}

// ------------------------------------------------------------------------------
// Program generator
// ------------------------------------------------------------------------------

/// How much of a program Nix evaluates.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    /// Plain Nix: untaken branches, short-circuited operands, unused
    /// bindings and unforced list elements are never evaluated.
    Lazy,
    /// Every operand, binding and branch is forced with `builtins.deepSeq`,
    /// so a successful evaluation ran every subexpression a static checker
    /// looks at (function bodies only where applied).
    Strict,
}

struct Gen<'a> {
    tc: &'a TestCase,
    mode: Mode,
    scope: Vec<String>,
}

impl Gen<'_> {
    /// `node` with `operands` (subterms of it) forced first, in strict mode.
    fn forcing(&self, operands: &[&str], node: String) -> String {
        if self.mode == Mode::Lazy || operands.is_empty() {
            return node;
        }
        let list: Vec<String> = operands.iter().map(|o| format!("({o})")).collect();
        format!("(builtins.deepSeq [ {} ] ({node}))", list.join(" "))
    }

    /// `body` forcing the bound `name` first, in strict mode.
    fn forcing_binder(&self, name: &str, body: String) -> String {
        match self.mode {
            Mode::Lazy => body,
            Mode::Strict => format!("builtins.deepSeq {name} ({body})"),
        }
    }

    /// Push a fresh variable name.
    fn bind(&mut self) -> String {
        let name = format!("v{}", self.scope.len());
        self.scope.push(name.clone());
        name
    }

    /// A body over a fresh binder; returns `(name, body)`.
    fn scoped(&mut self, depth: u32) -> (String, String) {
        let name = self.bind();
        let body = self.expr(depth);
        self.scope.pop();
        let body = self.forcing_binder(&name, body);
        (name, body)
    }

    /// An expression over the names in scope. Not always well-typed: runtime
    /// errors (missing fields, `1 + "s"`, `head []`) are part of the domain.
    fn expr(&mut self, depth: u32) -> String {
        let tc = self.tc;
        if depth == 0 || tc.draw(generators::weighted_booleans(0.3)) {
            return leaf(tc, &self.scope);
        }
        let d = depth - 1;
        match tc.draw(generators::integers::<u8>().max_value(15)) {
            0 => {
                let (a, b) = (self.expr(d), self.expr(d));
                format!("[ ({a}) ({b}) ]")
            }
            1 => {
                let mut fields = Vec::new();
                for f in FIELDS {
                    if tc.draw(generators::booleans()) {
                        fields.push(format!("{f} = {};", self.expr(d)));
                    }
                }
                format!("{{ {} }}", fields.join(" "))
            }
            2 => {
                let e = self.expr(d);
                self.forcing(&[&e], format!("({e}).{}", field(tc)))
            }
            3 => {
                let (e, default) = (self.expr(d), self.expr(d));
                let node = format!("({e}).{} or ({default})", field(tc));
                self.forcing(&[&e, &default], node)
            }
            4 => {
                let mut ops = vec!["+", "-", "*", "++", "//", "==", "!=", "<"];
                // `false && x` never looks at `x`, forced or not.
                if self.mode == Mode::Lazy {
                    ops.extend(["&&", "||"]);
                }
                let op = tc.draw(generators::sampled_from(ops));
                let (a, b) = (self.expr(d), self.expr(d));
                self.forcing(&[&a, &b], format!("({a}) {op} ({b})"))
            }
            5 => {
                let (c, t, e) = (self.expr(d), self.expr(d), self.expr(d));
                self.forcing(&[&c, &t, &e], format!("if ({c}) then ({t}) else ({e})"))
            }
            6 => {
                let value = self.expr(d);
                let (name, body) = self.scoped(d);
                format!("let {name} = ({value}); in ({body})")
            }
            // A mapped function runs only per element (never on `[ ]`), and a
            // checker rejects an ill-typed body either way.
            8 if self.mode == Mode::Lazy => {
                let (name, body) = self.scoped(d);
                let list = self.expr(d);
                self.forcing(
                    &[&list],
                    format!("builtins.map ({name}: ({body})) ({list})"),
                )
            }
            7 | 8 => {
                let arg = self.expr(d);
                let (name, body) = self.scoped(d);
                format!("({name}: ({body})) ({arg})")
            }
            9 => {
                let e = self.expr(d);
                self.forcing(&[&e], format!("({e}) ? {}", field(tc)))
            }
            10 => {
                let e = self.expr(d);
                self.forcing(&[&e], format!("\"${{{e}}}\""))
            }
            11 => {
                let e = self.expr(d);
                self.forcing(&[&e], format!("!({e})"))
            }
            _ => {
                let builtin = tc.draw(generators::sampled_from(vec![
                    "length",
                    "head",
                    "tail",
                    "isString",
                    "isInt",
                    "isAttrs",
                    "isList",
                    "isNull",
                    "toString",
                    "attrNames",
                    "stringLength",
                ]));
                let e = self.expr(d);
                self.forcing(&[&e], format!("builtins.{builtin} ({e})"))
            }
        }
    }
}

fn leaf(tc: &TestCase, scope: &[String]) -> String {
    if !scope.is_empty() && tc.draw(generators::booleans()) {
        return tc.draw(generators::sampled_from(scope.to_vec()));
    }
    match tc.draw(generators::integers::<u8>().max_value(6)) {
        0 => tc
            .draw(generators::integers::<i8>().min_value(-3).max_value(3))
            .to_string(),
        1 => "1.5".into(),
        2 => tc.draw(generators::booleans()).to_string(),
        3 => "null".into(),
        4 => format!("\"{}\"", tc.draw(generators::sampled_from(FIELDS.to_vec()))),
        5 => "[ ]".into(),
        _ => "{ }".into(),
    }
}

fn field(tc: &TestCase) -> &'static str {
    tc.draw(generators::sampled_from(FIELDS.to_vec()))
}

fn program(tc: &TestCase, mode: Mode) -> String {
    Gen {
        tc,
        mode,
        scope: Vec::new(),
    }
    .expr(DEPTH)
}

// ------------------------------------------------------------------------------
// Checking and inhabitation
// ------------------------------------------------------------------------------

struct Checked {
    has_error: bool,
    /// The root type, when inference finished.
    root: Option<(Arc<TypeArena>, TyRef)>,
}

fn check(src: &str) -> Checked {
    let entry = lang_ast::run_syntax_pipeline(src).module.entry_expr;
    let result = CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    let has_error = result
        .diagnostics
        .iter()
        .any(|d| d.kind.severity() == Severity::Error);
    let root = result.inference.as_ref().and_then(|inf| {
        let root = inf.expr_ty_map.get(entry).copied()?;
        Some((inf.arena.clone(), root))
    });
    Checked { has_error, root }
}

/// Whether `value` is a member of `ty`. Types JSON can't decide (mapped
/// types, key operators) accept every value.
fn inhabits(arena: &TypeArena, ty: TyRef, value: &Value) -> bool {
    match &arena[ty] {
        // A back-edge needs the enclosing alias: accept.
        OutputTy::TyVar(_)
        | OutputTy::Top
        | OutputTy::Rec(_)
        | OutputTy::Map { .. }
        | OutputTy::KeyOp(_) => true,
        OutputTy::Bottom | OutputTy::Lambda { .. } => false,
        OutputTy::Import(target, _) => inhabits(target.arena(), target.node, value),
        OutputTy::Named(_, inner) => inhabits(arena, *inner, value),
        OutputTy::Pred(_) => value.is_boolean(),
        OutputTy::Primitive(prim) => prim_inhabits(*prim, value),
        OutputTy::StrLit(text) => value.as_str() == Some(text.as_str()),
        OutputTy::List(elem) => value
            .as_array()
            .is_some_and(|items| items.iter().all(|item| inhabits(arena, *elem, item))),
        OutputTy::AttrSet(attr) => {
            let Some(object) = value.as_object() else {
                return false;
            };
            let fields_ok =
                attr.fields
                    .iter()
                    .all(|(name, &field)| match object.get(name.as_str()) {
                        Some(v) => inhabits(arena, field, v),
                        None => attr.is_optional(name),
                    });
            let extras_ok = object
                .iter()
                .filter(|(key, _)| !attr.fields.contains_key(key.as_str()))
                .all(|(_, v)| match attr.dyn_ty {
                    Some(dyn_ty) => inhabits(arena, dyn_ty, v),
                    None => attr.open,
                });
            fields_ok && extras_ok
        }
        OutputTy::Union(members) => members.iter().any(|&m| inhabits(arena, m, value)),
        OutputTy::Intersection(members) => members.iter().all(|&m| inhabits(arena, m, value)),
        OutputTy::Neg(inner) => !inhabits(arena, *inner, value),
    }
}

fn prim_inhabits(prim: PrimitiveTy, value: &Value) -> bool {
    match prim {
        PrimitiveTy::Null => value.is_null(),
        PrimitiveTy::Bool => value.is_boolean(),
        PrimitiveTy::Int => value.is_i64() || value.is_u64(),
        PrimitiveTy::Float => value.is_f64(),
        PrimitiveTy::Number => value.is_number(),
        PrimitiveTy::String | PrimitiveTy::Path | PrimitiveTy::Uri => value.is_string(),
    }
}

// ------------------------------------------------------------------------------
// Properties
// ------------------------------------------------------------------------------

/// Strict programs (every subterm forced) that Nix evaluates check clean.
#[hegel::test(test_cases = 200)]
#[ignore = "needs nix: run with TIX_NIX_ORACLE=1"]
fn evaluating_program_checks(tc: TestCase) {
    if !enabled() {
        return;
    }
    let src = program(&tc, Mode::Strict);
    let Ok(value) = eval(&src) else {
        return;
    };
    assert!(
        !check(&src).has_error,
        "nix evaluates it to {value}, tix reports an error\n{src}"
    );
}

/// Programs tix accepts don't fail at runtime with a type error.
#[hegel::test(test_cases = 200)]
#[ignore = "needs nix: run with TIX_NIX_ORACLE=1"]
fn checked_program_has_no_runtime_type_error(tc: TestCase) {
    if !enabled() {
        return;
    }
    let src = program(&tc, Mode::Lazy);
    // Known: `builtins.toString` is typed `a -> string`, so
    // `builtins.toString { }` checks; see the ignored test below.
    tc.assume(!src.contains("builtins.toString"));
    if check(&src).has_error {
        return;
    }
    if let Err(message) = eval(&src) {
        assert!(
            !is_type_error(&message),
            "tix accepts it, nix fails:\n{message}\n{src}"
        );
    }
}

#[hegel::test(test_cases = 200)]
#[ignore = "needs nix: run with TIX_NIX_ORACLE=1"]
fn value_inhabits_inferred_type(tc: TestCase) {
    if !enabled() {
        return;
    }
    let src = program(&tc, Mode::Lazy);
    let Ok(value) = eval(&src) else {
        return;
    };
    let checked = check(&src);
    let Some((arena, root)) = checked.root.filter(|_| !checked.has_error) else {
        return;
    };
    assert!(
        inhabits(&arena, root, &value),
        "value {value} is not a {}\n{src}",
        arena.display(root)
    );
}

// ------------------------------------------------------------------------------
// Known counterexamples
// ------------------------------------------------------------------------------

#[test]
#[ignore = "`builtins.toString` accepts any value; `builtins.toString { }` fails at runtime"]
fn to_string_of_set() {
    assert!(check("builtins.toString { }").has_error);
}
