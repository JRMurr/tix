# Predicate Types — Design

Status: approved; implementation in progress.

Goal: a function type can state what its result proves about its argument, so
`if pred x` narrows `x` when `pred` is imported, stubbed, or inferred.

```tix
val isCommand :: a -> a is Command;
```

Semantics follow TypeScript: `a -> a is T` means the result is `true` **iff**
the argument is a `T`.

## Representation

New variant, not a field on `Lambda`:

```rust
// Ty<R>, OutputTy, ParsedTy
Pred(R)
```

- `Pred(T)` is a refinement of `bool`. It is meaningful only as the body of a
  `Lambda`, where it refers to that lambda's parameter. Anywhere else it is
  plain `bool`.
- Why not `Lambda { param, body, pred }`: ~230 `Lambda` sites change, vs. a new
  variant the compiler flags only in exhaustive matches.

### constrain

`Pred` is transparent as `bool` on both sides (same idea as `Named`). No
constraints on `T`.

- `Pred <: bool`: predicates are usable as conditions.
- `bool <: Pred`, `Pred(T) <: Pred(U)`: accepted unchecked. Declared predicates
  are trusted, as in TypeScript. Checking would reject the motivating case: the
  inferred `{ _nargs: b, ... }` is not a subtype of the declared `Command`.
- Except when `U` is a variable: `Pred(T) <: Pred(u)` gives `T <: u`, and
  anything else `⊤ <: u`. A parameter `a -> a is t` then names what its
  argument asserts: `filter :: (a -> a is t) -> [a] -> [a & t]`.
- Disjointness / constructor shape: same as `bool`.
- `constrain` swaps a `Pred` for `bool` before recording anything, so a `Pred`
  never becomes a variable bound. It exists only as a structural child of a
  concrete `Lambda`. Otherwise `g = x: isCommand y` would get the return
  variable of the call, lower-bounded by `Pred(T)`, as its body and export a
  predicate about `x` that is really about `y`.

### extrude

Structural: copy `T` at the polarity of the `Pred` itself. Inferred predicates
only hold fresh field vars (`{ _nargs: β, ... }`), so each instantiation gets
its own `β`, matching today's per-site fresh var.

### canonicalize / output

- `Ty::Pred` → `OutputTy::Pred`, child canonicalized at the same polarity.
- Arena import/export, `simplify`, `Frozen` materialization: structural.
- Display: `a -> a is T` only in the `Lambda` arm when the body is `Pred`.
  Standalone `Pred` prints `bool`. Non-variable param prints `_` as subject:
  `{ ... } -> _ is T`.

### Grammar (`type_expr.pest`, shared by `.tix` and doc comments)

```pest
type_expr   = { arrow_segment ~ ("->" ~ arrow_segment)* ~ pred_suffix? }
pred_suffix = { is_kw ~ union_type }
is_kw       = @{ "is" ~ !(ASCII_ALPHANUMERIC | "_") }
```

`P -> S is T`: the last segment `S` is the subject. It must be the type
variable used as the immediately preceding param `P`, or `_`. Otherwise a parse
error. Curried predicates work: `string -> a -> a is { ... }`.

## Narrowing at the call site

For `if f x` where `f`'s type is `_ -> Pred(T)`, the fact is `T` in the then
branch and `¬T` (pushed to the atoms by De Morgan) in the else branch. The
fact is split into the members of its intersection, and each *usable* member
is applied as its own narrowing, through the same code as an inline test.

| Member | Usable |
|---|---|
| primitive, record, list, function | yes |
| `~p` for a primitive `p` | yes |
| `~{ f: _, ... }` (single untyped field, open) | yes |
| any other negation (`~{ ... }`, `~[a]`, `~{ f: int, ... }`) | no |
| union | no (see Risk) |

Dropping a member only weakens the narrowing. So `T` can be anything; what a
branch gets is whatever part of the fact narrowing can express.

A "lacks field" narrowing restarts from the bare variable (pre-existing, for
variable isolation), discarding earlier facts. The typed path moves earlier
primitive facts after it so they survive; earlier structural facts are lost,
as they are inline.

## Inferred predicates

Inferred only when **exact**, as in TypeScript 5.5: the whole body is built
from recognized tests on the param.

`lang_ast` gets a syntactic `predicate_shape(body, param)` returning a tree, or
`None` if any part is unrecognized or tests another name:

```rust
enum PredShape {
    Test(NarrowPredicate),      // isString v, v ? f, v == null, isAttrs v, …
    Callee(ExprId),             // g v — resolved from g's type at inference
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Not(Box<Self>),
}
```

`Expr::Lambda` inference (plain param only) turns the tree into `T` and uses
`Pred(T)` as the lambda's body type:

- `Test` → its constraint type (the predicate→type half of
  `compute_narrow_override`, extracted).
- `Callee` → the callee's `T`; no predicate if the callee has none.
- `And` → `Inter`, `Or` → `Union`, `Not` → `¬T` by De Morgan. Any negation is
  allowed in the type; usability is decided at the call site.
- `isAttrs v && v ? f` → `{ f: β, ... }` alone, so its negation stays usable.
- `v == 1` and similar non-singleton comparisons are not exact → no predicate.

Examples:

| Body | Type |
|---|---|
| `isAttrs v && v ? _nargs` | `a -> a is { _nargs: b, ... }` |
| `!(isAttrs v)` | `a -> a is ~{ ... }` |
| `v != null` | `a -> a is ~null` |
| `isString v \|\| isPath v` | `a -> a is string \| path` |
| `isString v && f v` | `a -> bool` |

A doc-comment annotation `p :: a -> a is T` binds the name to the declared
type instead of the inferred one (the body only infers `bool`, and constrain
reads `Pred` as `bool`).

Export needs nothing new: the predicate is part of the lambda's type, so it
flows through generalization, `FileSignature`, `Frozen` imports, attrset fields
(`nargs.isCommand`), and aliases.

## Combining syntactic and type-based narrowing

One pipeline. `NarrowPredicate` gains one variant:

```rust
NarrowPredicate::ByCallee { fun: ExprId, outcome: CallOutcome }  // Holds | Fails
```

`analyze_condition` emits it as the last fallback for `f x` (`x` a local name)
when builtin recognition and `inline_user_predicate` produce nothing: `Holds`
in the then-list, `Fails` in the else-list. `!`, `&&`, `||` move it around like
any other binding.

Inference resolves it in `compute_narrow_override` (now returns `Option`): take
the already-inferred type of `fun`, walk lower bounds / `Named` / `Frozen` to a
single `Lambda` whose body is `Pred(T)`, and build `Inter(x, T)` or
`Inter(x, ¬T)` by `outcome`. No predicate → no override.

Same-file inlining keeps priority, so existing behavior is unchanged. It also
still covers inexact predicates (`isString v && f v`), then-branch only.

A `ByCallee` found while inlining a predicate's body is kept, still naming
the callee inside that body (`v: v != null && imported.isCmd v`). The body
belongs to an already generalized binding, so the asserted type is
instantiated (extruded) at each use.

The asserted type is intersected with aliases stripped from its head
(`Command` → its record), because narrowing decides `x ∧ T <: U` by constructor
disjointness and a `Named` is opaque there.

### Let-bindings inside a guarded branch

SCC groups are inferred before the expression that contains them, so a
let-binding nested in `if f x then … else …` is inferred before the condition
and `f`'s expression slot is still empty. Two pieces cover it:

- `peek_callee_ty` reads the callee's type without inferring the expression:
  a generalized name, a `.tix` global, or a static field path off one. The
  asserted type is then instantiated with `extrude`.
- `nameres` adds an ordering edge from each guarded binding to the root of the
  guard's callee, so the callee is generalized first. An edge that would close
  a cycle is skipped: merging SCC groups would cost let-polymorphism.

Not covered: callees rooted at a lambda param (`nargs: … nargs.isCommand x`),
which have no type until the enclosing lambda is walked.

## Workarounds for inexact predicates across files

- Compose at the call site: `if lib.isString x && lib.isShort x`.
- Declare it: `/** type: p :: a -> a is string */`. Trusted; the else-branch
  will wrongly narrow to `~string`.

## Out of scope

- Checking a declared predicate against the function body.
- One-sided predicates (true ⇒ `T`, false ⇒ nothing).
- `~T` in the type grammar: `a is ~null` displays but does not parse back.
  Same gap as all negation types today.
- Negating records (beyond single-field), lists, functions in the else branch.
- Narrowing by a union: `isInt v || isString v` narrows the else branch only.
- Curried predicates (`isType "option" v`): the `Pred` is read as `bool` when
  the partial application's result flows into a variable.
- Predicates on pattern params (`{ a, ... }: ...`), on a non-final argument, or
  on anything but a local name at the call site (`isCommand x.y`).
- Callee with several lower bounds (`(if c then isA else isB) x`).
- Replacing `ConditionalFn` / `@inline`.

## Risk

Materialized: narrowing to `x ∧ (A | B)` gives false errors on a later
`isString x` or `x + 1` (no rule distributes the intersection over the union;
overloads do not resolve on `int | string`). Union predicates keep their type
and narrow the else branch (`¬A ∧ ¬B`), but not the then branch.

## Steps (one commit each, test first)

1. `Pred` in `Ty`/`OutputTy`: display, arena, simplify, disjoint, constrain,
   extrude, collect. Property: `Pred` behaves as `bool` under constrain.
2. Grammar, `ParsedTy::Pred`, interning in `aliases.rs`/`annotations.rs`.
   Property: parse ∘ display round-trip.
3. `ByCallee` + resolution. Tests: stub `val isCommand :: a -> a is Command`
   narrows then; `a is null` narrows else.
4. `predicate_shape` + synthesis on inferred lambdas. Tests: cross-file import,
   `nargs.isCommand` through an attrset field, chained predicate, inexact body
   stays `bool`.
5. Builtin `is*` get predicate types (renamed aliases start narrowing);
   `lib.isAttrs` via `gen_lib_stubs.py`. Needed E015 made order-independent
   first: the changed allocation order flipped its verdict on four
   `string | null` interpolations in nixpkgs.
6. `docs/src`, nargs `nargs.tix`, nixpkgs `tix check` diff against a baseline
   taken before step 1.
