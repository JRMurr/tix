# Proposition-based narrowing

Extends [narrowing-design.md](narrowing-design.md): a condition proves facts
about *paths*, not just names.

## Facts

A condition yields two fact lists, one per outcome. A fact is
`(path, T)`: the value at `path` is a `T` wherever that outcome holds.

```rust
struct NarrowBinding { name: NameId, path: Vec<SmolStr>, predicate: NarrowPredicate }
```

`path` is a static field chain from a local name: `x` is `(x, [])`,
`x.a.b` is `(x, [a, b])`. The predicate is turned into `T` during inference
(`test_ty`, or a callee's predicate type for `ByCallee`), as before.

Recognition stays syntactic (`lang_ast::narrow`), but every test accepts a
path where it accepted a name, and the connectives compose fact lists:

| Condition | then | else |
|---|---|---|
| `isString p` | `p: string` | `p: ¬string` |
| `p == null` | `p: null` | `p: ¬null` |
| `p.f == "a"` | `p.f: "a"`, `p: {f: "a", ...}` | `p.f: ¬"a"`, `p: ¬{f: "a", ...}` |
| `p ? a` | `p: {a: ⊤, ...}` | `p: ¬{a: ⊤, ...}` |
| `p ? a.b` | `p: {a: ⊤}`, `p.a: {b: ⊤}` | `p: ¬{a: {b: ⊤, ...}, ...}` |
| `p.f or D == L`, `D ≠ L` | facts of `p.f == L`, presence of `p.f` | none |
| `p.f or D == L`, `D = L` | none | facts of `p.f != L`, presence of `p.f` |
| `!c` | else of `c` | then of `c` |
| `a && b` | then of `a` and `b` | none |
| `a \|\| b` | none | else of `a` and `b` |
| `a \|\| throw m` | then of `a` | else of `a` |
| `a -> b` | none | then of `a`, else of `b` |
| `c` (let-bound to a condition) | then of the bound expression | else of it |

Short-circuit operands see the facts of the left operand: `b` in `a && b` and
`a -> b` under `a`'s then, in `a || b` under its else. `assert c; e` checks
`e` under `c`'s then. `p.k or d` checks `d` under `p: ¬{k: ⊤, ...}`
(single key; `or` also catches a non-attrset `p`, which the negation
includes).

The tag facts on `p` are what narrow a discriminated union: in
`p: α ∧ {f: "a", ...}`, the solver drops the members of `α`'s lower bounds
whose tag `f` is another literal.

## Using a fact

- `(x, [])`: references to `x` get `α ∧ T` (`narrow_overrides`, unchanged).
- `(x, path)`: a select through `x` intersects the selected value with `T`
  at the end of each narrowed prefix. `x.a.b` under `x.a: ¬null` infers
  `x.a` as usual (a fresh `β` with `x <: {a: β, ...}`), then continues from
  `β ∧ ¬null`. A select on a generalized `x` copies only the keys up to the
  first narrowed prefix, then continues the same way.

Facts on one path compose: nested guards intersect them (`Inter(T1, T2)`).
Path facts nest under the same save/restore as name overrides, and the same
lists are recorded by `nameres` for let-bindings inside a guarded branch.

A path fact is never pushed onto the root name (except tags): that would add
`α <: ¬{a: T, ...} ∨ {a: β, ...}` to a lambda param, making its displayed
type the disjunction. Reading the fact where the path is selected keeps
`x: if x.a != null then x.a.b else 1` at `{ a: null | { b: a, ... }, ... }`.

## Extrusion and generalization

A fact is a type built once at the guard, at the current level. It enters a
binding's type only as part of an intersection at a use site, so
generalization copies it structurally like any other part of that type. Name
overrides bypass `poly_type_env` (they intersect the raw variable), as
before. Path facts don't: the select still instantiates the scheme, so the
fact narrows the instantiated field.

## Soundness

Bindings in Nix are immutable, so the value at `x.a.b` is the same at every
evaluation: a test on it holds for every later read in the branch. Laziness
does not matter for typing: a branch is evaluated only after its condition
evaluated to that outcome, and a fact describes a value, not when it is
forced. A condition that throws never reaches either branch.

Facts are dropped, never guessed: a dynamic key ends a path (`x ? a.${k}`
gives facts up to `a`, which is then an attrset), a disjunction gives no
then-facts, a conjunction no else-facts.

## Not covered

- Bool tags (`if r.success then r.value`): there are no `true`/`false` types.
- Facts from values derived from a path (`let n = x.a; in if n != null then x.a`).
