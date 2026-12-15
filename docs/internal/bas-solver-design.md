# Normal-form solver design

Replaces the union/intersection routing heuristics in `constrain.rs`
(`constrain_rhs_union`, `constrain_lhs_inter`) with Boolean-algebraic
normal-form solving, after MLstruct (Parreaux & Chau, OOPSLA 2022) and BAS
(Chau & Parreaux, POPL 2026; reference implementation `fo5for/sebas`).

## Problem

`S <: A ∨ B` is solved today by choosing a member: the compatible one, else
the one with the same constructor, else the positive one, else both
("over-constraining"). `A ∧ B <: S` has the same fallback. The choice depends
on member order and on which bounds happen to exist, and a wrong choice is a
false error (`string <: U ∨ "lit"` routed to `"lit"`). Annotations containing
unions are skipped for the same reason.

## Model

### Heads

Every value has exactly one head: `null`, `bool`, `int`, `float`, `string`,
`path`, list, function, record. `number = int ∨ float`. String literals
refine the `string` head. A record whose field is typed by a string literal
is a *tagged* record: `(field, literal)` is its own head (see below).

### Unions merge per head

`S <: A ∨ B` never needs a choice: it is decided per head. Members with the
same head merge:

| Union | Merged |
|---|---|
| `[A] ∨ [B]` | `[A ∨ B]` |
| `(A → B) ∨ (C → D)` | `(A ∧ C) → (B ∨ D)` |
| `{f: A, g: B} ∨ {f: C}` (closed) | `{f: A ∨ C, g?: B}` |
| `{f: A, ...} ∨ {g: B}` | `{f?: A, ...}` (the open member admits any `g`) |

Record merge: a field's type is the union of its types in the members that
have it. It is required iff required in every member. The result is open iff
any member is open; a field an open member doesn't mention is `⊤` there, so
it folds into the open rest.

**Tag heads.** A record's tag is its first (by name) required field typed
by exactly one string literal. Records merge only when their tags are equal;
tagged and untagged records never merge (a rule based on disjointness alone
depends on member order). `S <: R1 ∨ R2` routes by `S.f`:
- a known literal picks its member;
- an unknown discriminant (a variable) checks against the merged record:
  weaker, so never a false error.

### Intersections

| Intersection | Normal form |
|---|---|
| atoms | set intersection (`string ∧ "a" = "a"`, `int ∧ string = ⊥`) |
| `[A] ∧ [B]` | `[A ∧ B]` |
| records | fieldwise `∧`; required if either requires; a closed member lacking a field the other requires gives `⊥` |
| functions | kept as an **overload set** (not merged) |
| different heads | `⊥` |

Overload sets keep `(int → int) ∧ (string → string)` annotations useful.
Applying one is an overload-resolution constraint (see "Overloads").

### Top and bottom

Inference needs real `⊤`/`⊥` types (`Ty::Top`, `Ty::Bottom`, interned once):
`[int] ∨ [¬int]` is `[⊤]`, a closed record lacking a required field is `⊥`,
and `x ? f` narrows with `¬{f: ⊤, ...}`. Constrain: `⊥ <: x`, `x <: ⊤`;
extrude passes them through; collect maps them to `OutputTy::Top/Bottom`.

### Negation

Negation stays on atoms after De Morgan, as today, plus:
- `¬{f: ⊤}`: records that lack `f` (field presence *absent*).
- `S ∧ ¬N` for structural `S`, `N` of the same head is empty iff `S <: N`.
- `S ∧ ¬N1 ∧ … ∧ ¬Nk` (same head) is empty iff `S <: N1 ∨ … ∨ Nk`, which is
  the merged `N` (or tag-routed). So `¬N1 ∧ ¬N2` is stored as
  `¬merge(N1, N2)`: exact under the merge axiom, coarser than set-theoretic
  semantics (`¬[int] ∧ ¬[string] = ¬[int ∨ string]`).

## Normal form

A type with no top-level variables normalizes to a DNF:

```
Nf   = ⋁ Conj
Conj = pos vars ∧ ¬neg vars ∧ Ground
Ground = Atoms(set over prim heads + string literals)
       | List(elem) ∧ ¬List(..)*
       | Lambda overload set ∧ ¬Lambda(..)*
       | Record(fields, presence, openness, tag?) ∧ ¬Record(..)*
```

`Atoms` is a finite Boolean set: a bitmask over prim heads plus, for
`string`, either "these literals" or "all strings except these literals".

`nf(t)` is cached per `TyId` (entries are immutable once allocated). `Named`
and `Pred` unwrap (`Pred` is `bool`). `Frozen` materializes the demanded
part first. `Map`/`KeyOp` with a non-concrete source are opaque: they relate
only through their existing rules.

### Canonical constructors

All `Union`/`Inter` allocation goes through `mk_union(members)` /
`mk_inter(members)`. These flatten nested set ops, drop duplicates,
`⊥`/`⊤` and absorbed members, merge same-head members (unions) or
intersect them (intersections), and sort by `(head rank, TyId)`. The stored
`Ty` stays a right-nested binary chain, so the rest of the code (extrude,
collect, display) is unchanged. Two equal member sets give the same chain.

## Solving `S <: T`

Variable cases are unchanged: bounds are recorded and propagated.

For two concrete sides:

1. **Fast path.** Neither top level is `∨`/`∧`/`¬`: the existing
   structural rules (records, lists, lambdas, prims, literals, `__functor`).
2. **Otherwise** compute `C = nf(S) ∧ ¬nf(T)` in DNF. Each conjunct must be
   empty:
   - **Ground part empty** by the Boolean algebra (e.g. `int ∧ ¬number`):
     done.
   - **Has variables:** isolate one, deterministically: highest level,
     then highest `TyId`.
     - Positive `α`: `α <: ¬(rest)`, i.e. `constrain(α, mk_union(¬r for r in rest))`.
     - Negative `¬α`: `constrain(mk_inter(rest), α)`.
   - **No variables:** structural emptiness per head, by recursive
     `constrain` on components (`S_rec <: merged(N_rec)` etc.). If that
     fails, the error names the member the value was meant for (existing
     `Disjointness::Intended` logic), not the whole union.

Variable isolation is the MLstruct rule; isolating any variable gives an
equivalent solution set, so the choice affects only which bounds record it,
not acceptance.

## Overloads

`F1 ∧ … ∧ Fn <: A → R` (an overload set applied) becomes a persistent
*apply* constraint `Apply({F1..Fn}, A) <: R`:
- re-checked whenever `A` gains a lower bound;
- picks the overloads whose domain admits each lower bound of `A` (per head:
  a union argument resolves per member and unions the results);
- an argument no overload admits is an error at the call.

Operators (`+`, `*`, `<`, `//`) are builtins with overloaded types in
`builtins.tix` and use the same constraint (milestone "operators as
persistent constraints"). The deferred/carried overload machinery and
`resolve_to_concrete_id` go away there.

## Migration

1. **Normal forms** (`nf.rs`): `Nf`, `nf()`, canonical constructors. Laws as
   PBT: idempotence, De Morgan, `nf(A ∨ B) = nf(B ∨ A)`, merge
   associativity. No behaviour change.
2. **Solver** behind `SolverMode::{Legacy, Normal}` (env `TIX_SOLVER`).
   Diff the test suite, golden output and repo-check between modes; fix or
   accept every difference; flip the default; delete `constrain_rhs_union`,
   `constrain_lhs_inter` and routing helpers in the same milestone.
3. **Annotations as declared types**: check `inferred <: declared` and use
   the declared type; drop the union skip and `constrain_equal` for
   annotations.
4. **Display**: positive unions in `collect.rs` merge per head, matching the
   solver.

Perf gates (each step): `dev lsp-mem` (repeated), `dev lsp-stress`,
`cargo bench -p lang_check` geomean, scaling guard; ≤5% time and RSS.
