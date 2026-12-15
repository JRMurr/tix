# Normal-form solver design

Constraints with a set operation at the top are solved by Boolean-algebraic
normal forms (`nf/`, `solve.rs`), replacing the union/intersection routing
heuristics that `constrain.rs` used before, after MLstruct (Parreaux & Chau, OOPSLA 2022) and BAS
(Chau & Parreaux, POPL 2026; reference implementation `fo5for/sebas`).

## Problem

`S <: A ∨ B` was solved by choosing a member: the compatible one, else
the one with the same constructor, else the positive one, else both
("over-constraining"). `A ∧ B <: S` had the same fallback. The choice depended
on member order and on which bounds happened to exist, and a wrong choice was
a false error (`string <: U ∨ "lit"` routed to `"lit"`). Annotations
containing unions were skipped for the same reason.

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
| `{f: A, ...} ∨ {g: B}` | not merged (see below) |

Record merge: a field's type is the union of its types in the members that
have it. It is required iff required in every member. The result is open iff
any member is open.

An open member lacking a field the other lists would make that field `⊤`
(`{f: A, ...} ∨ {g: B, ...}` is `{...}`), losing the field type and the flow
into its variables, so such records stay separate members. The union is then
no longer one part per head; `S <: R1 ∨ R2` routes as for tags (below).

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
and `x ? f` narrows with `{f: ⊤, ...}` / `¬{f: ⊤, ...}` (the field's type
is unknown, not a fresh variable). Constrain: `⊥ <: x`, `x <: ⊤`;
extrude passes them through; collect maps them to `OutputTy::Top/Bottom`.

### Negation

Negation stays on atoms after De Morgan, plus:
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
and `Pred` unwrap (`Pred` is `bool`). `Frozen`, `Map` and `KeyOp` are opaque
members of a conjunct, like variables (see "Opaque members"); so is a
compacted cycle with no structural guard.

### Canonical constructors

All `Union`/`Inter` allocation goes through `mk_union(members)` /
`mk_inter(members)`. These flatten nested set ops, drop duplicates,
`⊥`/`⊤` and absorbed members, merge same-head members (unions) or
intersect them (intersections), and sort by `(head rank, TyId)`. The stored
`Ty` stays a right-nested binary chain, so the rest of the code (extrude,
collect, display) is unchanged. Two equal member sets give the same chain.

Normal forms go back to types with `mk_plain` (`nf_ty`), which flattens and
absorbs `⊤`/`⊥` but does not merge: merging records loses the flow into
their fields' variables. Chains are hash-consed (`cons`), so rebuilding the
same normal form reuses ids and keeps `constrain_cache` hits. Merging past
`MAX_MK_DEPTH` nested `mk` calls (a cyclic type after compaction) chains
members unmerged.

## Solving `S <: T`

Variable cases are unchanged: bounds are recorded and propagated.

For two concrete sides:

1. **Fast path.** Neither top level is `∨`/`∧`/`¬`/`⊤`/`⊥`, or a split
   is exact (`∨` on the left, `∧` on the right, `Named`, `Frozen`): the
   structural rules (records, lists, lambdas, prims, literals, `__functor`,
   `Map`, `KeyOp`). `wants_nf` decides.
2. **One fitting record.** A record `S` against a union where every other
   member is provably disjoint from it (`only_fitting_record`): check
   `S <: member`. The merged union loses that member's field flow
   (`{a: ⊤, ...} ∨ {b: γ, ...}`).
3. **Otherwise** compute `C = nf(S) ∧ ¬nf(T)` in DNF. Each conjunct must be
   empty:
   - **Ground part empty** by the Boolean algebra (e.g. `int ∧ ¬number`):
     done.
   - **Has variables:** isolate one, deterministically: highest level,
     then highest `TyId`.
     - Positive `α`: `α <: ¬(rest)`, i.e. `constrain(α, mk_union(¬r for r in rest))`.
     - Negative `¬α`: `constrain(mk_inter(rest), α)`.
   - **No variables:** structural emptiness per head, by recursive
     `constrain` on components (`S_rec <: merged(N_rec)` etc.). A record
     routes by tag, else to the one negated record it isn't disjoint from,
     else the merge of those it fits; with none, to the member it was meant
     for (`Disjointness::Intended`), so the error names its field.
   - **Opaque members, no variables:** see below.

**Dead narrowed branch.** `α ∧ G <: T` with `G` disjoint from a
variable-free `T` holds only if the branch is dead (`α <: ¬G`); it is
reported as a mismatch instead (`if isInt x then stringLength x`).

### Opaque members

A frozen import is isolated like a variable: the structural `Frozen` rules
materialize it. A single `Map`/`KeyOp` member meets the part of the
conjunct in its head through its own rules:
- record-valued (`Map`, `Pick`, `Omit`, `Record`) on the left: within each
  record part's negations, merged (records that don't merge are accepted);
  on the right: each record part is checked against it;
- `Keys` on the left: within the listed literals when the conjunct excludes
  all others (`Keys(r) <: "a" ∨ null`), accepted when it excludes only some
  literals;
- other heads in the conjunct make it a mismatch.

Two or more opaque members are not related to each other (accepted), as the
structural rules don't relate two `Map`s over variables.

Variable isolation is the MLstruct rule; isolating any variable gives an
equivalent solution set, so the choice affects only which bounds record it,
not acceptance.

## Overloads

Today `F1 ∧ … ∧ Fn <: A → R` requires every `Fi <: A → R`
(`overloads_into_arrow`), which is stronger than the intersection. Planned:
it becomes a persistent
*apply* constraint `Apply({F1..Fn}, A) <: R`:
- re-checked whenever `A` gains a lower bound;
- picks the overloads whose domain admits each lower bound of `A` (per head:
  a union argument resolves per member and unions the results);
- an argument no overload admits is an error at the call.

Operators (`+`, `*`, `<`, `//`) are builtins with overloaded types in
`builtins.tix` and use the same constraint (milestone "operators as
persistent constraints"). The deferred/carried overload machinery and
`resolve_to_concrete_id` go away there.

## Status

1. **Normal forms** (`nf/`): `Nf`, `nf()`, canonical constructors, with
   laws as PBT (`nf/hegel_tests.rs`).
2. **Solver** (`solve.rs`): the only solver; the routing heuristics are
   gone.
3. **Annotations as declared types** (done): a binding checks
   `inferred <: declared` at the binding and references see the declared
   type; the union skip is gone. Params still equate with their
   annotation. Trusted, unchecked: intersections of functions (shown, but
   callers use the inferred type), predicate types, and unions whose body
   guards a field access (narrowing doesn't reach fields).
4. **Display**: positive unions in `collect.rs` merge per head, matching the
   solver.

Perf gates (each step): `dev lsp-mem` (repeated), `dev lsp-stress`,
`cargo bench -p lang_check` geomean, scaling guard; ≤5% time and RSS.
