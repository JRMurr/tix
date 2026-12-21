# Local schemes

Status: on; the only path for local generic bindings.

## Problem

Extrusion copies a generic binding's whole type at every reference:
O(size × uses). Overloads carried under the name are copied too. On
devenv's `Cargo.nix` that is 4.0s and 550MB; on chain programs it grows
geometrically.

Imports avoid this. Each reference is a `Ty::Frozen { ty: SchemeRef, inst }`
that is materialized only where a use reaches it.

## Design

A generalized local binding gets the import treatment.

- **Build.** On the first reference, `build_local_scheme` canonicalizes the
  binding's type once (`canonicalize_local_scheme`: export mode, exact
  literals, a level `floor` = the binding's scheme level).
  - Building at the first use, not at generalization, matters. By then the
    enclosing lambdas' params have their final levels (`record_param_levels`
    plus `lower_escapes_into`), so whatever escaped into them is no longer
    quantified.
- **Outer variables.** A variable whose equality class has a member below
  the floor belongs to the enclosing scope (`below_floor`).
  - It is emitted as itself and recorded in `LocalScheme::outer`.
  - Each instance seeds its `InstanceVars` with these variables, so all uses
    share them.
  - Outer variables are never dropped as filler, and their bounds are kept.
- **Numbering.** Scheme variables are renumbered by first appearance
  (`LocalCanon::renumbered`). Storage ids would make equal programs differ
  with inference order.
- **References.** A reference is a fresh instance (`instantiate_local`). A
  field select of a scheme record is a frozen part (`instantiate_field`).
  Context args keep the extrusion path.
- **Positive quantified variables.** A quantified variable with no lower
  bounds is ⊥ in a scheme: `α ∧ T` becomes ⊥ (no `plain_requirement`
  widening).

### What a scheme carries besides its type

- **Operators.**
  - Unresolved `+ - * /` are `SNode::Op` (as in v1).
  - Unresolved `//` is `Op(Merge(a, b))` (`merge_results`). Instantiation
    re-defers each operator on the materialized operands, so every use
    resolves its own.
  - An operator with a ⊥ operand is ⊥: its branch is dead.
  - An operator over ground primitives shows its result (`ground_op`).
- **Operator requirements.** An unresolved operator's result can be
  required to be something without appearing in the type: in
  `a: b: (a // b).z` the merge's result only meets `{ z: c, ... }`. The
  scheme keeps each result with its upper bounds (`op_bounds`), constrained
  per instance, so each use checks its own. These are canonicalized after
  co-occurrence is detected, so they don't change the type. Left out:
  `number` on `- * /` (implied), and a var found nowhere else in the
  scheme (the slot the result flows into).
- **Comparisons.** `<` has no result type to hang on. The binding's carried
  compares are canonicalized together with its type (shared variables), and
  `instantiate_local` re-defers them per instance.
- **Defaults.** A default whose definition-site check failed is left out of
  the scheme, so it is not reported again at each use. A call omitting the
  field checks the default in its own instance, every call: see the gaps.

### Exports

A file's export must not refer to local schemes: they are internal, and their
arenas are not canonical.

- `Canonicalizer::inlines` rebuilds every frozen node of a non-canonical
  scheme in full.
- Unmaterialized variables get fresh numbers per `InlineScope`, either the
  instance or a nested `Import` slot.

### Equality classes

`constrain_equal` links its two variables both ways, but a var-var bound is
recorded on the lower side only: an upper bound added to one member never
reaches the others. Canonicalizing a local scheme or an export merges the
negative bounds of the whole class (`class_bounds`), since an instance or an
importer sees nothing else. Displays don't merge.

The merged type of a name used n times is an n-way meet (python-packages.nix's
`callPackage`). Var colour refinement (`var_colors`) is linear per round on it
(neighbours hashed as a multiset) and runs once per canonicalization, its
colours renumbered across the tie rounds.

Recording both sides in `constrain` (as SimpleSub does) instead was tried:
both directions make each class a clique (quadratic on `wide_param_selects`);
one direction (`value` takes `slot`'s later bounds) loses precision in three
narrowing displays. One bound set per class during inference would fix it.

### Export precision fixes this needed

- **Operator results through slots.** Var-var bounds are recorded on the
  lower side only, so an expression slot never sees the result that flows
  into it. `op_flowing_in` follows single-lower-bound slot chains, and
  `op_inflow` maps from results upward (not across instantiation links).
- **Fields selected twice.** `FieldVars::Keep` keeps co-occurring variables
  when record intersections merge a field. Before this, `r.bar` used twice
  lost one use's link.
- **Primitive-bounded variables.** The positive "atom upper bound" display
  heuristic (`ret <: number` shown as `number`) no longer applies to exports.

## Known gaps

- Omitted pattern defaults are re-checked per call, in each instance. With a
  large default against a narrowed field (crate2nix's `{ crateConfigs ?
  crates }`) devenv's `Cargo.nix` costs +34% instructions (+10% CPU, -63%
  RSS) against extrusion. Caching the check works only for closed defaults;
  this one holds lambdas.
- Inlined variables are numbered past `storage.len()`. `should_drop_filler`
  treats such numbers as filler, so they must not reach it.
