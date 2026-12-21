# Limitations

Things tix doesn't support yet, or handles imperfectly.

## Language features

### `with` blocks

Nested `with` blocks resolve names inner-to-outer, matching Nix runtime semantics:

```nix
with a; with b;
  # names resolve against b first, then a if b doesn't have the field
  x
```

If no `with` scope has the field, a `MissingField` error is reported.

### Literal / singleton types

Only string literals have [literal types](./type-system.md#literal-types); `1` and `true` are `int` and `bool`. Inferred types display literals as `string`. Discriminated unions narrow by a string tag (`if shape.type == "circle"`), not by a bool one (`if r.success`).

Enum option types in generated NixOS stubs are still `string`. Option types the generator doesn't recognize (custom `mkOptionType`s, untyped options), and options with an `apply` other than `toString` or a rename, are `any`.

### Dynamic field access

Dynamic attrset field access (`x.${name}`) selects one field only when `name` is known to be one string literal (`let name = "a"; in x.${name}`, or under `if name == "a"`). Otherwise the result is the union of every field's type on a closed record. On an open record (`{ a: int, ... }`) the key may name a field it doesn't list, so the result is unknown; `attrValues`, `mapAttrs` and other functions over all fields read an open record the same way.

## Type narrowing

Narrowing works well for most common patterns (see [Type System](./type-system.md#type-narrowing)), but has some gaps:

- **Derived values**: `let n = x.a; in if n != null then x.a.b` narrows `n`, not `x.a`.
- **Derived values used both inside and outside a guard**: `let r = f x; in [ (if x != null then r else 0) r ]` checks `r` without the guard everywhere. A binding used only under a guard is narrowed ([details](./type-system.md#let-bindings-used-under-a-guard)).
- **Disjunctions over several variables**: `x == null || y == null` narrows nothing in the then-branch.
- **Predicate types** (`a -> a is T`, see [Type System](./type-system.md#predicate-types)):
  - Inferred only for bodies made entirely of recognized tests. `v: isString v && f v` is `bool` across files; declare the type or test at the call site.
  - Declared predicates are trusted, not checked against the body.
  - Curried predicates (`isType "option" v`) don't narrow.
  - Negated records, lists and functions (e.g. the inferred `~{ x: a, ... }` from `!(v ? x)`) can't be written in an annotation; `~T` works only on primitives, literal strings and type variables.
- **Value equality**: only string literals narrow both branches; `x == 1` narrows `x` to `int` in the then-branch only.
- **Overloaded function annotations**: intersection-type annotations (e.g. `(int -> int) & (string -> string)`) are trusted, not verified per-branch.
- **Recursive narrowing**: using `isFunction x` in one branch and recursing from another can cause false positives because both branches share the same type variable.

## Cross-file inference

- **Imports without stubs** are inferred as `any` (the top type). For precise cross-file types, use `[project] analyze` in `tix.toml` or write `.tix` stubs.

## Mapped types

- A record checked against a `Map` over a type variable (`{ x = 1; }` passed where `Map(f, k -> a -> [a])` is expected) is accepted without checking its fields: the mapper can't be run backwards to constrain `f`. Two `Map`s over type variables are likewise not compared.
- Against `Partial(f)` a record's field names are checked to be `f`'s, but not their types. Against `Required(f)` a record is accepted unchecked, like `Map`.
- A mapper parameter that rejects a field type (`Map({ a: string }, k -> int -> T)`) makes the mapped type `any` instead of reporting an error.

## Key operators

- `Pick`/`Omit` keys can't be a type variable, so `removeAttrs`/`getAttrs` keep their old types.
- On a type variable some checks are skipped: a literal passed where `Keys(r)` is expected, a record passed where `Pick`/`Omit(r, ..)` is expected, keys of `Pick(r, K)` that a closed record lacks, and a required field missing from `Record(k, T)`'s keys `k`.
- `Pick`/`Omit` keys given through an alias that is not a literal union make the type `any` instead of reporting an error.

## Recursive attrsets

`rec { ... }` works but types that refer to themselves can produce verbose output in some cases.

## Recursive type aliases

- Hovering over a value whose type is a partially unfolded recursive alias may show a bare type variable at the point where the alias recurs; the annotated binding itself displays the alias name.
- An inline recursive alias (`# type Tree = ...` in a `.nix` file) is file-scoped. When such a type crosses an `import` into a file that does not know the alias, the recursion point becomes `any`. Put the alias in a `.tix` stub to keep it.
- A parameterized alias can only recurse with its parameters unchanged. Deep mapped types like `type DeepPartial(r) = Map(r, k -> a -> DeepPartial(a))` are rejected: with no type-level conditional they could not stop at non-record leaves anyway, which is also why `lib.mapAttrsRecursive` keeps an untyped `{ ... }` result.
- `lib.makeScope` keeps the attributes `f` returns, and `overrideScope` adds its own. A scope from `overrideScope` has loose `overrideScope` and `packages` of its own.
- The LSP does not validate stubs: a malformed alias application in a `.tix` file (wrong argument count) silently becomes `any` there. `tix check`/`tix inspect` report it at load.

## Stubs

- The built-in lib stubs cover common functions but not all of nixpkgs lib. Unstubbed functions get a fresh type variable (no error, just no type info).
- Home Manager flake mode stub generation is less tested than NixOS.
- lib function stubs are curated from [noogle.dev](https://noogle.dev) data — there's no auto-generation from nixpkgs lib source yet.
