# Cross-File Types

Tix supports type-level operators and cross-file type sharing, reducing the need for external `.tix` stub files for your own code.

## `typeof` — Reference Inferred Types

Use `typeof varname` in type annotations to reference the inferred type of a binding:

```nix
let
  scope = { mkDerivation = ...; lib = ...; };
  /** type: narrowed :: typeof scope */
  narrowed = scope;
in narrowed
```

The referenced binding must be in an earlier SCC group (already inferred). Mutually recursive bindings cannot use `typeof` on each other.

## Type Operators

### `Param(T)` and `Return(T)`

Extract the parameter or return type from a function type:

```nix
# Given: type F = int -> string -> bool;
# Param(F)         → int
# Return(F)        → string -> bool
# Param(Return(F)) → string
```

These work on type aliases, `typeof` results, and any type expression that resolves to a function:

```nix
let
  f = a: a + 1;
  /** type: x :: Param(typeof f) */
  x = 42;  # constrained to int (f's parameter type)
in x
```

### Field Access (`T.key`)

Extract the type of a field from an attrset type:

```nix
# Given: type Config = { name: string, age: int };
# Config.name → string
# Config.age  → int
```

Chained access works: `Config.meta.name` extracts nested fields.

### On Generic Type Variables

The operators also apply to type variables, so generic stubs keep the link to the argument:

```tix
val get :: f -> f.name;            # get { name = 1; } → int; get { nmae = 1; } → missing field `name`
val ret :: f -> Return(f);         # ret (x: builtins.length x) → int
val apply :: f -> Param(f) -> Return(f);  # apply (x: x.a) 1 → error
```

`f.key` and `Return(f)` are exact where the result is produced (e.g. a return type); `Param(f)` is exact where it is consumed (e.g. a parameter type). In the opposite position the result is not checked against the argument.

### Mapped Types (`Map(R, k -> a -> T)`)

An attrset with the same keys as `R`, each value of type `T`. The mapper is always a function type: `k` receives the key (the literal `"name"`; `string` for a dynamic field), `a` the field's type. Optional fields and openness are kept. A constant mapper is written `k -> a -> T` with `T` not mentioning `a`; `Map(R, int)` is an annotation error.

```tix
type R = { a: int, b?: string, c: bool };
# Map(R, k -> a -> string)        → { a: string, b?: string, c: string }
# Map(R, k -> a -> [a])           → { a: [int], b?: [string], c: [bool] }
# Map(R, k -> a -> k)             → { a: "a", b?: "b", c: "c" }
# Map(R, k -> a -> (a -> bool))   → { a: int -> bool, b?: string -> bool, c: bool -> bool }
# Map({ _: int }, k -> a -> [a])  → { _: [int] }
# Map({ a: int, ... }, k -> a -> string) → { a: string, ... }
```

On a type variable it maps whatever record the variable stands for:

```tix
type FlagValue = { var: string, ... };
val command :: { flags: f }
  -> ({ flags: Map(f, k -> a -> FlagValue), ... } -> string)
  -> string;
```

```nix
command { flags = { env = { }; dry-run = { }; }; }
  ({ flags, ... }: flags.env.var)   # flags :: { dry-run: FlagValue, env: FlagValue }
                                    # flags.dryrun → missing field, did you mean `dry-run`?
```

The mapper may also be a two-parameter [alias](./annotations.md#parameterized-aliases), which gets the key and the field type:

```tix
type Wrap(k, a) = [a];
val wrap :: f -> Map(f, Wrap);   # wrap { x = 1; } → { x: [int] }
```

Type variables used only in the mapper (`a` above) are fresh for each field, so `Map(f, k -> a -> [a])` keeps each field's own type. Variables shared with the rest of the signature are not: in `(a -> b) -> f -> Map(f, k -> x -> b)` every field is the function's `b`.

More stubs that map a type variable:

```tix
val validate :: f -> Map(f, k -> v -> bool);
# validate { port = 80; host = "h"; } → { host: bool, port: bool }

val mapAttrs :: (string -> a -> b) -> (r & { _: a, ... }) -> Map(r, k -> v -> b);
# mapAttrs (n: v: [ v ]) { x = 1; y = "s"; } → { x: [int | string], y: [int | string] }
```

`mapAttrs` needs `r & { _: a, ... }` to tie the record's values to the function's input; with a bare `r`, `v` is unconstrained and the result loses the element types.

Specs in, values out: check each spec against a type and hand back a value per key.

```tix
type FlagSpec  = { short?: string, default?: string };
type FlagValue = { var: string, set: bool };
val command :: { flags?: f & { _: FlagSpec } }
  -> ({ flags: Map(f, k -> s -> FlagValue) } -> string)
  -> string;
```

```nix
command { flags = { env = { short = "e"; }; dry-run = { }; }; } ({ flags }: flags.env.var)  # string
command { flags = { env = { }; }; } ({ flags }: flags.envv.var)  # missing field `envv`, did you mean `env`?
command { flags = { env = { shrt = "e"; }; }; } ({ flags }: "x") # unexpected field `shrt`, did you mean `short`?
```

The mapper can't branch on a field's type: there is no type-level conditional. Mapping only `int` fields to `string` and keeping the rest is not expressible. A negation gets close but widens the other fields: `Map(R, k -> a -> (a & ~int) | string)` gives `{ a: string, b?: string, c: bool | string }`.

### `Partial(R)` and `Required(R)`

`R`'s keys and value types, with every named field optional (`Partial`) or required (`Required`). Openness and dynamic fields are kept.

```tix
# Partial({ a: int, b: string })  → { a?: int, b?: string }
# Required({ a?: int, ... })      → { a: int, ... }
val withDefaults :: Partial(f) -> f -> f;
```

```nix
withDefaults { a = 1; } { a = 2; b = "x"; }   # { a: int, b: string }
withDefaults { aa = 1; } { a = 2; b = "x"; }  # missing field `aa`
```

On a type variable they display as `Partial(f)`/`Required(f)` until the record is known. Against `Partial(f)` only field names are checked, not their types.

### Key operators: `Keys`, `Pick`, `Omit`, `Record`

```tix
# R = { a: int, b?: string, c: bool }
# Keys(R)            → "a" | "b" | "c"
# Pick(R, "a" | "b") → { a: int, b?: string }
# Omit(R, "a")       → { b?: string, c: bool }
# Record("x" | "y", int) → { x: int, y: int }
# Record(string, int)    → { _: int }
val names :: r -> [Keys(r)];
val strip :: r -> Omit(r, "password");
val gen :: [k] -> (k -> a) -> Record(k, a);
```

```nix
names { x = 1; y = 2; }        # ["x" | "y"]
(strip { user = "u"; password = "p"; }).password   # missing field `password`
gen [ "a" "b" ] (n: 1)         # { a: int, b: int }
```

- `Keys(R)` includes optional fields. An open record (`...`) or one with a dynamic field has `string` keys; an empty closed record has none (`never`).
- `Pick`/`Omit` keys must be literal strings: `"a"`, a union of them, an alias to one, or `Keys(...)` of a known record. A type variable or `string` is an annotation error. Picking a key the record lacks drops it; on an open record it is optional with type `any` (with a dynamic field, that field's type).
- `Record`'s keys may be a type variable: the list literal `[ "a" "b" ]` keeps its literal elements, so the record keeps the names. Computed names (`"a" + x`) give `{ _: T }`.
- On a type variable each operator displays as written (`Keys(r)`) until the record is known.

All four are monotone, so they stay sound under subtyping: `Keys`, `Pick` and `Omit` are covariant in `R`; `Record` is covariant in `T` and invariant in `K` (exactly these keys, each required).

## Cross-File Type Imports

### `import("./path.nix").TypeName`

Import a type declaration from another file's doc comments:

```nix
# lib.nix
/** type Input = { name: string, src: path, ... }; */
/** type Output = { name: string, system: string }; */
{ name, src, ... }: { inherit name; system = "x86_64-linux"; }
```

```nix
# consumer.nix
/** type: args :: import("./lib.nix").Input */
args: args.name
```

The path is relative to the annotated file (`../types.nix` works); a directory means its `default.nix`. `tix check`, `tix inspect` and the LSP all resolve it.

A [parameterized](./annotations.md#parameterized-aliases) declaration takes its arguments after the name: `import("./lib.nix").Box(int)`. Unlike a local application it displays expanded.

If the type declaration is a simple type (e.g. `{ name: string }`), this only reads the target file's doc comments — no inference required.

If the type declaration uses `typeof` (e.g. `type Scope = typeof scope;`), Tix runs **partial inference** on the target file — only the SCC groups needed to infer the referenced binding. This breaks potential cycles: even if file A imports file B at runtime, file B can still import A's type exports as long as the `typeof` target doesn't depend on B.

### `typeof import("./path.nix")`

Reference the inferred root type of another file:

```nix
# a.nix
{ x = 1; y = "hello"; }
```

```nix
# b.nix
/** type: data :: typeof import("./a.nix") */
data: data.x + 1
```

This **does** require inference of the target file. The same cycle handling as regular `import` applies — if A typeof-imports B and B imports A, the back-edge starts as `⊤` and both files are re-inferred until their types stabilize. A type import whose target's inference leads back to the annotated file gets an [E016](./diagnostics/e016.md) warning pointing at the annotation.

## Composition

All operators compose:

```nix
# Extract the parameter type of a function from another file
/** type: buildInput :: Param(typeof import("./build.nix")) */

# Access a field on an imported type
/** type: lib :: import("./scope.nix").Scope.lib */

# Chain operators
/** type: x :: Return(Return(typeof f)) */
```

## When to Use Stubs vs Cross-File Types

| Scenario | Recommendation |
|----------|---------------|
| External deps (nixpkgs, etc.) | `.tix` stub files |
| Your own project's shared types | Doc comment type declarations + `import("path").TypeName` |
| Referencing inferred types within a file | `typeof varname` |
| Extracting parts of complex types | `Param(T)`, `Return(T)`, `T.key` |
