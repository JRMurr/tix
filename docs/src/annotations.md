# Type Annotations

**TLDR:** Annotate bindings with doc comments when inference isn't enough. Three flavors: nixdoc-style `# Type` sections, inline `/** type: name :: Type */` block comments, and `# type: name :: Type` line comments.

## When you need annotations

Most code doesn't need annotations — tix infers types from usage. Annotations help when:

- You're importing code via a path tix can't resolve (e.g. `import <nixpkgs>`, dynamic paths)
- You want to constrain a binding to a specific type
- You want to document your API

## Doc comment format

### Nixdoc-style (multiline)

Follows the [nixdoc](https://github.com/nix-community/nixdoc) convention. The type goes in a fenced code block under a `# Type` heading:

````nix
/**
  Concatenate a list of strings with a separator.

  # Type

  ```
  concatStringsSep :: string -> [string] -> string
  ```
*/
concatStringsSep = sep: list: builtins.concatStringsSep sep list;
````

The fence may carry a language tag (```` ```nix ````). A long declaration may wrap onto following lines inside the fence.

### Inline type annotation

For quick one-liners, use either block comments or line comments:

```nix
/** type: lib :: Lib */
lib = import <nixpkgs/lib>;

/** type: add :: int -> int -> int */
add = a: b: a + b;
```

Line comments work too — handy for attrset pattern parameters where `/**` feels heavy:

```nix
{
  # type: pkgs :: Pkgs
  pkgs,
  # type: lib :: Lib
  lib,
}: ...
```

The `type:` prefix distinguishes annotations from regular comments.

Annotations attach to the binding directly below them: `let` bindings, attrset fields (both `{ ... }` and `rec { ... }`), and lambda pattern fields.

```nix
{
  # type: port :: int
  port = 8080;
}
```

### Assigning type aliases

When you import something typed by stubs, you assign it a type alias:

```nix
/** type: lib :: Lib */
lib = import <nixpkgs/lib>;

/** type: pkgs :: Pkgs */
pkgs = import <nixpkgs> {};
```

`Lib` and `Pkgs` are type aliases defined in the built-in stubs (or your custom `.tix` files). This tells tix "trust me, this import produces a value of this type."

## Type expression syntax

The same syntax works in doc comments and `.tix` stub files.

Casing matters: lowercase names like `a` and `b` are generic type variables (implicitly universally quantified), while uppercase names like `Foo` or `Lib` are references to type aliases. This is how the parser tells them apart — `val id :: a -> a` means "for any type `a`", whereas `val f :: Lib -> Lib` means "takes and returns the specific `Lib` type". This is also why `module lib { ... }` generates a *capitalized* alias `Lib`: the module's name is lowercase (matching Nix convention), but its type alias must be uppercase to be usable in type expressions.

| Syntax | Meaning |
|--------|---------|
| `int`, `string`, `bool`, `float`, `path`, `null` | Primitives |
| `"circle"` | [Literal string](./type-system.md#literal-types): only that string. Escape `"` and `\` with `\` |
| `Int`, `String`, `Bool`, `Float`, `Path`, `Null` | Uppercase aliases (same as lowercase) |
| `a`, `b` (lowercase) | Generic type variables |
| `Foo` (uppercase) | Type alias reference |
| `Foo(T, U)` | [Parameterized alias](#parameterized-aliases) applied to `T` and `U` |
| `[a]` | List of `a` |
| `a -> b` | Function (right-associative) |
| `a \| b` | Union |
| `a & b` | Intersection |
| `~T` | Negation: any type except `T`. `T` must be a primitive, literal string, type variable, or alias of one (or a union/intersection of those); `~~T` is `T` |
| `a -> a is T` | [Predicate](./type-system.md#predicate-types): returns `true` exactly when the argument is a `T`. Write `_ is T` when the parameter isn't a type variable |
| `{ name: string, age: int }` | Closed attrset |
| `{}` | Empty closed attrset |
| `{ name: string, ... }` | Open attrset |
| `{ _: int }` | Dynamic field type (all values are `int`) |

| `typeof varname` | Inferred type of a binding |
| `typeof import("./path.nix")` | Inferred root type of another file |
| `import("./path.nix").Name` | Type declaration from another file |
| `Param(T)` | Parameter type of a function type (also on type variables) |
| `Return(T)` | Return type of a function type (also on type variables) |
| `T.key` | Field type from an attrset type (also on type variables) |
| `Map(R, k -> a -> T)` | `R`'s fields, each of type `T`: `k` is the key (the literal `"name"`; `string` for a dynamic field), `a` the field's type. Optionality and openness come from `R` |
| `Partial(R)` | `R` with every named field optional |
| `Required(R)` | `R` with every named field required |
| `Keys(R)` | Union of `R`'s keys as literals (`"a" \| "b"`); `string` if `R` is open or has a dynamic field |
| `Pick(R, K)` | `R`'s fields named in `K`, a union of literals (`"a" \| "b"`) or a param of the enclosing alias (`type Only(r, k) = Pick(r, k);`) |
| `Omit(R, K)` | `R`'s fields not named in `K` |
| `Record(K, T)` | A field of type `T` for each key in `K`; `{ _: T }` if `K` is `string` |

Precedence (low to high): `->` then `|` then `&` then `~` then atoms. Use parens to override.

```
(int | string) -> bool        # function from union to bool
(int -> int) & (string -> string)  # intersection of two function types
Param(typeof f)               # parameter type of f
Map(f, k -> a -> [a])         # each field of f wrapped in a list
Partial(f) -> f -> f          # defaults for some of f's fields
r -> [Keys(r)]                # r's field names
Omit(f, "password" | "token") # f without two fields
[k] -> (k -> a) -> Record(k, a)  # a record with the list's names as keys
(a & ~null) -> a              # any non-null argument
~(int | null)                 # same as ~int & ~null
```

`builtins.mapAttrs` and the shipped `lib.mapAttrs` / `lib.filterAttrs` stubs use these, so their results keep the input's field names: `builtins.mapAttrs (n: v: toString v) { a = 1; }` is `{ a: string }`, and `lib.filterAttrs` makes each field optional. Likewise `attrNames { a = 1; }` is `["a"]`, and `genAttrs [ "a" "b" ] f` / `listToAttrs` with literal names give `{ a: …, b: … }`.

See [Cross-File Types](./cross-file-types.md) for details on `typeof`, type operators, and cross-file type imports.

### Uppercase primitives

Nixpkgs doc comments conventionally use uppercase names like `String`, `Bool`, and `Int`. Tix recognizes these as aliases for the lowercase primitives, so both `string` and `String` work in annotations.

## Inline Type Aliases

You can define type aliases directly in a `.nix` file using doc comments, without needing a separate `.tix` stub file:

```nix
/** type Derivation = { name: string, src: path, ... }; */
# type Nullable = a | null;

let
  /** type: mkDrv :: { name: string, ... } -> Derivation */
  mkDrv = { name, src, ... }: { inherit name; system = "x86_64-linux"; };
in ...
```

Both block (`/** ... */`) and line (`# type Foo = ...;`) comments work. The syntax is exactly the same as in `.tix` stub files — `type Name = TypeExpr;`.

Inline aliases are file-scoped (visible everywhere in the file regardless of placement) and shadow any aliases with the same name from loaded stubs.

### Recursive aliases

An alias may refer to itself, or to another alias that refers back to it, as long as the reference sits inside a list, function, or attrset:

```nix
# type AccessPath = [ string | { match: a, path: AccessPath } ];
# type Node = { value: int, next: Node | null };

let
  /** type: countDown :: AccessPath -> int */
  countDown = n: if n == [] then 0 else countDown (builtins.tail n);
in countDown [ "a" { match = 1; path = [ "b" ]; } ]
```

Two rules follow from how the knot is tied:

- A cycle with no constructor on it — `type A = A;`, `type A = A | int;`, `type A = B; type B = A;` — has no finite meaning. In `.tix` stubs it is rejected as an "unguarded cyclic type alias"; inline, the self-reference degrades to `any`.
- Generic variables are shared across unfoldings. In `type Tree = { v: a, kids: [Tree] }`, every `v` in one tree is the same `a`, so a tree mixing `int` and `string` values is a type error.

### Parameterized aliases

An alias can take type parameters, listed lowercase after its name. Apply it with the same call syntax as `Map` or `Partial`:

```nix
# type Overridable(t) = t | (t -> t);
# type Pair(a, b) = { fst: a, snd: b };

let
  /** type: withOverride :: Overridable(int) -> int */
  withOverride = o: if builtins.isFunction o then o 0 else o;
in withOverride (x: x + 1)
```

- Each argument replaces its parameter in the body. An argument may mention the annotation's own type variables: in `val apply :: Endo(a) -> a -> a` with `type Endo(t) = t -> t`, `Endo(a)` is `a -> a` with the same `a`.
- Other lowercase variables in the body are fresh for each use, as in a plain alias.
- An application whose arguments have no type variables displays as written (`Overridable(int)`); otherwise it displays expanded (`int | (int -> int)`).
- `Foo(int, int)` for a one-parameter `Foo`, a parameterized alias without arguments, arguments to a plain alias, and an application of an unknown alias are errors ([E011](./diagnostics/e011.md) in annotations; `tix` rejects such stubs at load).
- A two-parameter alias can be a `Map` mapper: `Map(R, Wrap)` with `type Wrap(k, a) = [a];` is `Map(R, k -> a -> Wrap(k, a))`. The first parameter gets the key, the second the field type, like `mapAttrs`.
- Recursion must pass the parameters unchanged: `type Tree(a) = { value: a, children: [Tree(a)] };` is fine. `type Nest(a) = { next: Nest([a]) };` or `type DeepPartial(r) = Map(r, k -> a -> DeepPartial(a));` change the arguments on each unfolding, so they have no finite expansion: stubs with them are rejected, and inline the recursive use degrades to `any`.

**Disambiguation:** `type:` (with a colon) triggers a binding annotation (`type: name :: Type`). `type` followed by whitespace and an uppercase letter triggers an alias declaration (`type Name = ...;`).

## Annotation safety

An annotation is the binding's declared type. Tix checks that the inferred type fits it (a value of type `int` fits `int | null`; a function fits `A -> B` if it accepts every `A` and returns a `B`), reports a mismatch at the binding, and uses the declared type wherever the binding is referenced:

```nix
let
  /** type: port :: int | null */
  port = 8080;
in port   # int | null
```

In a few cases, annotations are accepted without full verification — a warning is emitted so you know the annotation is trusted rather than checked:

**Arity mismatch.** If the annotation has fewer arrows than the function's visible lambda parameters (e.g. `foo :: string -> string` on a two-argument function `x: y: ...`), the annotation is skipped. An annotation with *more* arrows than visible lambdas is fine — the body may return a function. Aliases are expanded when counting arrows, so `type Wrapper = Input -> string;` has one.

**Unions guarded through a field.** Narrowing does not apply to field accesses, so an annotation with a union is trusted, not checked (without a warning), when the body type-guards a field access (e.g. `if builtins.isPath script.builder`, with `script: Derivation` and `Derivation.builder: path | string`). The declared type is still used for references.

**Intersection types (overloaded functions).** Annotations with intersection function types (e.g. `(int -> int) & (string -> string)`) are shown for the binding, but the individual overloads aren't verified against the body, and callers use the type inferred from the body. This is useful for declaring overloaded APIs where the implementation dispatches with type guards (`builtins.isInt`, etc.).

## Named alias display in functions

When a function annotation references type aliases for its parameters, tix propagates the alias names through the function's lambda structure. This means the alias name is displayed instead of the expanded structural type:

```nix
# In a .tix stub:
# type BwrapArg = { escaped: string, ... } | string;

/** type: renderArg :: BwrapArg -> string */
renderArg = arg: ...;
```

Hovering over `renderArg` displays `BwrapArg -> string` rather than the fully expanded union/intersection type. This works for curried functions too — each parameter position preserves its alias name independently.
