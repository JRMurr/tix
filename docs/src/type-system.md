# Type System

Tix infers types from your code — most Nix code needs zero annotations. This page covers what types Tix understands and how they work in practice.

## Primitives

| Type | Nix values |
|------|-----------|
| `int` | `1`, `42`, `-3` |
| `float` | `3.14`, `1.0` |
| `string` | `"hello"`, `''multi-line''` |
| `bool` | `true`, `false` |
| `path` | `./foo`, `/nix/store/...` |
| `null` | `null` |

## Functions

Functions are inferred from usage. The parameter type comes from how it's used in the body, and the return type is whatever the body produces.

```nix
# id :: a -> a
id = x: x;

# apply :: (a -> b) -> a -> b
apply = f: x: f x;

# negate :: bool -> bool
negate = x: !x;
```

Nix functions are curried — `f: x: f x` is a function that takes `f` and returns a function that takes `x`.

### Callable attrsets (`__functor`)

In Nix, an attrset with a `__functor` field can be called as a function. The `__functor` field must be a function that takes the attrset itself (`self`) as its first argument, followed by the actual parameter:

```nix
let
  counter = {
    __functor = self: x: self.base + x;
    base = 10;
  };
in counter 5  # 15
```

Tix understands this calling convention. Callable attrsets can be passed to higher-order functions that expect functions:

```nix
let
  apply = f: f 1;
  obj = { __functor = self: x: x + 1; };
in apply obj  # 2
```

## Union types

When an expression can produce different types, tix infers a union.

```nix
# if-then-else with different branches
x = if cond then 1 else "fallback";
# x :: int | string

# heterogeneous lists
xs = [ 1 "two" null ];
# xs :: [int | string | null]
```

Unlike Rust enums or Haskell sum types, unions don't need to be declared upfront — they're inferred automatically from the code.

## Literal types

A literal string type such as `"circle"` holds only that string. It is a subtype of `string`, so it goes anywhere a `string` does. Declare one in an annotation or stub to restrict a value to a fixed set of strings:

```nix
# type Shape = "circle" | "rect";
# val area :: Shape -> int;

area "circle"   # ok
area "square"   # error: type mismatch
```

Every string literal expression has its literal type, so the check above is exact, also for a value imported from another file. A literal a file passes to a function parameter (`{ build }: build { pname = "foo"; }`) is exported as `string`. Inferred types still show it as `string` (`{ name = "hi"; }` is `{ name: string }`); literal types written in annotations and stubs show as written.

A string with interpolation (`"${x}"`) is a `string`. Comparing against a literal [narrows](#type-narrowing): in `if x == "circle" then a else b`, `x` is `"circle"` in `a` and `~"circle"` in `b`.

## Type narrowing

When a condition checks whether a variable or a field path (`x.a.b`) is `null`, has a specific field, or is a particular type, tix narrows its type in each branch. This prevents false errors from idiomatic guard patterns.

### Null guards

```nix
getName = drv:
  if drv == null then "<none>"
  else drv.name;
# getName :: { name: a, ... } -> a | string
# drv is null in then-branch, non-null in else-branch
```

### HasAttr (`?`) guards

```nix
getField = arg:
  if arg ? escaped then arg.escaped
  else if arg ? unescaped then arg.unescaped
  else null;
# each branch narrows arg to have the checked field
```

Multi-key paths narrow each step in the then-branch (`x ? a.b` makes `x.a` and `x.a.b` present). In the else-branch, `x` lacks the whole path. A dynamic key (`x ? a.${k}`) narrows up to the key before it.

### Field paths

Every guard below works on a field path as well as a name:

```nix
show = cfg:
  if cfg.port != null then toString cfg.port.number
  else "none";
# show :: { port: null | { number: a, ... }, ... } -> string
```

A name from a single `with` is the field it reads: under `with cfg.ui;`, `tab != null` narrows `cfg.ui.tab`. Under nested `with`s, which one supplies a name isn't known statically, so it isn't narrowed.

### Tags

Comparing a field with a string literal also narrows the record holding it, so the members of a union with another tag drop out:

```nix
shape: if shape.type == "circle" then shape.radius else shape.width
# with shape :: { type: "circle", radius: int } | { type: "rect", width: int }
```

### Defaults (`or`)

The default of `x.a or d` sees `x` without `a`. A defaulted field compared with a literal narrows where the result differs from the default: in `if m._type or "module" == "module" then … else …`, the else-branch has `m._type` present and not `"module"`.

### Type predicate guards

All `is*` builtins are recognized as narrowing guards, whether called directly (`isString x`), qualified (`builtins.isString x`), or through a select chain (`lib.isString x`). In the then-branch, the variable is narrowed to the corresponding type. In the else-branch, the checked type is excluded:

```nix
dispatch = x:
  if isString x then builtins.stringLength x
  else if isInt x then x + 1
  else if isBool x then !x
  else null;
# each branch sees x as the appropriate type
```

The shipped lib stubs give `lib.is*` the same predicate types, so with a typed `lib` (`Lib`) a name bound by `inherit (lib) isString` narrows too.

Structural predicates (`isAttrs`, `isList`, `isFunction`) narrow both branches too: `isList x` narrows `x` to a list in the then-branch and excludes lists (`~[any]`) in the else-branch.

### Supported narrowing conditions

In this list `x` is a name or a field path (`x.a.b`).

- `x == null` / `null == x` / `x != null` / `null != x`
- `x == "lit"` / `"lit" == x` (and `!=`) — narrows x to `"lit"` in the then-branch, `~"lit"` in the else-branch; on a field, also narrows the record by that tag
- `x.a or d == lit` — narrows where the result differs from `d`
- `isNull x` / `builtins.isNull x`
- `isString x` / `builtins.isString x` / `lib.isString x` (and similarly for all `is*` builtins)
- `x ? field` / `x ? a.b` / `builtins.hasAttr "field" x` (also `lib.hasAttr`, `lib.attrsets.hasAttr`, under `with lib;`) — narrows x to have the field in then-branch, not have it in else-branch
- `!cond` — flips the narrowing
- `assert cond; body` — narrows in the body
- `{ ${if cond then "name" else null} = value; }` — narrows `value` like a then-branch (`if cond then null else "name"`: like an else-branch). A binding named `null` is omitted, so its value is only evaluated when `cond` holds
- `cond1 && cond2` — both narrowings apply in the then-branch; in the else-branch one of them fails (for guards on one variable)
- `cond1 || cond2` — both narrowings apply in the else-branch; in the then-branch one of them holds (for guards on one variable: `isInt x || isString x` gives `int | string`)
- `cond || throw "…"` (or `abort`) — narrows like `cond`
- `cond1 -> cond2` — in the else-branch `cond1` holds and `cond2` fails
- `ok`, a `let` binding of a condition (`ok = x != null;`) — narrows like the condition
- `pred x` where `pred = v: cond` is a `let` or `rec` binding in the same file — narrows as `cond` with `v` replaced by `x` (up to 3 nested predicates)
- `pred x` where `pred` has a [predicate type](#predicate-types) `a -> a is T` — from another file, an attrset field (`lib.isCommand x`), a stub, or an annotation

### Boolean combinators

`&&` and `||` combine multiple narrowing conditions:

```nix
# &&: both guards hold in the then-branch
safeGet = x:
  if x != null && x ? name then x.name
  else "default";
# then-branch: x is non-null AND has field `name`

# ||: both guards fail in the else-branch
dispatch = x:
  if isString x || isInt x then doSomething x
  else x;
# else-branch: x is neither string nor int
```

`&&` and `||` also apply **short-circuit narrowing** to sub-expressions. Since `a && b` only evaluates `b` when `a` is true, `b` is inferred under `a`'s then-branch narrowing:

```nix
# ||: x is non-null in the RHS (runs when x == null is false)
safe = x: x == null || x + 1 > 0;

# &&: x is non-null in the RHS (runs when x != null is true)
safe = x: x != null && isString x.name;
```

### Let-bindings used under a guard

A `let` value is evaluated only where it is used. When every use of a binding is under a guard, tix checks the value under it too, so a value derived from a narrowed variable is narrowed as well:

```nix
{ shell ? null }:
let
  shell_ = import shell;        # checked with shell non-null
  devShell = shell_ { };        # used only below: also checked under the guard
in
if shell != null then devShell else null
```

A use inside another binding's value counts that binding's guards. A binding also used outside the guard is not narrowed.

### Predicate types

A function's type can say what a `true` result proves about its argument: `a -> a is T` means "returns `true` exactly when the argument is a `T`". Calling it in a condition narrows the argument, wherever the function comes from.

Tix infers a predicate type when the whole body is a test on the parameter:

```nix
# tree.nix
{
  isCommand = v: builtins.isAttrs v && v ? _nargs;   # … -> _ is { _nargs: any, ... }
  notNull   = v: v != null;                          # a -> a is ~null
  isScalar  = v: builtins.isInt v || builtins.isString v;  # a -> a is int | string
  hasConfig = p: p.config != null;                   # … -> _ is { config: ~null, ... }
  isShort   = v: builtins.isString v && builtins.stringLength v < 8;  # … -> bool
}
```

```nix
# entry.nix
let tree = import ./tree.nix;
in result: if tree.isCommand result then result._nargs else null
# then-branch: result has field `_nargs`
```

`isShort` is not a predicate: its second conjunct is not a test tix recognizes, so `false` would not mean "not a string". Only exact bodies are inferred — built from `is*` builtins, `x ? field`, `x == null`, a test on a field (`x.f != null`), calls to other predicates, and `&&`, `||`, `!`.

The `is*` builtins have predicate types themselves (`builtins.isString :: a -> a is string`), so a renamed one (`check = builtins.isString`) still narrows.

For a test tix can't read, declare the predicate. In a stub:

```tix
type Command = { _nargs: { name: string, ... }, ... };
val isCommand :: a -> a is Command;
```

or on the binding:

```nix
/** type: isDerivation :: a -> a is { outPath: string, ... } */
isDerivation = v: (v.type or null) == "derivation";
```

A predicate can also sit inside a larger annotation (`preds :: { isDrv: a -> a is Drv }`).

Declared predicates are trusted; the body is not checked against them. An annotated function's declared type is used even when tix could read its body: `/** type: isFoo :: a -> bool */` does not narrow. Write `a is T` only if the function returns `true` *exactly* for values of type `T` — the else-branch assumes the argument is **not** a `T`.

What each branch gets:

- **then**: the argument is narrowed to `T`.
- **else**: `T` is excluded (`a is string` excludes `string`; `a is { f: any, ... }` excludes values with `f`).

A parameter can take a predicate whose `T` is a type variable, which then stands for what the argument asserts (`any` for a plain `a -> bool`). `builtins.filter` and `lib.filter` use this to narrow the elements they keep:

```nix
builtins.filter :: (a -> a is t) -> [a] -> [a & t]

map (d: d.rename) (lib.filter (d: d ? rename) deps)       # each d has `rename`
lib.concatStrings (builtins.filter (s: s != null) parts)  # no null left
```

### Conditional library functions

Several nixpkgs `lib` functions take a boolean guard as their first argument and only evaluate the second argument when the guard is true. Tix recognizes these and applies narrowing to the guarded argument:

```nix
{ x }:
let
  # x.name is safe — tix narrows x to non-null in the second argument
  name = lib.optionalString (x != null) x.name;
in name
```

Recognized functions:
- `lib.optionalString` / `lib.strings.optionalString`
- `lib.optionalAttrs` / `lib.attrsets.optionalAttrs`
- `lib.optional` / `lib.lists.optional`
- `lib.optionals` / `lib.lists.optionals`
- `lib.mkIf`

The detection is name-based, so `lib.strings.optionalString`, `lib.optionalString`, and a bare `optionalString` from `with lib;` or `inherit (lib) optionalString;` are all recognized. A function defined in the same file (`optionalString = c: s: s;`, or a field of an attrset literal) is not: its name proves nothing about what it does. The same holds for `lib.*.isString`-style predicates, which are otherwise matched by name; a local one narrows only through its inferred type.

## Row polymorphism (open attrsets)

Functions that access attrset fields get inferred types that are open — they accept any attrset that has the required fields.

```nix
# getName :: { name: a, ... } -> a
getName = x: x.name;

# works on any attrset with a `name` field
getName { name = "alice"; age = 30; }  # "alice"
getName { name = 42; extra = true; }   # 42
```

The `...` in the inferred type means "and maybe other fields." This is how Nix's pattern destructuring works too:

```nix
# greet :: { name: string, ... } -> string
greet = { name, ... }: "hello ${name}";
```

## Select with default (`or`)

`e.a or d` is `d` whenever `e.a` is missing, including when `e` (or any step of a longer path) is not an attrset: `null.a or 1` is `1`. So `or` accepts any value; the param shows the shape it reads, unioned with `~{ ... }` (any non-attrset):

```nix
# v :: { type?: a, ... } | ~{ ... }
typeOf = v: v.type or null;

typeOf { type = "x"; }   # "x"
typeOf "str"             # null
```

Likewise `e ? a` accepts any value (`null ? a` is `false`).

## Optional fields (pattern defaults)

When a lambda pattern has fields with defaults (`? value`), those fields are marked as optional in the inferred type. Callers can omit optional fields without triggering a missing-field error.

```nix
# mkGreeting :: { greeting?: a = string, name: b } -> string
mkGreeting = { name, greeting ? "hello" }: "${greeting} ${name}";

mkGreeting { name = "alice"; }                    # "hello alice"
mkGreeting { name = "bob"; greeting = "hey"; }    # "hey bob"
```

Optional fields are shown with a `?` suffix, followed by `= D` for the default's type. The default applies only where a call omits the field; a passed value never mixes with it:

```nix
# f :: { x?: a = null } -> a
f = { x ? null }: x;

f { }          # null
f { x = 1; }   # int, not int | null
```

A closed record whose field is optional may lack it, so it doesn't fit where the field is required: `{ a?: int }` is not a `{ a: int }`, and `/** type: f :: { a?: int } -> int */ f = { a }: a;` is an error. An open record (`{ a?: int, ... }`) is accepted, like an open record that doesn't list `a`.

Through an `@` binding, a defaulted field reads as passed: in `{ name ? "x" }@args: args.name`, `args.name` is the passed `name`, and callers must pass it (Nix throws on `args.name` otherwise). The inferred type is `{ name: a } -> a`.

The default is checked once, where it is written, against how the body uses the field. An error there is not repeated at each call that omits the field. A default that never returns (`throw "…"`, `assert false; e`) marks a field callers must pass, and fits any use. A default of a [context](./configuration.md#what-contexts-do) arg (`config ? { }` in a NixOS module) is not checked: the context always passes the arg.

Required fields (no default) still produce an error if omitted:

```nix
# This is fine — `y` is optional:
({ x, y ? 0 }: x + y) { x = 1; }    # 1

# This errors — `y` is required:
({ x, y }: x + y) { x = 1; }         # error: missing field `y`
```

## Attrset merge (`//`)

The merge operator produces a type that combines both sides. The right side wins for overlapping fields.

```nix
base = { a = 1; b = "two"; };
override = { b = 3; c = true; };
merged = base // override;
# merged :: { a: int, b: int, c: bool }
```

## Operator overloading

`+` is overloaded across several types:

| Left | Right | Result |
|------|-------|--------|
| `int` | `int` | `int` |
| `float` | `float` | `float` |
| `string` | `string` | `string` |
| `path` | `path` | `path` |
| `path` | `string` | `path` |
| `string` | `path` | `string` |

A record with `outPath` or `__toString` (a derivation, a flake input) counts as a `string` on the left of `+`, and so does an open record, which may have them. Other arithmetic operators (`-`, `*`, `/`) work on `int` and `float`.

Comparisons (`<`, `<=`, `>`, `>=`) take two numbers (`int` and `float` mix), two strings, two paths or two lists, compared elementwise.

An operand that can be one of several types, such as an `if`/`else`, is checked for each: `c: (if c then 1 else 2.0) + 1` is `bool -> int | float`, and an invalid member is an error. `//` treats a union of records the same way.

When the types are still polymorphic (e.g. in a generic function), resolution waits until they are known. A `+` whose operands never become known shows as `Add(a, b)`; it resolves wherever the function is used, in other files too:

```nix
add = a: b: a + b;   # add :: a -> b -> Add(a, b)
add 1 2              # int
add "x" "y"          # string
```

`Add(a, b)` can be written in annotations. A `+` with a number operand shows as `number`, and `-`, `*`, `/` always do.

## Let polymorphism

Bindings introduced with `let` are generalized — they can be used at different types in the body.

```nix
let
  id = x: x;
in {
  a = id 1;       # int
  b = id "hello";  # string
}
```

Each use of `id` gets a fresh instance of its type, so `id` can be applied to both `int` and `string` without conflict. Operators the binding leaves unresolved (`+`, `//`, `<`) resolve at each use, as they do for an imported function:

```nix
let
  merge = a: b: a // b;
in [ (merge { x = 1; } { y = "s"; }) (merge { z = true; } { }) ]
# [{ x: int, y: string } | { z: bool }]
```

Hover and inlay hints show a function's own parameters at their generic type: in `let f = a: b: a + b; in f 1 2`, `a` shows as `a`, not as the `int` passed at the call.

## Recursive bindings

Tix handles recursive and mutually recursive definitions by analyzing dependency structure and inferring each group together.

```nix
let
  fib = n: if n < 2 then n else fib (n - 1) + fib (n - 2);
in fib 10
# fib :: int -> int
```

## Builtins

Tix knows the types of ~70 Nix builtins, declared in [`builtins.tix`](https://github.com/JRMurr/tix/blob/main/crates/lang_check/src/builtins.tix). Every use, including through `with builtins;`, gets its own instance. Some examples:

```
builtins.map       :: (a -> b) -> [a] -> [b]
builtins.filter    :: (a -> a is t) -> [a] -> [a & t]
builtins.head      :: [a] -> a
builtins.attrNames :: (r & { ... }) -> [Keys(r)]
builtins.length    :: [a] -> int
builtins.typeOf    :: a -> string
```

Unknown builtins get a fresh type variable — they won't cause errors, but they won't provide type information either.

## Unknown types (`?`)

When a binding's entire type is unconstrained, tix displays it as `?` instead of a letter:

```
craneLib :: ?              # unconstrained — entire type is unknown
id :: a -> a               # compound type — letters preserved
const :: a -> b -> a       # compound type — all params get letters
```

Lambda parameters always keep letter names since they represent genuine polymorphism. Other bindings (let, attrset fields) show `?` when their entire inferred type is a single unconstrained variable.
