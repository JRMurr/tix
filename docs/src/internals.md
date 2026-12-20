# Internals

This section covers implementation details for contributors and anyone curious about how tix works under the hood. None of this is needed to use tix effectively.

## Workspace crates

Six crates under `crates/`, listed in pipeline order:

| Crate | Role |
|-------|------|
| `lang_ast` | Parse Nix via rnix, lower to Tix AST, name resolution, SCC grouping |
| `lang_ty` | Type representation: `Ty<R, VarType>` during inference, `SNode` for canonical types, `OutputTy` for display |
| `comment_parser` | Parse type annotations from doc comments and `.tix` stub files |
| `lang_check` | SimpleSub type inference engine — the core of the project |
| `lsp` | LSP server: hover, completions, go-to-def, diagnostics, rename, etc. |
| `cli` | CLI entry point, project-level batch checking |

## Pipeline overview

Type-checking a Nix file flows through six phases:

```mermaid
flowchart TD
    subgraph lang_ast
        A[Nix source] --> B["① Parse & lower
        rnix CST → Tix AST (Expr/Name arenas)
        + source maps (AstPtr ↔ ExprId)"]
        B --> C["② Name resolution
        scope tree, reference → definition"]
        C --> D["③ SCC grouping
        Tarjan's on binding dependency graph"]
    end

    subgraph lang_check
        D --> E["④ Type inference
        a. Pre-allocate TyIds for all names/exprs
        b. Apply stub/annotation types
        c. Per SCC: infer → constrain → extrude
        d. Infer root expression"]
        E --> F["⑤ Canonicalize
        Ty‹TyId› → SNode (polarity-aware) → OutputTy"]
    end

    F --> G["⑥ Output
    CLI prints types / LSP serves requests"]
```

### Phase 1: Parse & lower

**Entry:** `lang_ast::module_and_source_maps(db, file)`

Nix source is parsed by [rnix](https://github.com/nix-community/rnix-parser) into a Rowan CST, then lowered to Tix's own AST. The AST uses arena allocation — every expression and name gets an `ExprId` / `NameId` index into flat vectors. A bidirectional `ModuleSourceMap` links AST nodes back to source positions for LSP features and error reporting. Doc comments are gathered during lowering and inline type aliases (`type Foo = ...;`) are extracted.

### Phase 2: Name resolution

**Entry:** `lang_ast::name_resolution(db, file)`

Two sub-phases:

1. **Scope building** — walks the AST to create a scope tree. Each `let`, recursive attrset, and lambda introduces a scope with its defined names. `with` expressions create special scopes that defer lookup to the environment value.
2. **Reference resolution** — for each `Expr::Reference`, looks up the name through ancestor scopes. Results are one of: a local definition (`NameId`), a builtin (e.g. `null`, `map`), a `with`-environment lookup, or unresolved. A reverse index (`NameId → Vec<ExprId>`) is also built for find-references / rename.

### Phase 3: SCC grouping

**Entry:** `lang_ast::group_def(db, file)`

Builds a dependency graph between bindings (which name references which other name) and runs Tarjan's algorithm to compute strongly connected components. Each SCC becomes a `DependentGroup` — a set of mutually-recursive definitions that must be inferred together. Non-recursive bindings get their own single-element group. Groups are topologically sorted so each group is inferred only after its dependencies.

### Phase 4: Type inference

**Entry:** `lang_check::check_file(db, file)`

This is where SimpleSub runs. The main orchestrator (`CheckCtx::infer_prog_partial`) proceeds in stages:

**Pre-allocation.** A fresh `TyId` is allocated for every name and expression in the module upfront. This lets recursive definitions reference types before they're fully inferred.

**Stub application.** If the entry expression is a lambda with doc-comment annotations (e.g. `/** type: lib :: Lib */`), those types are applied to the parameter slots before inference begins, so they flow into all downstream bindings.

**Per-SCC iteration.** For each group:

1. **Enter a new binding level** for let-polymorphism. Groups run before the bindings that enclose them, so a group nested in another binding's value gets a deeper level (one per enclosing binding): the enclosing function's params stay below it and are shared, not quantified. A variable that becomes part of a lower-level variable's bounds (`arg` in `g: let f = m: g (if c then 1 else m); in f`, from `g <: arg -> res`) is lowered to that level, so it is shared too; for an enclosing param not inferred yet, this happens when the param gets its level.
2. **Infer each definition** via `infer_expr` — a single-pass walk over the AST that allocates type variables and calls `constrain(sub, sup)` inline as it discovers subtyping relationships.
3. **Resolve deferred constraints** — overloaded operators (`+`, `*`, etc.), `with`-environment lookups, and attrset merges are resolved once enough type information has accumulated.
4. **Generalize** — the name's type is recorded with its group's level. Each reference copies the variables at or above that level, with both bound sets (SimpleSub's `freshenAbove`), and links the original to the copy so types that reach the original later through a shared variable reach every copy.

**Root inference.** The module's entry expression is inferred and any remaining pending constraints are resolved.

### Phase 5: Canonicalization

**Entry:** `Collector::finalize_inference()`

Converts the internal bounds-based representation (`Ty<TyId>`) to a canonical `SNode` tree, where an imported type stays a reference (`Import`) to its scheme. This is polarity-aware:

- **Positive positions** (outputs, covariant) — a variable expands to the union of its lower bounds. A variable bounded by `{int, string}` becomes `int | string`.
- **Negative positions** (inputs, contravariant) — a variable expands to the intersection of its upper bounds.

Negation types are normalized using Boolean algebra (De Morgan, double-negation elimination, contradiction/tautology detection). The file's signature stays in `SNode` form, as the scheme importers read. Every `NameId` and `ExprId` type is rendered (`lang_ty::Renderer`) to a display `OutputTy`, its imports copied in, for the `InferenceResult`.

### Phase 6: Output

The CLI prints binding types and the root expression type. The LSP serves the `InferenceResult` to power hover, completions, diagnostics, inlay hints, and other features.

## Cross-file inference

When a file contains `import ./other.nix`, tix resolves it demand-driven:

1. **Import table** — lowering records every literal import site (`import`, `builtins.import`, `callPackage`, annotation `import("..").T` and `typeof import(..)`); `lang_check::imports::import_table` resolves them to canonical paths (a directory means its `default.nix`). `tix check`, `tix inspect` and the LSP all consume this table. Dynamic imports (where the path is computed) remain unconstrained.
2. **Demand-driven analysis** — when file A imports file B, B is inferred first (with cycle detection). In `tix check`, an `InferenceCoordinator` manages this and runs files in parallel via rayon; the LSP uses the salsa `file_signature` query instead (see [LSP architecture](#lsp-architecture)).
3. **Type integration** — a file's exported type is a `Scheme` (`lang_ty/src/scheme.rs`): its root `SNode` with the per-node caches importers need (variable occurrences, mapper locals), compared by a 128-bit structural fingerprint. A recursive alias in it is kept as a back-edge (`Rec`) to the enclosing alias, which importers follow, so `pkgs.pkgs.hello` is still a `Derivation`. The importer wraps the scheme in a `Ty::Frozen` — a single TyId that lazily materializes parts on demand. When the importer accesses `lib.strings`, only that field's type is interned; the other 493 fields remain frozen. This prevents O(N) TyId allocations for large imports. Each import site, context arg and instantiation is an *instance*: all parts materialized from it (fields, a function's param and body) share its type variables, created only when a constraint reaches them. In the importer's types an import stays a reference (`Import`) to the imported type, with a *slot*: references with the same slot share the instance's variables. Parts holding variables the importer materialized are rebuilt, each such variable shown as what the importer bound it to. Exporting an import therefore costs the parts it materialized, not the size of the imported type; displaying it copies in what the display reaches. An import re-exported by the imported file is an `Import` inside it, with an instance of its own once materialized. Hover and signature help at a reference show the instance: `lib.id` applied to `1` shows `int -> int`. For `callPackage ./file.nix {}` patterns, tix recognizes the convention and peels the outer lambda layer.

In `tix check`, files outside the checked set (e.g. transitive nixpkgs imports) get `⊤` ([E013](./diagnostics/e013.md)) — inference stays local to the project boundary. The LSP infers any import target on disk.

### Layered inference in `tix check`

In batch mode (`tix check`), files are inferred in topological layers based on their import dependencies:

1. **Import scanning** — during Phase 1 (sequential prepare), each file's import targets are scanned to build a file-level dependency graph.
2. **SCC computation + layering** — Tarjan's algorithm computes strongly-connected components (SCCs), then a condensation DAG is topologically sorted into layers. Layer 0 contains leaf files (no in-project dependencies); each subsequent layer depends only on prior layers.
3. **Layer-by-layer inference** — files within each layer run in parallel via rayon. Dependencies from prior layers have their signatures cached in the `InferenceCoordinator`, so imports resolve to real types instead of `⊤`.
4. **Fixpoint iteration for cyclic SCCs** — files in non-trivial SCCs (mutual imports) are re-inferred until their signatures stabilize (up to 4 rounds). In round 1, intra-SCC imports get `⊤`; in subsequent rounds, they get the prior round's inferred types. This gives real types across cycle edges. Convergence is checked by comparing signature fingerprints.
5. **Reference-counted eviction** — after each layer, signatures whose importers have all been processed are evicted from the cache, keeping memory bounded to the dependency "frontier" rather than the entire project.

## Stub integration

`.tix` stub files provide types for code that can't be inferred (nixpkgs lib, etc.). The `TypeAliasRegistry` in `aliases.rs` loads stubs from three sources:

1. **Built-in stubs** (`stubs/lib.tix`) — shipped with tix, covering core nixpkgs lib functions.
2. **Project stubs** — loaded from `--stubs` CLI flags or `tix.toml` config.
3. **Inline aliases** — `type Foo = ...;` declarations in doc comments, merged into the registry during inference.

Top-level `val` declarations (e.g. `val mkDerivation :: ...`) provide types for unresolved names automatically — no annotation needed. Module blocks (`module lib { ... }`) auto-generate a capitalized type alias (`Lib`) for use in doc-comment annotations.

## Type theory background

### What SimpleSub gives us

Most type inference algorithms make you choose: you can have **subtyping** (like TypeScript, where `int` is assignable to `int | string`) or you can have **full inference** (like ML/Haskell, where the compiler figures out all the types). SimpleSub gets both.

Concretely, tix's type system provides:

- **Type inference** — types are inferred from usage, not declared. You write `x: !x` and tix infers `bool -> bool`.
- **Subtyping** — a `{ name: string, age: int }` can be passed where `{ name: string, ... }` is expected. A function returning `int` can be used where `int | string` is expected. Types have a natural "is-a" relationship.
- **Parametric polymorphism** — a function like `id = x: x` gets a generic type `a -> a` that works for any type, not a single concrete type.
- **Let generalization** — each `let` binding gets its own polymorphic type, so `id` can be applied to both `int` and `string` in the same scope without conflict.
- **Union and intersection types** — `if cond then 1 else "hi"` is `int | string` (a union). A function parameter constrained to be both a number and a string gets an intersection type, which simplifies to `never` (uninhabited) — indicating a type error.
- **Row polymorphism** — `getName = x: x.name` accepts any attrset with a `name` field. The type is `{ name: a, ... } -> a` — the `...` means "other fields are allowed."

The key insight of SimpleSub is that subtyping constraints can be recorded as bounds on type variables (lower bounds for what flows *in*, upper bounds for what flows *out*) and resolved lazily during canonicalization. This avoids the complexity of traditional constraint solvers while keeping inference complete.

Tix extends SimpleSub with [Boolean-Algebraic Subtyping](https://github.com/fo5for/sebas) (BAS) from Chau & Parreaux (POPL 2026), which adds negation types (`~null`, `~string`) for type narrowing in conditional branches.

For the full theory, see Parreaux's [The Simple Essence of Algebraic Subtyping](https://lptk.github.io/programming/2020/03/26/demystifying-mlsub.html) (ICFP 2020).

### Key design decisions

- **Bounds-based variables, not union-find**: type variables store upper/lower bounds; `constrain(sub, sup)` propagates bounds inline (no separate solve phase).
- **Local bindings are instantiated lazily**: a generalized let or rec binding is canonicalized into a scheme at its first use, and each reference is a fresh instance of it, materialized only as far as the use needs (as imported files are). Variables of the enclosing scope stay shared by every use.
- **Extrude for the rest**: a reference without a scheme (a context arg) copies the variables at or above its level to fresh variables at the current level, with both bound sets; the original is linked to each copy. Copies skip those links, so use sites don't feed each other.
- **Three type representations**: `Ty<R, VarType>` during inference (includes `Neg`, `Inter`, `Union` for narrowing); `SNode` after canonicalization (has Union/Intersection/Neg, and `Import` for imported types), the form of exported schemes; `OutputTy` for display, rendered from `SNode` with imports inlined.
- **Polarity-aware canonicalization**: positive positions expand to union of lower bounds; negative positions expand to intersection of upper bounds.
- **SCC grouping**: mutually recursive bindings are grouped into strongly connected components and inferred together. Each SCC is fully inferred before moving to the next.
- **Deferred overload resolution**: operators like `+` are resolved after the SCC group is fully inferred, when more type information is available.
- **Salsa** for incremental computation (query caching in the LSP).

## How narrowing works

Narrowing uses first-class intersection types during inference (following the [MLstruct approach from OOPSLA 2022](https://infoscience.epfl.ch/record/299030)). When `isString x` is the condition:

- **Then-branch**: x gets type `α ∧ string` (an intersection of the original type variable with string)
- **Else-branch**: x gets type `α ∧ ~string` (intersection with negation)

These intersection types are structural — they flow through constraints, extrusion, and generalization like any other type. This means narrowing information survives let-polymorphism:

```nix
let f = x: if isNull x then 0 else x; in f
# f :: a -> int | ~null
# The ~null constraint on the else-branch's x is preserved
```

When a narrowed type like `α ∧ ~null` flows into a function that expects `string`, the solver applies variable isolation (the "annoying" constraint decomposition from MLstruct): `α ∧ ~null <: string` becomes `α <: string | null`, correctly constraining α without losing the negation information.

### Negation normalization

Negation types are normalized during canonicalization using standard Boolean algebra rules:

- **Double negation**: `~~T` simplifies to `T`
- **De Morgan (union)**: `~(A | B)` becomes `~A & ~B`
- **De Morgan (intersection)**: `~(A & B)` becomes `~A | ~B`
- **Contradiction**: `T & ~T` or `string & int` in an intersection is detected as uninhabited and displayed as `never`
- **Tautology**: `T | ~T` in a union is detected as universal and simplifies to `any` (the top type)
- **Redundant negation**: `{name: string} & ~null` simplifies to `{name: string}` (attrsets are inherently non-null)
- **Union absorption**: `{...} | {x: int, ...}` simplifies to `{...}` — an open attrset with fewer required fields subsumes more specific open attrsets
- **Intersection factoring**: `(A | C) & (B | C)` simplifies to `C | (A & B)` — shared members across all union terms are factored out using the distributive law

A file's exported signature, which importers check against, skips the display-only steps: it keeps intersections unfactored and keeps a narrowed variable (`a & ~null`) that links a function's input to its output.

### Type variable simplification

Binding and function types are canonicalized with co-occurrence analysis, so a variable linking a function's input to its output survives: `v: [v.a 3]` is `{ a: a, ... } -> [a | int]`, and `x: i x` with `val i :: r -> r` is `a -> a`. They are then simplified before display (SimpleSub §4.2, `lang_ty/src/simplify.rs`):

- **Polar variables**: a variable that occurs only in inputs or only in outputs is dropped.
- **Co-occurring variables**: variables that always occur together in the same input intersections (or output unions) merge. `(a & b) -> { x: a, y: b }` displays as `a -> { x: a, y: a }`; the two types are equivalent.
- **Sandwiched variables**: a variable that always sits beside the same type `T`, as `a & T` in inputs and `a | T` in outputs, is dropped. `(a & bool) -> a | bool` displays as `bool -> bool`.
- Variables inside an alias (`Lib`) are not shown, so they don't count.

A narrowed variable in an output shows as its narrowed type: `x: if x == true then x else 1` is `a -> bool | int`.

## LSP architecture

### Salsa database and main loop

All analysis lives in a [salsa](https://github.com/salsa-rs/salsa) database (`lsp/src/db/`): file texts and configuration are inputs; parsing, lowering, import resolution, file signatures (exported types, for importers), full checks (open files only) and diagnostics are memoized queries. An edit re-runs exactly the queries whose inputs changed, through any chain of imports, and stops where a result comes out equal (e.g. an edit that leaves a file's exported type unchanged).

Import cycles use salsa's fixpoint iteration, like the coordinator's cyclic SCCs: the first round sees the back edge as `⊤`, later rounds the previous round's signatures, until they stop changing (up to 4 rounds, then `⊤`). A file importing itself sees itself as `⊤` without iterating: its type would grow every round.

The server (`lsp/src/server/`) follows rust-analyzer and ty: an `lsp-server` connection and one main thread that owns the database. Notifications that change inputs (`didOpen`, `didChange`, `didClose`, watched files, configuration) are applied on the main thread. Requests run on a worker pool, each against a clone of the database; hover, completion, signature help and document highlight have their own worker so they never queue behind a slow check. Completion queues the check of the newest text on the pool and waits for it at most 150 ms, then answers from the file's last complete check. Diagnostics for all open files are computed by one job 50 ms after the last input change and published when they changed.

### Cancellation

Writing an input cancels every query running on a database clone: salsa unwinds it with `salsa::Cancelled` and the write waits until the clones are dropped. Inference polls for this through its cancel hook (`CheckBuilder::cancel_check`), between SCC groups and bindings, every few thousand `constrain` calls, and during canonicalization, so cancellation takes effect within milliseconds. Lowering polls the same hook in its comment walks, per expression, and between phases; only rnix's parse can't be interrupted (0.5 s in a release build for nixpkgs' 16 MB `hackage-packages.nix`). A cancelled request is retried on the new state if it is cheap to redo (hover, completion, semantic tokens, inlay hints, signature help, document highlight) and otherwise answered with `ContentModified`. A panicking handler is answered with `InternalError`; the server keeps running. `$/cancelRequest` is answered with `RequestCancelled`.

Only query reads notice a pending write, so a request handler runs in two phases: it reads what it needs from queries (the outputs are `Arc`s, so nothing big is copied), then the scheduler drops its database clone and runs the feature code on that data. Slow feature code never delays an edit. Cross-file handlers (go to definition, references, rename, workspace symbols) read other files only through queries, so a write cancels them between files.

### Memory

What stays in memory, from largest to smallest:

- **Open files**: parse tree, lowered module and source map, and the full check result. Closing a file frees its check result right away; at most 16 check results stay memoized, and completion keeps the last complete check of at most 16 files. An open file's exported type comes from its full check, so an open file imported by another open file is inferred once.
- **Import closure**: one exported type (`Scheme`) per file reached through imports. Schemes are compacted and drop their hash-consing index; a re-exported import stays a reference (`Import`) to the import's scheme, not a copy. Salsa compares schemes by fingerprint, so an unchanged exported type costs one 128-bit compare. A closed file's syntax is lowered without memoizing (`with_module`), so it is freed once its signature exists; salsa's LRU only evicts at the next revision, too late to bound the peak of a first open.
- **Workspace index**: per `[project] includes` file, only its import paths and symbol list (for references, rename and workspace symbols). Like import targets, closed files are lowered without memoizing: indexing nixpkgs' 41k `pkgs/` files holds about 250 MB.

`--mem-limit` bounds RSS during inference (E008 when exceeded). The binary uses jemalloc, which returns freed memory to the OS more readily than glibc malloc. `tix.debug.memory` reports memo counts per query.

## Key source files

| File | Role |
|------|------|
| `lang_ast/src/lib.rs` | Module, Expr, AST arena types |
| `lang_ast/src/lower.rs` | rnix CST → Tix AST lowering |
| `lang_ast/src/nameres.rs` | Scope analysis, name resolution, SCC grouping |
| `lang_ast/src/narrow.rs` | Guard recognition, NarrowPredicate enum |
| `lang_ty/src/lib.rs` | `Ty<R, VarType>` and `OutputTy` type definitions |
| `comment_parser/src/tix_decl.pest` | `.tix` file grammar |
| `lang_check/src/lib.rs` | `check_file` entry point, `InferenceResult` |
| `lang_check/src/infer.rs` | Orchestration, SCC iteration, extrude, generalization |
| `lang_check/src/infer_expr.rs` | Single-pass AST inference walk |
| `lang_check/src/constrain.rs` | Core subtyping constraint function |
| `lang_check/src/collect.rs` | Canonicalization from bounds to OutputTy |
| `lang_check/src/storage.rs` | Bounds-based type variable storage |
| `lang_check/src/builtins.rs`, `builtins.tix` | Builtin types, declared in `.tix` syntax and interned per reference |
| `lang_check/src/aliases.rs` | TypeAliasRegistry (loads stubs, resolves aliases) |
| `lang_check/src/imports.rs` | Import scanning, demand-driven cross-file resolution |
| `lang_check/src/coordinator.rs` | Concurrent multi-file inference coordinator (`tix check`) |
| `lsp/src/db/` | Salsa database: inputs, syntax, signature, check and diagnostics queries |
| `lsp/src/server/` | Main loop, worker scheduler, request handlers |

## References

- Parreaux, [The Simple Essence of Algebraic Subtyping](https://lptk.github.io/programming/2020/03/26/demystifying-mlsub.html) (ICFP 2020) — the core type system
- Parreaux & Chau, [MLstruct](https://infoscience.epfl.ch/record/299030) (OOPSLA 2022) — negation types and pattern matching
- Chau & Parreaux, [Simple Essence of Boolean-Algebraic Subtyping](https://github.com/fo5for/sebas) (POPL 2026) — BAS reference implementation
- See `docs/internal/narrowing-design.md` for full narrowing design rationale
