# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What is Tix?

Tix is a type checker for the Nix language, implementing MLsub/SimpleSub — an extension of Hindley-Milner with subtyping, union types, and intersection types. Based on Parreaux's [The Simple Essence of Algebraic Subtyping](https://lptk.github.io/programming/2020/03/26/demystifying-mlsub.html) (ICFP 2020).

## Build & Test Commands

Tests use `cargo nextest` (available in the nix devShell). Use `--failure-output immediate --success-output never` for clean CI-friendly output.

```bash
cargo build                          # Build all crates
cargo nextest run                    # Run all unit tests
cargo nextest run -p lang_check      # Test a specific crate
cargo nextest run -E 'test(test_name)'  # Run a single test by name
cargo nextest run -p cli --run-ignored only -E 'test(nixpkgs_lib)'  # Run ignored integration test
dev stubs                            # Build generated stubs to ./.stubs; the LSP e2e test on real NixOS stubs runs only when they exist (or TIX_BUILTIN_STUBS is set)
cargo run --bin tix -- inspect test/basic.nix  # Type-check a Nix file
cargo run --bin tix -- inspect test/basic.nix --format json  # JSON output for CI/tools
cargo fmt                            # Format (uses .rustfmt.toml)
cargo clippy                         # Lint
./scripts/pbt.sh                     # Property-based tests (50k cases default)
./scripts/pbt.sh 100000              # PBT with custom case count
HEGEL_TEST_CASES=1000 cargo nextest run -E 'test(hegel_tests)'  # hegel tests only, custom case count
./scripts/cov.sh                     # Coverage report (cargo-tarpaulin)
cargo bench -p lang_check            # divan benches: annotations + pipeline stages/inference micro-cases + mapped-type programs (src/stress_programs.rs, also the scaling guard test)
cargo build --features dhat-heap      # Build with heap profiler
dev lsp-mem                          # tix lsp RSS opening nixpkgs files (scripts/lsp-mem.py)
dev lsp-mem --base main              # same, plus main built in a worktree, for comparison
dev lsp-stress                       # tix lsp latency/RSS: generated project using mapped-type helpers vs plain (scripts/lsp-stress.py)
dev bombadil                         # Bombadil drives Helix + tix lsp with random edits (tools/bombadil)
dev bombadil tools/bombadil/fixtures/chain --time-limit 10m --exit-on-violation
nix build .#                         # Build with nix
tixc test/basic.nix             # Type-check a local .nix file
tixc nixpkgs:lib/strings.nix    # Type-check a nixpkgs file (requires nix)
tixc --release test/basic.nix   # Type-check with release build
tixc --release --time nixpkgs:lib/strings.nix --timing  # Release + RSS tracking
nixpkgs-test                                  # Run tix on ALL of nixpkgs (parallel, requires nix)
nixpkgs-test lib/                             # Check only lib/ subdirectory
nixpkgs-test pkgs/                            # Check only pkgs/ subdirectory
nixpkgs-test --release --timing lib/ nixos/   # Check lib/ + nixos/ with timing
nixpkgs-test --format human lib/             # Human-readable output (default: json)
nixpkgs-test -j 4                            # Custom thread limit
```


When debugging, always use `tixc` (available in the nix devShell) — it is safe to run and does not need permission. All commands must start with `tixc` so the Bash permission rule matches:
```bash
tixc test/basic.nix             # local file
tixc nixpkgs:lib/strings.nix    # nixpkgs subpath
```

`nixpkgs-test` defaults to `--format json` and sends all status messages to stderr, so stdout is clean JSON. Pipe to a file and use `jq` to inspect results efficiently:

```bash
nixpkgs-test lib/ > /tmp/results.json         # Capture JSON output
jq '.summary' /tmp/results.json               # Quick summary (files_checked, errors, warnings)
jq '.files[].file' /tmp/results.json          # List files with diagnostics
jq '.files[] | select(.diagnostics | length > 0)' /tmp/results.json  # Files with issues
jq '.files[] | select(.file | test("strings"))' /tmp/results.json    # Filter by filename
```

**Note:** `tixc` and `nixpkgs-test` are Nix-built scripts (defined in `nix/scripts.nix`). The devShell caches them, so if you edit `nix/scripts.nix`, use `nix run .#tixc -- <args>` to test your changes immediately without waiting for direnv to reload.

### Profiling with stubs

To profile realistic workloads, build the full stubs from the flake and point `TIX_BUILTIN_STUBS` at them:

```bash
nix build .#stubs
export TIX_BUILTIN_STUBS="$(readlink result)"

# Wall-clock timing + RSS per phase
tixc --timing test/basic.nix
tixc --timing nixpkgs:lib/strings.nix

# Heap profiling (produces dhat-heap.json in cwd)
cargo build --features dhat-heap
TIX_BUILTIN_STUBS="$(readlink result)" target/debug/tix inspect test/basic.nix
# View at https://nnethercote.github.io/dh_view/dh_view.html
```

## Must Do

- Whenever you fix a bug add a regression test for it
- When changing user-facing behavior (new features, changed semantics, new CLI flags, new LSP capabilities, etc.), update the relevant pages in `docs/src/`. The mdbook is the primary user-facing documentation. Check `docs/src/SUMMARY.md` for the page list.
- If you update `stubs/lib.tix` make sure its through updating `scripts/gen_lib_stubs.py` so if re-run the fix always is applied
- After big changes (inference, constrain, extrude, canonicalization, type representation), check memory and perf against the pre-change revision: `dev lsp-mem --base <rev>` (peak RSS on all-packages.nix varies ~5% between runs; repeat before trusting a delta), `dev lsp-stress` on both binaries, and the scaling guard test. Report the numbers

## Workspace Crates

Crates under `crates/`, listed in pipeline order:

| Crate | Role |
|-------|------|
| `lang_ast` | Parse Nix via rnix, lower to Tix AST, name resolution, SCC grouping |
| `lang_ty` | Type representation: `Ty<R, VarType>` for inference, `SNode` for canonical (scheme) types, `OutputTy` for display |
| `comment_parser` | Parse type annotations from doc comments (pest grammar) |
| `lang_check` | SimpleSub type inference engine — the core of the project |
| `project` (`tix_project`) | Shared by CLI and LSP: `tix.toml` config, context resolution, diagnostic filter, stub loading, stub generation (`gen_stubs`, `store_stubs`) |
| `lsp` | LSP server: hover, completions, go-to-definition, references, rename, signature help, inlay hints, diagnostics, code actions, document symbols, workspace symbols, semantic tokens, selection range, document highlight, document links, formatting |
| `cli` | Binary entry point: `tix check`/`inspect`/`stubs`; depends on `lsp` only to run `tix lsp` |
| `repo_check` | `tix-repo-check`: runs tix over pinned repos and diffs results |

## Architecture & Pipeline

```
Nix source → [lang_ast::lower] Parse with rnix → Tix AST
           → [lang_ast::nameres] Name resolution + scope analysis
           → [lang_ast::compute_group_def] SCC grouping for mutual recursion
           → [lang_check] Type inference (entry point)
               ├─ Pre-allocate TyIds for all names/expressions
               ├─ Per SCC group:
               │   ├─ [infer_expr] Single-pass AST walk, constrain() inline
               │   ├─ [constrain] Directional subtyping constraint recording
               │   │   └─ [solve] Set operations (∧ left, ∨ right, ¬) by normal forms
               │   ├─ Resolve deferred overloads/merges
               │   └─ [extrude] Level-based generalization
               └─ [collect::Collector] Canonicalize to SNode; render to OutputTy
           → CLI prints bindings and root type
```

### Key design decisions

- **Bounds-based variables, not union-find**: type variables store upper/lower bounds; `constrain(sub, sup)` propagates bounds inline (no separate solve phase).
- **Local bindings are schemes, like imports**: a reference to a generalized let/rec binding is a frozen instance of its canonical scheme (`build_local_scheme`, built at the first use; vars of the enclosing scope stay shared via `LocalScheme::outer`), materialized only where a use reaches it. See `docs/internal/local-schemes.md`. Extrusion remains for context args: a reference copies the variables at or above the scheme's level (`PolyTy`) to fresh variables with both bound sets, and links original <: copy; copies skip those links. Nested groups get deeper levels so enclosing params stay shared.
- **Three type representations**: `Ty<R, VarType>` during inference (includes `Neg`, `Inter`, `Union` for narrowing, `Named` for alias tracking); `SNode` after canonicalization (has Union/Intersection/Neg/Named, and `Import` for imported types), the form of schemes; `OutputTy`, the display form: `SNode` without `Import`, rendered by `lang_ty::Renderer` (`render.rs`), which inlines imports.
- **Named is fully transparent**: `Named(name, inner)` is semantically identical to `inner`. Constrain unwraps it, extrude re-wraps it, canonicalize converts it to `SNode::Named`. Alias names flow structurally through the type system — no side-channel needed.
- **Set operations solve by normal forms**: `constrain` handles structural pairs itself; a constraint with `∧` on the left, `∨` on the right or `¬` becomes `nf(S) ∧ ¬nf(T)` in DNF (`nf/`), each conjunct emptied by isolating a variable (MLstruct) or checked per head (`solve.rs`). No member routing. See `docs/internal/bas-solver-design.md`.
- **Annotations are declared types**: a binding checks `inferred <: declared` (`bind_annotated` in `annotations.rs`) and references see the declared type. Lambda params equate with theirs. Intersections of functions are display-only.
- **Polarity-aware canonicalization**: positive positions expand to union of lower bounds; negative positions expand to intersection of upper bounds.
- **Overload resolution is deferred**: operators like `+` and `*` are resolved after the SCC group is fully inferred.
- **Exported types are schemes**: `lang_ty::Scheme` (`scheme.rs`) holds a file's exported `Owned<SNode>`, its per-node occurrence/mapper-local caches and a 128-bit fingerprint (salsa and coordinator equality). `SchemeRef` is a node of one. A recursive alias revisited during canonicalization becomes `SNode::Rec(name)`, resolved per scheme by `Scheme::rec_binder`.
- **Imports stay frozen**: an import is `Ty::Frozen { ty, inst }`, a `SchemeRef` plus an instance (`storage.rs` `Instance`) holding the variables materialized so far; extrude copies instances like variables, and a local binding's references are instances too. Canonicalized, it is `SNode::Import(SchemeRef, slot)`: `Import`s of one slot share vars, `OWN_SLOT` ones have their own. Collect rebuilds the parts of an instance holding materialized vars, those vars as their bounds; the rest stay `Import`s of the instance's slot. Rendering copies them in.
- **Recursive aliases tie the knot with a placeholder var**: `intern_alias_ref` hands back-references a fresh var and pins it to the finished `Named` (only when a List/Lambda/AttrSet guards the cycle; unguarded cycles degrade to `any`). Compaction can pin that var into a var-free cycle, so extrude has a placeholder for `Named` just like Lambda/AttrSet.

### LSP architecture

- `lsp/src/db/` — salsa database. Inputs: file text, config. Queries: `parse`, `syntax`, `imports`, `file_signature` (SignatureOnly inference, `Scheme` fingerprint Eq for early cutoff), `check_file` (Full inference, open files only), `diagnostics`. Import cycles fall back to ⊤.
- `lsp/src/server/` — `lsp-server` main loop (rust-analyzer/ty style): notifications set inputs on the main thread; requests run on workers against database clones; writes cancel them via `salsa::Cancelled`, which inference polls through `CheckBuilder::cancel_check`.
- Closed import targets are lowered without memoizing (`lower_untracked`): salsa's LRU only evicts at the next revision, so memoized syntax for a big import closure (nixpkgs: ~16k files) stays resident.
- `tix check` doesn't use salsa: it runs `lang_check::coordinator::InferenceCoordinator`.

### Key files for type inference

- `lang_check/src/infer.rs` — orchestration, SCC iteration, extrude, generalization
- `lang_check/src/infer_expr.rs` — single-pass AST inference walk
- `lang_check/src/constrain.rs` — core subtyping constraint function
- `lang_check/src/solve.rs` — normal-form solving of set operations
- `lang_check/src/nf/` — normal forms and canonical `Union`/`Inter` constructors (`mk_union`, `mk_inter`)
- `lang_check/src/collect.rs` — canonicalization from bounds to SNode
- `lang_check/src/storage.rs` — bounds-based type variable storage
- `lang_check/src/builtins.rs` — builtin types, declared in `lang_check/src/builtins.tix` (compiled in, not a stub dir file)


### Boolean-Algebraic Subtyping + Type Narrowing

Tix extends SimpleSub with BAS (Boolean-Algebraic Subtyping): negation types (`Neg`), first-class `Inter`/`Union` types during inference (MLstruct-style), and type narrowing in if/else branches.

**Design decisions:**
- `Neg(TypeId)` in the type algebra. Negation only on atoms (base types, type vars). Normalize via De Morgan.
- Narrowing: then-branch gets `α ∧ GuardType`, else-branch gets `α ∧ ¬GuardType`. No separate proposition system.
- First-class `Inter`/`Union` in `Ty<R>` preserve narrowing through extrusion/generalization.
- Nix's purity makes narrowing unconditionally sound — no invalidation concerns.

**Recognized guards (pattern-match on if-conditions):**
- `builtins.isNull x`, `builtins.isString x`, `isInt`, `isFloat`, `isBool`, `isPath` → then: `α ∧ T`, else: `α ∧ ¬T`
- `builtins.isAttrs x`, `isList x`, `isFunction x` → then: `α ∧ {..}` / `[⊤]` / `⊥ → ⊤`, else: their negation
- `x == null` / `null == x` → then: `α ∧ Null`, else: `α ∧ ¬Null`
- `x == "lit"` / `"lit" == x` → then: `α ∧ "lit"`, else: `α ∧ ¬"lit"`
- `x ? attr` / `builtins.hasAttr "attr" x` (or `lib.hasAttr`) → then: `α ∧ {attr: ⊤, ...}`, else: `α ∧ ¬{attr: ⊤, ...}`
- `!cond` → flips then/else narrowings
- `{ ${if c then "n" else null} = v; }` → `v` under `c`'s then-narrowings (else-narrowings for `if c then null else "n"`): a binding named `null` is omitted (`narrow::dynamic_key_facts`)
- `a && b` → combines then-branch narrowings; `a || b` → combines else-branch narrowings
- `f x` with `f :: a -> a is T` (predicate type) → then: `α ∧ T`, else: `α ∧ ¬T` where usable. Inferred for lambdas whose body is exactly a test on the param or a field of it; declared in stubs/annotations (trusted)
- `filter p xs` → `[α ∧ T]` for a predicate `p :: a -> a is T`: `filter :: (a -> a is t) -> [a] -> [a & t]`, and a predicate flowing into `_ is t` (a variable) binds `t` (`⊤` for a plain `bool`; `constrain.rs` `bind_pred_var`)
- A `let` binding whose every use is under some facts is inferred under them (laziness: it's only evaluated there); a use in another binding's value inherits that binding's facts (`nameres` `guard_by_uses`)
- Unrecognized conditions → no narrowing, both branches see original type

**Key files for narrowing:**
- `lang_ast/src/narrow.rs` — guard recognition, `NarrowPredicate` enum, `analyze_condition()`
- `lang_check/src/infer_expr.rs` — `infer_with_narrowing()`, `compute_narrow_override()`
- `lang_check/src/predicate.rs` — predicate types: synthesis from `predicate_shape`, call-site facts
- `lang_check/src/solve.rs` — negation and narrowing constraints (`narrowed_away` for dead branches); `constrain.rs` — `are_types_disjoint()`

**Key references:**
- `github.com/fo5for/sebas` — BAS reference impl (POPL 2026 artifact)
- Parreaux & Chau, "MLstruct" (OOPSLA 2022) — negation + pattern matching
- Chau & Parreaux, "Simple Essence of Boolean-Algebraic Subtyping" (POPL 2026)
- See `docs/internal/narrowing-design.md` for full rationale and pseudocode; `docs/internal/predicate-types-design.md` for `a -> a is T`

## `.tix` Declaration Files (Stubs)

`.tix` files declare types for external Nix code (like TypeScript's `.d.ts`). They provide type information for things like nixpkgs lib functions that Tix can't infer on its own.

### Usage

```bash
cargo run --bin tix -- inspect test/stubs_test.nix --stubs stubs/
```

`--stubs` accepts file paths or directories (recursive `.tix` glob for dirs). Multiple `--stubs` flags can be passed.

### Syntax

```tix
# Line comments

# Type aliases (lowercase free vars are implicitly generic)
type Derivation = { name: string, system: string, ... };
type Nullable = a | null;

# Value declarations
val mkDerivation :: { name: string, src: path, ... } -> Derivation;

# Module nesting (auto-generates type alias from capitalized name)
module lib {
  val id :: a -> a;
  module strings {
    val concatStringsSep :: string -> [string] -> string;
  }
}
# ^ creates type alias "Lib" = { id: a -> a, strings: { ... }, ... }
```

### Integration with Nix files

Type aliases from stubs are referenced in doc comment annotations:

```nix
let
    /** type: lib :: Lib */
    lib = import ./lib.nix;
in
    lib.id 42  # inferred as int
```

Top-level `val` declarations (e.g. `val mkDerivation`) provide types for unresolved names automatically — no annotation needed:

```nix
mkDerivation { name = "my-package"; src = ./.; }
# ^ inferred as Derivation (i.e. { name: string, system: string, ... })
```

### Key files

- `stubs/lib.tix` — shipped nixpkgs lib stubs
- `comment_parser/src/tix_decl.pest` — `.tix` file grammar
- `comment_parser/src/tix_parser.rs` / `tix_collect.rs` — parser and collection
- `comment_parser/src/compiled.rs` — `.tixb` parse caches beside `.tix` files (`tix stubs compile`); used only when keyed to the same text and parser sources
- `lang_check/src/aliases.rs` — `TypeAliasRegistry` (loads stubs, resolves aliases)

### Type expression syntax (shared by doc comments and `.tix` files)

| Syntax | Meaning |
|--------|---------|
| `int`, `string`, `bool`, `float`, `path`, `null` | Primitives |
| `"a"` | Literal string type (`\"`, `\\` escapes); subtype of `string` |
| `a`, `b` (lowercase) | Implicit generic type variables |
| `Foo` (uppercase) | Reference to a type alias |
| `[a]` | List type |
| `a -> b` | Function type (right-associative) |
| `a \| b` | Union type |
| `a & b` | Intersection type |
| `~T` | Negation (atoms only: primitives, type vars, aliases of those; binds tighter than `&`) |
| `a -> a is T` | Predicate type (`_ is T` if the param is not a type variable) |
| `{ name: string, age: int }` | Closed attrset |
| `{}` | Empty closed attrset |
| `{ name: string, ... }` | Open attrset |
| `{ _: int }` | Dynamic field type |
| `Add(A, B)` | Type of `a + b` (`SNode::Op`); a scheme's unresolved `+` (`TypeStorage::op_results`), resolved by the importer |
| `Map(R, k -> a -> T)` | `R`'s fields, each `T` (`k` = key, `a` = field type); locals of the mapper are fresh per field |
| `Partial(R)` / `Required(R)` | `R` with every named field optional / required (a Map with identity mapper and `MapMods`) |
| `type Foo(a, b) = T;` / `Foo(int, s)` | Parameterized alias (`ParsedTy::Abs`) / application (`ParsedTy::App`); interned with params bound to the interned args (`intern_alias_app`). Ground applications display as `Named("Foo(int, string)")`. Recursion must pass params unchanged |

## Testing

- **Unit tests**: inline in each crate (`tests.rs`, `#[cfg(test)]` modules)
- **Property-based tests**: use [hegel](https://github.com/hegeltest) (`#[hegel::test]`, package `hegeltest`, crate name `hegel`). Put them in a `hegel_tests` module next to the code under test. Shared generators: `lang_ty/src/hegel_gen.rs` (`raw_tys`, `printable_raw_tys` (with `Pred`/`Map`/`KeyOp`), `prims`, `idents`, `shuffle`) and `lang_check/src/pbt/gen.rs` (Nix source text paired with its expected `RawTy`). Inference-level suites live in `lang_check/src/pbt/`, LSP crash-freedom suites in `lsp/src/pbt*.rs`. `lang_check/src/pbt/invariants/` is the invariant suite (order independence, print/parse and export round-trips, `nix eval` oracle behind `TIX_NIX_ORACLE=1`); known counterexamples are `#[ignore]`d tests, listed with `--run-ignored only`. `HEGEL_TEST_CASES=N` overrides every test's case count; `./scripts/pbt.sh N` runs all of them at N cases.
- **LSP e2e tests**: `lsp/tests/e2e_*.rs` — protocol-level tests using in-process duplex transport via `LspTestHarness` (in `lsp/tests/common/mod.rs`). Tests cover diagnostics, hover, completion, config reload, multi-file, and lifecycle.
- **Test fixtures**: Nix files in `test/` directory (e.g., `test/basic.nix`)
- **Stub e2e**: `checks.stub-e2e` type-checks `nix/stub-e2e/fixtures/` (one folder per context: `@callpackage`, `@nixos`, `@home-manager`) against the generated stubs (`.#stubs`, same runtime Nix as `[stubs.generate]`) and diffs `tix inspect` output with `nix/stub-e2e/expected.txt`. Add a fixture for each stub-generation bug; accept output changes with `dev stub-e2e` and review the diff.
- **LSP golden tests**: `lsp/tests/e2e_golden.rs` records every request's response over the small `test/` fixtures and compares per-fixture hashes with `lsp/tests/golden/fixtures.hashes`; full responses go to `target/tmp/golden/`. On a failure, `dev golden-diff [rev]` (default HEAD) diffs the responses against that revision's (fetched from cachix via `checks.golden`, or built); accept with `UPDATE_GOLDEN=1 cargo nextest run -p tix-lsp -E 'test(golden)'`. The ignored `golden_nixpkgs_lib` variant uses a gitignored `golden/nixpkgs-lib.hashes`: record a baseline with `UPDATE_GOLDEN=1 ... --run-ignored only` before a change, then run without it.

### LSP test conventions

LSP feature tests that need a cursor position should use **marker-based positioning** via `parse_markers()` from `test_util.rs`. Embed `# ^<num>` comments in the Nix source where `^` points to the column on the previous line:

```rust
let src = indoc! {"
    let x = 1; in x + x
    #   ^1         ^2
"};
let markers = parse_markers(src);
// markers[&1] = byte offset of the `x` definition
// markers[&2] = byte offset of the first `x` reference after `in`
```

Since `#` is a valid Nix comment, markers don't affect parsing. Prefer markers over `find_offset` + arithmetic (e.g. `find_offset(src, "in x") + 3`) — markers make the cursor position visually obvious and avoid fragile offset math. Plain `find_offset` is fine when it unambiguously lands on the right token (e.g. `find_offset(src, "1")` in `let x = 1`).

Use `indoc!` (from the `indoc` dev-dependency) for multiline test sources to avoid leading whitespace issues.

