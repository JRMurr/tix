# Configuration

**TLDR:** `tix.toml` maps file paths to contexts (like `@nixos` or `@home-manager`), controlling which stubs get loaded and how module parameters are typed.

## tix.toml

Tix auto-discovers `tix.toml` by walking up from the file being checked. You can also pass `--config path/to/tix.toml` explicitly.

### Contexts

A context tells tix "files matching these paths are NixOS modules (or Home Manager modules, etc.)" so it knows how to type the standard `{ config, lib, pkgs, ... }:` parameter pattern.

```toml
[context.nixos]
includes = ["modules/*.nix", "hosts/**/*.nix"]
stubs = ["@nixos"]

[context.home-manager]
includes = ["home/*.nix"]
stubs = ["@home-manager"]
```

- **includes** — glob patterns matching files in this context
- **excludes** — glob patterns for files to exclude even when `includes` matches. Useful when a broad glob like `dir/**/*.nix` covers a directory with a few files that belong to a different context.
- **stubs** — which stub sets to load. `@nixos` and `@home-manager` are built-in references to the generated NixOS/Home Manager stubs (requires [`[stubs.generate]`](#runtime-stub-generation) or the `TIX_BUILTIN_STUBS` env var)

For example, if most files under `common/` are NixOS modules but `common/homemanager/` contains Home Manager modules:

```toml
[context.nixos]
includes = ["common/**/*.nix", "hosts/**/*.nix"]
excludes = ["common/homemanager/**/*.nix"]
stubs = ["@nixos"]

[context.home-manager]
includes = ["common/homemanager/**/*.nix"]
stubs = ["@home-manager"]
```

`tix init` generates `excludes` patterns automatically when it detects mixed-kind directories.

A file gets one context: when several match, the first declared in `tix.toml` wins.

### What contexts do

When a file matches a context, tix automatically types the module's function parameters. A NixOS module like:

```nix
{ config, lib, pkgs, ... }:
{
  services.foo.enable = true;
}
```

Gets `config`, `lib`, and `pkgs` typed according to the context's stubs, without any doc comment annotations in the file. Their defaults (`config ? { }`) are not checked against those types, since the context always passes them.

Generic functions in those stubs are instantiated per use, as for a `let`-bound function: `lib.optional true 1` and `lib.optional true "s"` in one file don't constrain each other. The same holds for names found through `with lib;`.

### callPackage / dependency-injected files

For files loaded via `callPackage` or `import` that take a package set as their parameter:

```toml
[context.callpackage]
includes = ["pkgs/**/*.nix"]
stubs = ["@callpackage"]
```

`@callpackage` derives its types from the built-in `Pkgs` module (the same one that types `pkgs.stdenv.mkDerivation`, `pkgs.fetchurl`, etc.). Parameters not covered by the built-in stubs remain untyped. For broader coverage, [generate pkgs stubs](./stubs.md#generating-pkgs-stubs) and load them via `--stubs` or the `stubs` config key — they merge into the `Pkgs` type alias automatically.

### Custom context stubs

For module systems other than NixOS/Home Manager (e.g. flake-parts, devenv),
point `stubs` at a local `.tix` file:

```toml
[context.flake-parts]
includes = ["modules/**/*.nix"]
stubs = ["./flake-parts.tix"]
```

The file can contain top-level `val` declarations and/or `module` blocks;
both contribute to context args. See [Custom context stubs from a file](./stubs.md#custom-context-stubs-from-a-file) for the full pattern.

### Inline context annotation

You can also set context per-file with a doc comment at the top:

```nix
/** context: nixos */
{ config, lib, pkgs, ... }:
{
  # ...
}
```

The context is the first word after `context:`; the rest of the comment is free text.

### Project settings

The `[project]` section configures project-level behavior for both the LSP and `tix check`.

```toml
[project]
includes = ["lib/*.nix", "pkgs/**/*.nix"]
excludes = ["result", ".direnv", "vendor/**"]
gitignore = true
```

- **includes** — glob patterns for files `tix check` checks. The LSP never type-checks them (it checks open files and infers the types of their imports on demand), but indexes their syntax for find references, rename and workspace symbols.
- **excludes** — glob patterns for files/directories to skip during `tix check`. Excluded files are fully skipped from discovery, as are files ignored by a `.gitignore` (in the project or above it, up to the repository root) unless `gitignore = false`. Hardcoded ignores (`.git`, `node_modules`, `result`, `.direnv`, `target`) are always applied.

`tix check` checks the files matching `includes` plus every file matching a `[context.*]`'s globs. Without `includes`, it checks every `.nix` file under the config directory.

`tix init` generates a `[project]` section with sensible defaults.

### Suppression directives

Tix supports TypeScript-style comment directives for suppressing diagnostics:

#### `# tix-nocheck`

Suppresses all diagnostics for the entire file. Place anywhere in the file:

```nix
# tix-nocheck
{ config, lib, pkgs, ... }:
{
  # This file will not report any type errors
  services.foo.enable = 42;
}
```

#### `# tix-ignore`

Suppresses diagnostics on the next line only:

```nix
let
  # tix-ignore
  x = (1 + 2).foo;  # no error reported for this line
  y = (3 + 4).bar;  # this line still reports errors
in
  x
```

### Diagnostics

```toml
[diagnostics]
unknown_type = "hint"                      # "off", "hint", "warning", or "error" (default: "hint")
suppress = ["unused-formal", "E013"]       # diagnostic names or codes
excluded_files = ["generated/**", "vendor/**"]
```

- **unknown_type** — severity of [E014](./diagnostics/e014.md), which fires when a binding has type `?`. Overrides the editor's `diagnostics.unknownType`.
- **suppress** — diagnostics to drop everywhere, by code (`E019`) or name (`unused-binding`). The [diagnostics reference](./diagnostics/index.md) lists both. Unknown entries are ignored with a log warning.
- **excluded_files** — glob patterns, relative to the `tix.toml` directory, of files that get no diagnostics. Unlike `[project] excludes`, excluded files are still checked and their types still flow to importers.

`tix check` and `tix inspect` honour `suppress` and `excluded_files`. The LSP combines them with the editor settings `diagnostics.suppress` and `diagnostics.excludedFiles` (see [LSP](./lsp.md#initialization-options)).

### Inference

```toml
[inference]
check_generated = false     # default
binding_budget = 1000000    # default
```

#### Generated files

A file with `@generated` in a `#` comment among its first five lines, before any code, is not inferred:

```nix
# This file was @generated by crate2nix 0.15.0 with the command:
```

It gets no diagnostics, and files importing it see its type as `any`. Generated files (crate2nix's `Cargo.nix`, node2nix output) are large and their errors are not yours to fix. `check_generated = true` infers them like any other file. `tix check`, `tix inspect` and the LSP all apply this, open files included: hover in a skipped file shows no types.

#### Binding budget

`binding_budget` bounds the work inference spends on one binding (or one group of mutually recursive bindings): constraint steps plus the members of the unions and intersections it simplifies. A binding past it is abandoned: its type becomes `any` and [E027](./diagnostics/e027.md) names it. The count is deterministic, so the same file always gives the same result.

The default is about 28 times the most any binding spends in the projects tix is tested on (nixpkgs, home-manager, nixvim and others); only huge generated expressions such as crate2nix's `Cargo.nix` pass it. Work outside any `let` or `rec` binding, such as a module's top-level `{ ... }` body, is not counted.

### Runtime stub generation

Tix can generate full NixOS, Home Manager, and pkgs stubs at runtime on first use. The result is cached in the Nix store and reused on subsequent runs.

```toml
[stubs.generate]
nixpkgs = "/nix/store/...-nixpkgs-src"
home-manager = "/nix/store/...-home-manager-src"
```

Each source can be a direct store path or a Nix expression:

```toml
[stubs.generate]
nixpkgs = { expr = "(builtins.getFlake (toString ./.)).inputs.nixpkgs" }
home-manager = { expr = "(builtins.getFlake (toString ./.)).inputs.home-manager" }
```

- **nixpkgs** (required) — path to nixpkgs source, or `{ expr = "..." }` to evaluate
- **home-manager** (optional) — path to home-manager source; omit to skip HM stubs
- **nixos-modules** (optional) — extra NixOS modules appended to the option-tree eval. Their `options.*` declarations show up in the generated `nixos.tix`, so `config.myproj.databaseUrl` is typed, not just upstream NixOS options.
- **home-manager-modules** (optional) — same, for Home Manager.

```toml
[stubs.generate]
nixpkgs = { expr = "(builtins.getFlake (toString ./.)).inputs.nixpkgs" }
nixos-modules = [
  "./modules/myproj.nix",
  { expr = "(builtins.getFlake (toString ./.)).nixosModules.default" },
]
```

Entries can be plain path strings (relative to `tix.toml`) or `{ expr = "..." }` for modules sourced from a flake.

**Debugging the extracted schema:** the equivalent manual CLI invocation is `tix stubs generate nixos --flake . --hostname <NAME>` — this evaluates a live NixOS configuration (including your user modules) and emits the stub to stdout or `-o <path>`, so you can inspect exactly what the schema extractor sees before letting the LSP drive it. Home Manager has an equivalent `tix stubs generate home-manager --flake . --username <NAME>`.

**Module edits are not auto-detected.** After changing any file listed under `nixos-modules` / `home-manager-modules`, run `tix stubs refresh` and restart the LSP.

#### Custom module systems

For arbitrary module systems (flake-parts, devenv, nix-darwin, custom `evalModules` setups), add a `[stubs.generate.systems.<name>]` table:

```toml
[stubs.generate.systems.flake-parts]
options_expr = "(inputs.flake-parts.lib.evalFlakeModule {...} {...}).options"
context_args = ["config", "lib", "pkgs"]
```

Each custom system generates a `<name>.tix` file that you reference in contexts as `@<name>`. Types are assigned by name: `config` → `<Name>Config`, `lib` → `Lib`, `pkgs` → `Pkgs`, any other name → `{ ... }`. For precise types on extra args (e.g. flake-parts `withSystem`), layer a hand-written `.tix` after `@<name>` in the context's `stubs` array — see [Typing extra module args precisely](./stubs.md#3-typing-extra-module-args-precisely). Start by prototyping the `options_expr` manually with `tix stubs generate module` — see [Custom module systems](./stubs.md#custom-module-systems-flake-parts-devenv-nix-darwin-) for the full CLI-first iteration workflow.

On first run, tix invokes `nix build` to generate `.tix` stubs from the NixOS option tree, Home Manager options, and nixpkgs package set. This takes 30-60 seconds. Subsequent runs are instant thanks to a lightweight file cache (`~/.cache/tix/store-stubs/`). Changing either nixpkgs or tix version triggers regeneration.

`[stubs.generate]` can coexist with manual stub paths:

```toml
[stubs]
paths = ["./my-extra-stubs/"]

[stubs.generate]
nixpkgs = { expr = "(builtins.getFlake (toString ./.)).inputs.nixpkgs" }
```

**Resolution priority:**
1. `TIX_BUILTIN_STUBS` env var (always wins)
2. `[stubs.generate]` runtime generation
3. Compiled-in minimal stubs

**Requirements:** The tix binary must be installed via Nix (running from `/nix/store/...`). In dev mode (cargo build), use `TIX_BUILTIN_STUBS` or `nix build .#stubs` instead.

### Generating tix.toml

Run `tix init` to automatically generate a `tix.toml` for your project:

```bash
tix init              # Generate tix.toml in current project
tix init --dry-run    # Preview without writing
tix init --yes        # Overwrite existing tix.toml
tix init /path/to/project  # Specify project directory
```

The command scans all `.nix` files, classifies each by its structural signals (parameter names, body references, attrset keys), and generates context sections mapping file paths to the appropriate stubs. For flake projects, it also auto-detects nixpkgs and home-manager inputs from `flake.lock` and generates the [`[stubs.generate]`](#runtime-stub-generation) section.

#### How `tix init` picks a module's context

A wrong context gives false errors, so `tix init` puts a module in `[context.nixos]` or `[context.home-manager]` only on evidence of its system, and leaves it without a context otherwise.

A file is a module if it is a `{ ..., ... }:` function (with `...`, and no default on `config`) that returns `options`/`config`/`imports`, or sets a known option such as `services.*`. A `config` param alone doesn't make a module: `{ config ? { }, ... }: ...` and `{ name, config ? null }: { lib, ... }: ...` are not.

Its system comes from, in order:

1. **Options it sets or reads** (`config.*`) that only one system has:
   - Home Manager: `home.*`, `xdg.configFile`, `xsession`, `targets`, …, or an `osConfig` param
   - NixOS: `boot`, `fileSystems`, `hardware`, `systemd.services`, `services.xserver`, …
   - nix-darwin: `system.defaults`, `launchd.daemons`, `homebrew`, …
2. **Its path**: the nearest of the file name or a directory named `hm`/`home-manager`, `nixos`, or `darwin`/`nix-darwin` (e.g. `modules/qt/hm.nix`).
3. **The repo**: the one system its `flake.nix` names (`nixosModules`/`nixosConfigurations`, `homeModules`/`homeManagerModules`/`homeConfigurations`, `darwinModules`/`darwinConfigurations`), or a root `configuration.nix` (NixOS); else the system that 90% of the modules naming one in step 1 agree on, if they are at least 10% of all modules.

Steps 2 and 3 apply only if the module sets an option that system has (or sets none): a module setting only `packages` and `enterShell` (devenv) gets no context.

nix-darwin modules, and modules of other systems (devenv, nixvim, dream2nix, ...), get no context: there are no built-in stubs for them. Add a [custom system](#custom-module-systems) for them. `tix init` lists them as `nix-darwin module` and `module (system unknown)`.

### No-module escape hatch

If tix incorrectly treats a file as a module, add this comment to disable module-aware features:

```nix
/** no-module */
```
