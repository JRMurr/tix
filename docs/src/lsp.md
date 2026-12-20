# LSP

**TLDR:** `tix lsp` provides IDE features over the Language Server Protocol. Run it, point your editor at it.

## Running

```bash
tix lsp
```

Communicates over stdin/stdout. Stubs are loaded from `tix.toml` (auto-discovered from the workspace root) and editor settings.

## Features

| Feature | What it does |
|---------|-------------|
| **Hover** | Shows inferred type and doc comments |
| **Completion** | Attrset field access (`.`), function args, expected-type fields in nested values (list elements, nested attrsets), identifiers, inherit targets, keywords where the grammar allows them (`let`, `if`, `then`, `inherit`, `or`, ...) |
| **Signature Help** | Parameter names and types when calling functions; highlights the active parameter for curried calls |
| **Go to Definition** | Jump to let bindings, lambda params, imports, cross-file field definitions (including `callPackage`-style patterns and transitive barrel re-exports), any path literal (including directory→`default.nix` resolution), and NixOS/Home Manager config option definitions via `@source` annotations |
| **Go to Type Definition** | Jump to the `.tix` stub file where a type alias is declared, or to the original source of a config field via `@source`. Works on any name or expression whose inferred type is a named alias (e.g. `Derivation`, `Lib`). Only available for stubs loaded from disk. |
| **Find References** | All uses of a name in the file, plus cross-file usages (`x.name` in files that import this file, following pass-through barrels; see [Project files](#project-files)) |
| **Rename** | Refactor bindings and their references; cross-file rename updates `x.field` / `x ? field` in files that import the renamed file, open or not |
| **Inlay Hints** | Inline type annotations after binding names |
| **Document Symbols** | Outline of let bindings and lambda params |
| **Workspace Symbols** | Search for symbols across project files and open files |
| **Document Links** | Clickable `import` and `callPackage` paths |
| **Semantic Tokens** | Syntax highlighting based on name kind, and of code in strings: bash in build phases and systemd scripts, python in NixOS tests, lua, fish ([Embedded Languages](./embedded-languages.md)) |
| **Selection Range** | Smart expand/shrink selection |
| **Folding Range** | Fold multi-line attrsets, lists, `let` blocks, lambdas, strings and block comments |
| **Document Highlight** | Highlight all uses of the name under cursor |
| **Code Actions** | Quick fixes: add missing field, add type annotation, remove unused binding |
| **Formatting** | Runs `nixfmt` |
| **Diagnostics** | Syntax errors, type errors, missing fields, import resolution errors — each with a stable [error code](./diagnostics/index.md) |

## Diagnostics

When diagnostics are enabled (`"diagnostics": { "enable": true }`), tix reports:

- **Syntax errors** (ERROR): source that doesn't parse ([E018](./diagnostics/e018.md))
- **Type errors** (ERROR): type mismatches ([E001](./diagnostics/e001.md)), invalid operators ([E003](./diagnostics/e003.md)), invalid attrset merges ([E004](./diagnostics/e004.md))
- **Missing fields** (ERROR): accessing a field that doesn't exist on a closed attrset ([E002](./diagnostics/e002.md))
- **Unresolved names** (WARNING): references to names that can't be resolved ([E005](./diagnostics/e005.md))
- **Import errors** (WARNING): `import ./missing.nix` where the target file doesn't exist ([E007](./diagnostics/e007.md)) or angle bracket imports like `<nixpkgs>` ([E012](./diagnostics/e012.md))
- **Inference aborted** (WARNING): when type inference is aborted due to memory pressure ([E008](./diagnostics/e008.md))
- **Lints** (WARNING): unused `let` bindings ([E019](./diagnostics/e019.md)) and pattern formals ([E020](./diagnostics/e020.md), a hint under `...` or `args@`), unused `with` ([E021](./diagnostics/e021.md)), unnecessary `rec` ([E022](./diagnostics/e022.md)), deprecated URL literals ([E024](./diagnostics/e024.md)) and `let { body = ...; }` ([E025](./diagnostics/e025.md)), empty `inherit` ([E026](./diagnostics/e026.md)). Unused and needless code is tagged `Unnecessary` (editors fade it), deprecated syntax `Deprecated`. Duplicate formals ([E023](./diagnostics/e023.md)) are errors, as in Nix
- **Unknown type** (configurable): bindings whose type is `?` ([E014](./diagnostics/e014.md)) — default severity: hint; skipped in files with a syntax error

Every diagnostic has a stable error code (e.g. `E001`), published as the LSP `code`, that links to documentation, and a kebab-case name (e.g. `type-mismatch`). Either one suppresses it via `diagnostics.suppress`. In VS Code, click the code in the Problems panel to open the docs page.

Import errors appear at the `import` expression so you can see which import failed and why. The CLI (`tix`) shows the same diagnostics with error codes in Rust-style format: `error[E001]: message`.

### When diagnostics update

Diagnostics are published for open files only, about 50 ms after the last edit, and only when they changed. Editing a file re-checks every open file that depends on it, directly or through files that aren't open. A newer edit cancels a check in progress, so a slow file never delays diagnostics for newer text.

Files that aren't open are never fully checked: an import only needs its target's exported type, which is inferred on demand. `[project] includes` in `tix.toml` doesn't make the LSP type-check files in the background (see [Project files](#project-files)).

Opening a file whose imports reach a large tree pays for every file in it once. For example, a file importing nixpkgs' root (`import ../.. { }`) reaches about 16,000 files and takes about 20 seconds before its first diagnostics; files opened later reuse those exported types.

### Pull diagnostics

Clients that declare `textDocument.diagnostic` (LSP 3.17, e.g. VS Code) pull diagnostics instead: the server advertises `diagnosticProvider` (identifier `tix`, inter-file dependencies, no workspace diagnostics) and stops publishing. Clients without it (e.g. Helix 25.07) keep getting pushed diagnostics.

- Each `textDocument/diagnostic` response carries a `resultId` hashed from the diagnostics; a request whose `previousResultId` still matches gets `unchanged`.
- A request interrupted by an edit is re-run on the new text, not answered with an error.
- The client re-pulls the document it edits. When a change may affect other open files (an edit while another file is open, a closed file, a watched-file change, a config or stub reload), the server sends `workspace/diagnostic/refresh`, debounced like the push path, if the client declares `workspace.diagnostics.refreshSupport`. Without refresh support, other files update on their next pull.

### Project files

The files matched by `[project] includes` in `tix.toml`, plus the open files, are the workspace for cross-file features: find references, rename and workspace symbols reach them whether they are open or not. Indexing them only parses them; it never type-checks them.

### Completion while a check runs

Completion waits briefly for the check of the newest text. If that check is slow, it answers from the file's last finished check instead, matched to the newest text by name, so typing in a slow file still gets completions.

### File watching

If the editor supports it, the server asks to be told about changes to `**/*.nix`, `**/tix.toml` and `**/*.tix` on disk (e.g. after `git checkout`). A changed import re-checks the open files that use it; a created or deleted file joins or leaves the project files; a changed `tix.toml` or stub file reloads the project configuration. Open files always use the editor's buffer, not the disk.

## Debug commands

Run via `workspace/executeCommand`:

| Command | Returns |
|---------|---------|
| `tix.debug.stats` | `{ "checked_files": [...] }`: files whose full check result is in memory (should be the open files) |
| `tix.debug.memory` | Text report: process RSS and per-query memo counts and sizes. Briefly pauses running requests while it collects |

## Code Actions

Code actions (quick fixes / refactorings) are offered based on diagnostics and cursor position:

- **Add missing field** (quick fix): when you access a field that doesn't exist on a closed attrset (e.g. `x.bar` where `x = { foo = 1; }`), offers to insert `bar = throw "TODO";` into the attrset definition. Only works when the attrset definition is visible in the same file.

- **Add type annotation** (refactor): when the cursor is on a let-binding or attrset field whose inferred type is not a primitive (`int`, `string`, ...), offers to insert a `/** type: name :: <type> */` doc comment before the binding (on the line above, or inline for one-line bindings). Not offered for `inherit` names, dotted attrpaths (`a.b = ...`), quoted keys (`"foo bar" = ...`), or if an annotation already exists.

- **Remove unused binding** (quick fix): when a let-binding has no references in the file, offers to remove the entire `name = value;` line. Names starting with `_` are excluded (conventional "unused" prefix in Nix).

## CLI flags

### `--log-level`

Controls the log level for tix crates (default: `info`). Useful for debugging import resolution or inference behavior. The `RUST_LOG` environment variable takes precedence if set.

```bash
tix lsp --log-level debug    # see import details
tix lsp --log-level warn     # quieter, only warnings and errors
tix lsp --log-level trace    # maximum verbosity
```

### `--mem-limit`

The LSP caps the process RSS (resident memory) that type inference may use. The default is **min(2 GiB, 25% of system RAM)** (RAM detected via `sysconf`; 2 GiB if detection fails).

Override with the `--mem-limit` flag or the `TIX_MEM_LIMIT` environment variable (both in MiB; the flag wins). `0` disables the limit. An invalid `TIX_MEM_LIMIT` value is ignored with a warning.

```bash
tix lsp --mem-limit 8192     # 8 GiB RSS limit
tix lsp --mem-limit 0        # no limit
TIX_MEM_LIMIT=8192 tix lsp   # 8 GiB (env var, lower priority than --mem-limit)
```

The limit applies to every inference the server runs: open files and the signatures of the files they import. When process RSS exceeds it, inference bails out with partial results and an [E008](diagnostics/e008.md) diagnostic instead of growing until the editor or OS kills the server.

The limit is process-wide, not per file. Inferences run concurrently, so a large inference in one file can push RSS over the limit and make an unrelated small file bail too. Editing the file re-runs inference.

## Editor setup

### VS Code

The tix extension (`editors/vscode`) starts `tix lsp` and shows [embedded code](./embedded-languages.md) as code. It needs a Nix grammar for the rest: [Nix IDE](https://marketplace.visualstudio.com/items?itemName=jnoortheen.nix-ide) with its own language server off (`"nix.enableLanguageServer": false`).

It isn't on the marketplace. Build it with Nix and link it into VS Code's extensions:

```bash
ln -s "$(nix build --no-link --print-out-paths github:JRMurr/tix#vscode-extension)/share/vscode/extensions/tix.tix" \
  ~/.vscode/extensions/tix.tix
```

or, with Home Manager, `programs.vscode.extensions = [ tix.packages.${system}.vscode-extension ];`.

Settings:

```json
{
  "tix.server.path": "tix",
  "tix.server.args": ["lsp"],
  "tix.embeddedHighlight": "tokens",
  "tix.initializationOptions": {
    "stubs": ["./my-stubs"],
    "inlayHints": { "enable": true }
  }
}
```

**Without the extension**, Nix IDE can run tix as its language server, with the same highlighting of embedded code:

```json
{
  "nix.enableLanguageServer": true,
  "nix.serverPath": ["tix", "lsp"],
  "nix.serverSettings": {
    "tix": { "inlayHints": { "enable": false } }
  }
}
```

`nix.serverSettings.tix` takes the [initialization options](#initialization-options) and applies when changed.

### Neovim

The tix plugin (`editors/nvim`, `nvim-plugin` in the flake) starts `tix lsp` for Nix buffers and highlights embedded code with Neovim's tree-sitter parsers:

```lua
require("tix").setup({
  cmd = { "tix", "lsp" },
  embedded_highlight = "client", -- or "tokens", "off"
  init_options = {},             -- further initialization options
})
```

Without the plugin:

```lua
vim.api.nvim_create_autocmd("FileType", {
  pattern = "nix",
  callback = function()
    vim.lsp.start({
      name = "tix",
      cmd = { "tix", "lsp" },
    })
  end,
})
```

### Initialization options

The LSP accepts configuration via `initializationOptions`. How you pass these depends on your editor — in VS Code they go under `tix.initializationOptions` (Nix IDE: `nix.serverSettings.tix`), in Neovim in `init_options` of `require("tix").setup()` or `vim.lsp.start()`.

A client that answers `workspace/configuration` can also give them as its `tix` section, which replaces the `initializationOptions`. The server reads it after start-up and again on each `workspace/didChangeConfiguration`.

All options:

```json
{
  "stubs": ["/path/to/extra/stubs"],
  "inlayHints": { "enable": true },
  "embeddedHighlight": "tokens",
  "diagnostics": {
    "enable": true,
    "unknownType": "hint",
    "suppress": ["unused-formal", "E013"],
    "excludedFiles": ["generated/**"]
  }
}
```

- `embeddedHighlight` — who highlights [code in strings](./embedded-languages.md#highlighting): `"tokens"` (the server, default), `"client"` (the editor; no tokens inside them), `"off"`.
- `diagnostics.suppress` — diagnostic names or codes to drop ([reference](./diagnostics/index.md)).
- `diagnostics.excludedFiles` — globs, relative to the workspace root, of files that get no diagnostics (and no inference for diagnostics).

Both add to `tix.toml`'s `[diagnostics]` `suppress` and `excluded_files` (see [Configuration](./configuration.md#diagnostics)).
