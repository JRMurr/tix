# Embedded Languages

**TLDR:** Strings typed `Bash` or `Python` hold code. Editors highlight them in that language: a `buildPhase` reads as bash, a `writers.writePython3` script as python.

## Which strings

A string is code when its expected type is `Embedded(lang)`. The built-in stubs declare:

```tix
type Embedded(lang) = string;
type Bash = Embedded("bash");
type Python = Embedded("python");
```

and use them for:

| Where | Type |
|-------|------|
| `stdenv.mkDerivation`'s phases and hooks (`buildPhase`, `installPhase`, `postInstall`, `shellHook`, ...) | `Bash` |
| `mkShell`'s `shellHook` | `Bash` |
| `writeShellScript`, `writeShellScriptBin`, `writeShellApplication`'s `text` | `Bash` |
| `runCommand`, `runCommandLocal`, `runCommandCC`'s script | `Bash` |
| `writers.writeBash`, `writers.writeBashBin` | `Bash` |
| `writers.writePython3`, `writePython3Bin`, `writePyPy3`, `writePyPy3Bin` | `Python` |

tix finds the expected type from where the literal goes:

```nix
stdenv.mkDerivation {
  name = "demo";
  buildPhase = ''make -j4'';                     # field of an argument
}
stdenv.mkDerivation (finalAttrs: {
  installPhase = ''make install'';               # through `finalAttrs:`
})
writeShellScript "hello" ''echo hello''          # argument

let
  script = ''echo hi'';                          # every use expects Bash
in [ (writeShellScript "a" script) (mkShell { shellHook = script; }) ]
```

A `let` binding is code only when all its uses agree. Strings joined with `+`, and a string given to a `string -> string` function, are code when the result is:

```nix
postInstall = ''
  make install
'' + lib.optionalString withDocs ''
  make install-doc
'';
```

`lib.concatStrings` and `lib.concatMapStrings` pieces aren't.

Your own functions can take code too, by annotation:

```nix
let
  /** type: runInVm :: Bash -> Derivation */
  runInVm = script: ...;
in runInVm ''systemctl status''
```

Another language is a new alias: `type Lua = Embedded("lua");`. Clients highlight it if they have its parser; the server highlights `bash` and `python`.

Interpolations (`${...}`) stay Nix. They are holes in the embedded code.

## Highlighting

The [`embeddedHighlight`](./lsp.md#initialization-options) option picks who highlights:

| Value | |
|-------|-|
| `"tokens"` (default) | The server, in semantic tokens. Works in any editor that shows semantic tokens. |
| `"client"` | The editor, with its own parsers (the Neovim plugin). The server sends no tokens inside embedded code. |
| `"off"` | Nobody. Embedded code is a string. |

The server's highlighting covers the languages it was built with. Grammars are cargo features (`embedded-bash`, `embedded-python`, on by default). With Nix:

```nix
tix.override { embeddedGrammars = [ "bash" ]; }  # [ ] for none
```

Without a language's grammar, tix still reports its strings; `"tokens"` shows them as strings.

Semantic tokens of a file with code in it wait for its inference. With `"off"` they don't.

### VS Code

The [tix extension](./lsp.md#vs-code) maps tix's `embedded` token type (code no other token covers) to `meta.embedded`, so themes show it as code, not as the string around it.

### Neovim

[`require("tix").setup()`](./lsp.md#neovim) defaults to `"client"`: each string is parsed with Neovim's tree-sitter parser for its language (`bash`, `python`; install them with nvim-treesitter) and highlighted with its `highlights` query. Languages without a parser stay strings. With `embedded_highlight = "tokens"`, Neovim shows tix's semantic tokens instead; no parser needed.

## `tix/embeddedRegions`

Clients read the strings with this request. The server announces it in `capabilities.experimental.tixEmbeddedRegions`, whose `highlightLanguages` are those it highlights in semantic tokens.

```jsonc
// tix/embeddedRegions { "textDocument": { "uri": ... } } →
[{
  "lang": "bash",
  "range": Range,          // the literal, delimiters included
  "parts": [{ "range": Range, "text": "make -j4\n" }],
  "holes": [Range]         // ${...}
}]
```

`parts` are the string's decoded text in order, as Nix reads it: indentation stripped, escapes (`''$`, `'''`, `\n`) resolved. A part's `text` is its source range's text, or the value of the one escape there. Concatenating the parts, with a stand-in for each hole, gives the code to parse.
