# Diagnostics Reference

Every tix diagnostic has a stable error code and kebab-case name. Codes never change meaning once assigned. Either one suppresses the diagnostic (see [Configuration](../configuration.md#diagnostics)).

| Code | Name | Severity | Description |
|------|------|----------|-------------|
| [E001](./e001.md) | `type-mismatch` | Error | Type mismatch |
| [E002](./e002.md) | `missing-field` | Error | Missing field |
| [E003](./e003.md) | `invalid-bin-op` | Error | Invalid binary operator |
| [E004](./e004.md) | `invalid-attr-merge` | Error | Invalid attribute set merge |
| [E005](./e005.md) | `unresolved-name` | Warning | Unresolved name |
| [E006](./e006.md) | `duplicate-key` | Warning | Duplicate key |
| [E007](./e007.md) | `import-not-found` | Warning | Import target not found |
| [E008](./e008.md) | `inference-aborted` | Warning | Inference aborted |
| [E009](./e009.md) | `annotation-arity-mismatch` | Warning | Annotation arity mismatch |
| [E010](./e010.md) | `annotation-unchecked` | Warning | Annotation accepted but not verified |
| [E011](./e011.md) | `annotation-parse-error` | Warning | Annotation parse error |
| [E012](./e012.md) | `angle-bracket-import` | Warning | Angle bracket import |
| [E013](./e013.md) | `import-unresolved` | Hint | Imported file not analyzed |
| [E014](./e014.md) | `unknown-type` | Configurable | Type could not be inferred |
| [E015](./e015.md) | `invalid-interpolation` | Error | Invalid string interpolation |
| [E016](./e016.md) | `cyclic-type-import` | Warning | Cyclic type import |
| [E017](./e017.md) | `unexpected-field` | Error | Unexpected field |
| [E018](./e018.md) | `syntax-error` | Error | Syntax error |
| [E019](./e019.md) | `unused-binding` | Warning | Unused let binding |
| [E020](./e020.md) | `unused-formal` | Warning / Hint | Unused pattern formal |
| [E021](./e021.md) | `unused-with` | Warning | Unused `with` |
| [E022](./e022.md) | `unnecessary-rec` | Warning | Unnecessary `rec` |
| [E023](./e023.md) | `duplicate-formal` | Error | Duplicate formal |
| [E024](./e024.md) | `url-literal` | Warning | Deprecated URL literal |
| [E025](./e025.md) | `legacy-let` | Warning | Deprecated `let { body = ...; }` |
| [E026](./e026.md) | `empty-inherit` | Warning | Empty `inherit` |
| [E027](./e027.md) | `budget-exceeded` | Warning | Inference budget exceeded |

E019–E026 are lints: they come from the syntax and name resolution alone, run in the LSP and `tix check`, and are skipped in a file with a [syntax error](./e018.md).
