// ==============================================================================
// Display-Ready Diagnostics
// ==============================================================================
//
// TixDiagnostic is the public-facing error type. Type-bearing variants store
// `OwnedTy` (an arena + root index bundle) which carries its own display
// context and supports structural equality. Conversion from internal
// InferenceError happens at the inference/output boundary while TypeStorage
// is still available for canonicalization.

use std::fmt;
use std::sync::Arc;

use lang_ast::lint::Lint;
use lang_ast::{AstPtr, Expr, ExprId, Module, OverloadBinOp};
use lang_ty::{
    DisplayConfig, LitOrigin, OutputTy, OwnedTy, Renderer, SArena, SNode, SRef, TyNode, TyRef,
    TypeArena, ValueLits,
};
use smol_str::SmolStr;

use crate::collect::canonicalize_standalone_lits;
use crate::storage::TypeStorage;
use crate::{InferenceError, Located, LocatedError, LocatedWarning, Polarity, TyId, Warning};

// ==============================================================================
// DiagTy — arena-backed type with structural equality for diagnostics
// ==============================================================================
//
// `OwnedTy::PartialEq` uses pointer identity (same Arc + same root index).
// Diagnostics need structural equality so that an error produced by inference
// can be compared to an expected value constructed in a test. `DiagTy` wraps
// `OwnedTy` and compares by normalised display string, which is canonical for
// any structurally equal pair of types.

/// Arena-backed type wrapper for diagnostic fields.
///
/// Equality is structural: two `DiagTy` values are equal when their full
/// (unlimited) display strings match.  This allows diagnostic assertions
/// like `assert_eq!(error.kind, TixDiagnosticKind::TypeMismatch { ... })`
/// to work even when the two arenas are distinct allocations.
#[derive(Clone)]
pub struct DiagTy(pub OwnedTy);

impl DiagTy {
    /// Render with truncation for human-facing messages.
    pub fn display_truncated(&self, config: &DisplayConfig) -> String {
        self.0.display_truncated(config)
    }
}

impl PartialEq for DiagTy {
    fn eq(&self, other: &Self) -> bool {
        // Structural equality: compare the full (unlimited) display strings.
        // Two types are equal iff their canonical string representations match.
        let full = DisplayConfig::full();
        self.0.display_truncated(&full) == other.0.display_truncated(&full)
    }
}

impl Eq for DiagTy {}

impl fmt::Debug for DiagTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "DiagTy({})",
            self.0.display_truncated(&DisplayConfig::full())
        )
    }
}

/// A display-ready diagnostic paired with the expression where it occurred.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TixDiagnostic {
    pub at_expr: ExprId,
    pub kind: TixDiagnosticKind,
}

impl TixDiagnostic {
    /// Where the diagnostic points: its own span, a duplicate key's second
    /// definition, or else its expression's.
    pub fn range(&self, source_map: &lang_ast::ModuleSourceMap) -> Option<rnix::TextRange> {
        if let Some(range) = self.kind.own_range() {
            return Some(range);
        }
        if let TixDiagnosticKind::DuplicateKey { second, .. } = &self.kind {
            return Some(second.text_range());
        }
        source_map
            .node_for_expr(self.at_expr)
            .map(|ptr| ptr.text_range())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TixDiagnosticKind {
    TypeMismatch {
        expected: DiagTy,
        actual: DiagTy,
        /// Optional hint for the user (e.g. suggesting path concatenation).
        hint: Option<String>,
    },
    MissingField {
        field: SmolStr,
        available_fields: Vec<SmolStr>,
        suggestion: Option<SmolStr>,
    },
    UnexpectedField {
        field: SmolStr,
        expected_fields: Vec<SmolStr>,
        suggestion: Option<SmolStr>,
    },
    InvalidBinOp {
        op: OverloadBinOp,
        lhs_ty: DiagTy,
        rhs_ty: DiagTy,
    },
    InvalidAttrMerge {
        lhs_ty: DiagTy,
        rhs_ty: DiagTy,
    },
    UnresolvedName {
        name: SmolStr,
    },
    AnnotationArityMismatch {
        name: SmolStr,
        annotation_arity: usize,
        expression_arity: usize,
    },
    AnnotationUnchecked {
        name: SmolStr,
        reason: SmolStr,
    },
    /// Two bindings in the same attrset or let-block define the same key.
    /// Nix allows this (the second silently overwrites the first), but it
    /// is almost always a mistake.
    DuplicateKey {
        key: SmolStr,
        /// Syntax span of the first definition.
        first: AstPtr,
        /// Syntax span of the duplicate definition.
        second: AstPtr,
    },
    /// The source failed to parse. Carries its own span: the error may not
    /// belong to any expression.
    SyntaxError {
        message: String,
        range: rnix::TextRange,
    },
    /// A static lint finding, with its own span.
    Lint {
        lint: Lint,
        range: rnix::TextRange,
    },
    /// An imported file could not be found on disk.
    ImportNotFound {
        path: String,
    },
    /// A doc comment type annotation could not be parsed.
    AnnotationParseError {
        /// The annotated name, when known.
        name: Option<SmolStr>,
        error: SmolStr,
        /// The malformed text, for errors found at lowering.
        range: Option<rnix::TextRange>,
    },
    /// Inference was aborted due to memory pressure (RSS limit exceeded).
    /// Bindings inferred before the limit was reached still have types;
    /// only the remaining ones are missing.
    InferenceAborted {
        /// Names of bindings that were not inferred before the abort.
        /// Empty if all bindings were inferred but expression-level types
        /// were skipped.
        missing_bindings: Vec<SmolStr>,
    },
    /// Bindings whose inference passed the budget; their type is `any`.
    BudgetExceeded {
        names: Vec<SmolStr>,
    },
    /// An angle bracket import (e.g. `import <nixpkgs>`) was encountered.
    /// These require NIX_PATH resolution which tix doesn't implement.
    AngleBracketImport {
        path: String,
    },
    /// An imported file exists but is outside the files `tix check` checks.
    /// The resulting type is unconstrained (`?`). The LSP never emits this:
    /// it infers import targets on demand.
    ImportUnresolved {
        path: String,
    },
    /// A type that cannot be used in Nix string interpolation (`"${expr}"`).
    /// Nix only supports interpolation for strings, paths, and derivations
    /// (attrsets with `outPath`). Types like int, bool, float, null, lists,
    /// and lambdas require an explicit `toString` call.
    InvalidInterpolation {
        actual: DiagTy,
    },
    /// A type-level import (`import("./x.nix").T` or `typeof import("./x.nix")`)
    /// leads back to the file being checked. The referenced type is
    /// unconstrained (`?`).
    CyclicTypeImport {
        path: String,
    },
}

// ==============================================================================
// Diagnostic Error Codes
// ==============================================================================
//
// Every diagnostic has a stable error code (E001–E027) that appears in CLI
// output (`error[E001]: ...`) and as a clickable link in the LSP.  Once
// assigned, a code never changes meaning — new diagnostics get new codes.

const DOCS_BASE_URL: &str = "https://jrmurr.github.io/tix/diagnostics";

/// Every diagnostic's code and stable kebab-case name. Either one selects
/// the diagnostic in `suppress` settings.
pub const DIAGNOSTIC_NAMES: &[(&str, &str)] = &[
    ("E001", "type-mismatch"),
    ("E002", "missing-field"),
    ("E003", "invalid-bin-op"),
    ("E004", "invalid-attr-merge"),
    ("E005", "unresolved-name"),
    ("E006", "duplicate-key"),
    ("E007", "import-not-found"),
    ("E008", "inference-aborted"),
    ("E009", "annotation-arity-mismatch"),
    ("E010", "annotation-unchecked"),
    ("E011", "annotation-parse-error"),
    ("E012", "angle-bracket-import"),
    ("E013", "import-unresolved"),
    ("E014", "unknown-type"),
    ("E015", "invalid-interpolation"),
    ("E016", "cyclic-type-import"),
    ("E017", "unexpected-field"),
    ("E018", "syntax-error"),
    ("E019", "unused-binding"),
    ("E020", "unused-formal"),
    ("E021", "unused-with"),
    ("E022", "unnecessary-rec"),
    ("E023", "duplicate-formal"),
    ("E024", "url-literal"),
    ("E025", "legacy-let"),
    ("E026", "empty-inherit"),
    ("E027", "budget-exceeded"),
];

/// How serious a diagnostic is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Hint,
}

/// The code a diagnostic code or name stands for.
pub fn resolve_code(code_or_name: &str) -> Option<&'static str> {
    DIAGNOSTIC_NAMES
        .iter()
        .find(|(code, name)| *code == code_or_name || *name == code_or_name)
        .map(|(code, _)| *code)
}

impl TixDiagnosticKind {
    /// Stable error code for this diagnostic kind.
    pub fn code(&self) -> &'static str {
        match self {
            TixDiagnosticKind::TypeMismatch { .. } => "E001",
            TixDiagnosticKind::MissingField { .. } => "E002",
            TixDiagnosticKind::InvalidBinOp { .. } => "E003",
            TixDiagnosticKind::InvalidAttrMerge { .. } => "E004",
            TixDiagnosticKind::UnresolvedName { .. } => "E005",
            TixDiagnosticKind::DuplicateKey { .. } => "E006",
            TixDiagnosticKind::ImportNotFound { .. } => "E007",
            TixDiagnosticKind::InferenceAborted { .. } => "E008",
            TixDiagnosticKind::BudgetExceeded { .. } => "E027",
            TixDiagnosticKind::AnnotationArityMismatch { .. } => "E009",
            TixDiagnosticKind::AnnotationUnchecked { .. } => "E010",
            TixDiagnosticKind::AnnotationParseError { .. } => "E011",
            TixDiagnosticKind::AngleBracketImport { .. } => "E012",
            TixDiagnosticKind::ImportUnresolved { .. } => "E013",
            TixDiagnosticKind::InvalidInterpolation { .. } => "E015",
            TixDiagnosticKind::CyclicTypeImport { .. } => "E016",
            TixDiagnosticKind::UnexpectedField { .. } => "E017",
            TixDiagnosticKind::SyntaxError { .. } => "E018",
            TixDiagnosticKind::Lint { lint, .. } => match lint {
                Lint::UnusedBinding { .. } => "E019",
                Lint::UnusedFormal { .. } => "E020",
                Lint::UnusedWith => "E021",
                Lint::UnnecessaryRec => "E022",
                Lint::DuplicateFormal { .. } => "E023",
                Lint::UrlLiteral => "E024",
                Lint::LegacyLet => "E025",
                Lint::EmptyInherit => "E026",
            },
        }
    }

    /// The span of a diagnostic that carries its own rather than an
    /// expression's.
    pub fn own_range(&self) -> Option<rnix::TextRange> {
        match self {
            TixDiagnosticKind::SyntaxError { range, .. }
            | TixDiagnosticKind::Lint { range, .. } => Some(*range),
            TixDiagnosticKind::AnnotationParseError { range, .. } => *range,
            _ => None,
        }
    }

    /// Stable kebab-case name for this diagnostic kind.
    pub fn name(&self) -> &'static str {
        let code = self.code();
        DIAGNOSTIC_NAMES
            .iter()
            .find(|(c, _)| *c == code)
            .map(|(_, name)| *name)
            .expect("every code has a name")
    }

    /// URL to the documentation page for this error code.
    pub fn docs_url(&self) -> String {
        let code = self.code().to_ascii_lowercase();
        format!("{DOCS_BASE_URL}/{code}.html")
    }

    pub fn severity(&self) -> Severity {
        match self {
            TixDiagnosticKind::Lint {
                lint: Lint::UnusedFormal { args: Some(_), .. },
                ..
            }
            | TixDiagnosticKind::Lint {
                lint: Lint::UnusedFormal { ellipsis: true, .. },
                ..
            } => Severity::Hint,
            TixDiagnosticKind::Lint {
                lint: Lint::DuplicateFormal { .. },
                ..
            } => Severity::Error,
            TixDiagnosticKind::Lint { .. }
            | TixDiagnosticKind::UnresolvedName { .. }
            | TixDiagnosticKind::AnnotationArityMismatch { .. }
            | TixDiagnosticKind::AnnotationUnchecked { .. }
            | TixDiagnosticKind::AnnotationParseError { .. }
            | TixDiagnosticKind::DuplicateKey { .. }
            | TixDiagnosticKind::ImportNotFound { .. }
            | TixDiagnosticKind::InferenceAborted { .. }
            | TixDiagnosticKind::BudgetExceeded { .. }
            | TixDiagnosticKind::AngleBracketImport { .. }
            | TixDiagnosticKind::ImportUnresolved { .. }
            | TixDiagnosticKind::CyclicTypeImport { .. } => Severity::Warning,
            _ => Severity::Error,
        }
    }

    /// Whether this diagnostic is a warning or hint (true) or an error (false).
    pub fn is_warning(&self) -> bool {
        self.severity() != Severity::Error
    }
}

impl fmt::Display for TixDiagnosticKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let dc = DisplayConfig::diagnostic();
        match self {
            TixDiagnosticKind::TypeMismatch {
                expected,
                actual,
                hint,
            } => {
                write!(
                    f,
                    "type mismatch: expected `{}`, got `{}`",
                    expected.display_truncated(&dc),
                    actual.display_truncated(&dc)
                )?;
                if let Some(hint) = hint {
                    write!(f, "\nhint: {hint}")?;
                }
                Ok(())
            }
            TixDiagnosticKind::MissingField {
                field,
                available_fields,
                suggestion,
            } => {
                write!(f, "missing field `{field}`")?;
                if let Some(suggestion) = suggestion {
                    write!(f, ", did you mean `{suggestion}`?")?;
                }
                if !available_fields.is_empty() {
                    write!(f, " (available fields: ")?;
                    for (i, name) in available_fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "`{name}`")?;
                    }
                    write!(f, ")")?;
                }
                Ok(())
            }
            TixDiagnosticKind::UnexpectedField {
                field,
                expected_fields,
                suggestion,
            } => {
                write!(f, "unexpected field `{field}`")?;
                if let Some(suggestion) = suggestion {
                    write!(f, ", did you mean `{suggestion}`?")?;
                }
                if !expected_fields.is_empty() {
                    write!(f, " (expected fields: ")?;
                    for (i, name) in expected_fields.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "`{name}`")?;
                    }
                    write!(f, ")")?;
                }
                Ok(())
            }
            TixDiagnosticKind::InvalidBinOp { op, lhs_ty, rhs_ty } => {
                write!(
                    f,
                    "cannot apply `{op}` to `{}` and `{}`",
                    lhs_ty.display_truncated(&dc),
                    rhs_ty.display_truncated(&dc)
                )
            }
            TixDiagnosticKind::InvalidAttrMerge { lhs_ty, rhs_ty } => {
                write!(
                    f,
                    "cannot merge `{}` with `{}`: both sides must be attribute sets",
                    lhs_ty.display_truncated(&dc),
                    rhs_ty.display_truncated(&dc)
                )
            }
            TixDiagnosticKind::UnresolvedName { name } => {
                write!(f, "unresolved name `{name}`")
            }
            TixDiagnosticKind::AnnotationArityMismatch {
                name,
                annotation_arity,
                expression_arity,
            } => {
                write!(
                    f,
                    "annotation for `{name}` has arity {annotation_arity} but expression has {expression_arity} parameters; skipping"
                )
            }
            TixDiagnosticKind::AnnotationUnchecked { name, reason } => {
                write!(
                    f,
                    "annotation for `{name}` accepted but not verified: {reason}"
                )
            }
            TixDiagnosticKind::AnnotationParseError {
                name: Some(name),
                error,
                ..
            } => {
                write!(f, "type annotation for `{name}` failed to parse: {error}")
            }
            TixDiagnosticKind::AnnotationParseError {
                name: None, error, ..
            } => {
                write!(f, "type annotation failed to parse: {error}")
            }
            TixDiagnosticKind::DuplicateKey { key, .. } => {
                write!(f, "duplicate key `{key}` in binding set")
            }
            TixDiagnosticKind::ImportNotFound { path } => {
                write!(f, "import target not found: {path}")
            }
            TixDiagnosticKind::SyntaxError { message, .. } => {
                write!(f, "syntax error: {message}")
            }
            TixDiagnosticKind::Lint { lint, .. } => write_lint(f, lint),
            TixDiagnosticKind::AngleBracketImport { path } => {
                write!(
                    f,
                    "cannot resolve angle bracket import `{path}` — add a type annotation or stub"
                )
            }
            TixDiagnosticKind::ImportUnresolved { path } => {
                write!(
                    f,
                    "imported file `{path}` is not among the checked files, so its type is unknown — add it to [project] includes in tix.toml"
                )
            }
            TixDiagnosticKind::CyclicTypeImport { path } => {
                write!(
                    f,
                    "type import of `{path}` is cyclic — it leads back to this file; the imported type is unconstrained"
                )
            }
            TixDiagnosticKind::InvalidInterpolation { actual } => {
                write!(
                    f,
                    "`{}` cannot be used in string interpolation; \
                     use `toString` to convert it explicitly",
                    actual.display_truncated(&dc)
                )
            }
            TixDiagnosticKind::InferenceAborted { missing_bindings } => {
                if missing_bindings.is_empty() {
                    write!(
                        f,
                        "type inference aborted (memory limit exceeded) — partial results are available for bindings inferred before the limit was reached"
                    )
                } else if missing_bindings.len() <= 5 {
                    let names = missing_bindings
                        .iter()
                        .map(|n| format!("`{n}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(f, "type inference aborted (memory limit exceeded) — missing types for: {names}")
                } else {
                    let shown = missing_bindings[..5]
                        .iter()
                        .map(|n| format!("`{n}`"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    write!(
                        f,
                        "type inference aborted (memory limit exceeded) — missing types for: {shown}, and {} more",
                        missing_bindings.len() - 5
                    )
                }
            }
            TixDiagnosticKind::BudgetExceeded { names } => {
                let names: Vec<_> = names.iter().map(|n| format!("`{n}`")).collect();
                write!(
                    f,
                    "inference budget exceeded for {}; its type is `any`",
                    names.join(", ")
                )
            }
        }
    }
}

fn write_lint(f: &mut fmt::Formatter<'_>, lint: &Lint) -> fmt::Result {
    match lint {
        Lint::UnusedBinding { name } => write!(f, "unused binding `{name}`"),
        Lint::UnusedFormal {
            name, args: None, ..
        } => write!(f, "unused formal `{name}`"),
        Lint::UnusedFormal {
            name,
            args: Some(args),
            ..
        } => write!(f, "unused formal `{name}` (may be used through `{args}`)"),
        Lint::UnusedWith => write!(f, "unused `with`: no name in its body resolves through it"),
        Lint::UnnecessaryRec => write!(f, "unnecessary `rec`: no binding refers to another"),
        Lint::DuplicateFormal { name } => write!(f, "duplicate formal `{name}`"),
        Lint::UrlLiteral => write!(f, "URL literals are deprecated; use a string"),
        Lint::LegacyLet => write!(f, "`let {{ body = ...; }}` is deprecated; use `let ... in`"),
        Lint::EmptyInherit => write!(f, "empty `inherit`"),
    }
}

impl fmt::Display for TixDiagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.kind)
    }
}

// ==============================================================================
// Edit Distance (Levenshtein)
// ==============================================================================

/// Standard Levenshtein edit distance between two strings.
pub fn edit_distance(a: &str, b: &str) -> usize {
    let a_len = a.len();
    let b_len = b.len();

    if a_len == 0 {
        return b_len;
    }
    if b_len == 0 {
        return a_len;
    }

    // Use a single row for the DP table (space optimization).
    let mut prev_row: Vec<usize> = (0..=b_len).collect();
    let mut curr_row = vec![0; b_len + 1];

    for (i, a_char) in a.chars().enumerate() {
        curr_row[0] = i + 1;

        for (j, b_char) in b.chars().enumerate() {
            let cost = if a_char == b_char { 0 } else { 1 };
            curr_row[j + 1] = (prev_row[j] + cost)
                .min(prev_row[j + 1] + 1)
                .min(curr_row[j] + 1);
        }

        std::mem::swap(&mut prev_row, &mut curr_row);
    }

    prev_row[b_len]
}

/// Find the best match for `needle` among `candidates`, returning it only if
/// the edit distance is within a reasonable threshold. The threshold is roughly
/// half the length of the needle (rounded up), capped at 3, and requiring at
/// least distance 1 (no exact matches — those wouldn't be missing).
pub fn suggest_similar<'a>(
    needle: &str,
    candidates: impl IntoIterator<Item = &'a SmolStr>,
) -> Option<SmolStr> {
    let max_dist = needle.len().div_ceil(2).clamp(1, 3);

    let mut best: Option<(SmolStr, usize)> = None;

    for candidate in candidates {
        let dist = edit_distance(needle, candidate);
        if dist == 0 || dist > max_dist {
            continue;
        }
        if best.as_ref().is_none_or(|(_, best_dist)| dist < *best_dist) {
            best = Some((candidate.clone(), dist));
        }
    }

    best.map(|(name, _)| name)
}

// ==============================================================================
// InferenceError → TixDiagnostic conversion
// ==============================================================================

/// Canonicalize a `Ty<TyId>` into an arena-interned `SRef`.
///
/// Compound types (Lambda, List, AttrSet, etc.) require their child `TyId`s to
/// be canonicalized via `canonicalize_standalone` and then interned so that the
/// resulting `SRef` children are valid indices into the same arena.
///
/// Leaf types (Primitive, TyVar) are interned directly without recursion.
/// `Frozen` types are imported from their own arena into the local one.
fn canonicalize_ty_structural(
    ty: &lang_ty::Ty<TyId>,
    table: &TypeStorage,
    arena: &mut SArena,
    lit: LitDisplay,
) -> SRef {
    // Inline helper: canonicalize a child TyId and intern the resulting node.
    // Defined as a macro rather than a closure to avoid borrow-checker complaints
    // about `arena` being captured by the closure while also needed in the match arms.
    //
    // TODO: once canonicalize_standalone is updated to accept a `&mut SArena`
    // and return `TyRef` directly, remove the `arena.intern(...)` wrapper here.
    macro_rules! child {
        ($ty_id:expr, $pol:expr) => {{
            let (src_arena, src_ty) =
                canonicalize_standalone_lits(table, $ty_id, $pol, lit.value_lits());
            let mut cache = rustc_hash::FxHashMap::default();
            lang_ty::arena::import_from_arena(arena, &src_arena, src_ty, &mut cache)
        }};
    }

    match ty {
        lang_ty::Ty::Primitive(p) => arena.intern(SNode::Primitive(*p)),
        lang_ty::Ty::Top => arena.intern(SNode::Top),
        lang_ty::Ty::Bottom => arena.intern(SNode::Bottom),
        lang_ty::Ty::StrLit(text) => match lit {
            LitDisplay::Exact => arena.intern(SNode::StrLit(text.clone(), LitOrigin::Declared)),
            LitDisplay::Widened => arena.intern(SNode::Primitive(lang_ty::PrimitiveTy::String)),
        },
        lang_ty::Ty::TyVar(x) => arena.intern(SNode::TyVar(*x)),
        lang_ty::Ty::List(elem) => {
            let c_elem = child!(*elem, Polarity::Positive);
            arena.intern(SNode::List(c_elem))
        }
        lang_ty::Ty::Lambda { param, body } => {
            let c_param = child!(*param, Polarity::Negative);
            let c_body = child!(*body, Polarity::Positive);
            arena.intern(SNode::Lambda {
                param: c_param,
                body: c_body,
            })
        }
        lang_ty::Ty::AttrSet(attr) => {
            // Canonicalize each field and the dynamic field type before interning
            // the attrset node, since intern() requires all children to already
            // be valid indices in this arena.
            let fields: lang_ty::FieldMap<_> = attr
                .fields
                .iter()
                .map(|(k, &v)| (k.clone(), child!(v, Polarity::Positive)))
                .collect();
            let dyn_ty = attr.dyn_ty.map(|d| child!(d, Polarity::Positive));
            // Defaults are left out: they are noise in an error message.
            arena.intern(SNode::AttrSet(lang_ty::AttrSetTy {
                fields,
                dyn_ty,
                open: attr.open,
                extras: lang_ty::Extras::new(attr.optional_fields().clone(), Default::default()),
            }))
        }
        lang_ty::Ty::Neg(inner) => {
            let c_inner = child!(*inner, Polarity::Positive);
            arena.intern(SNode::Neg(c_inner))
        }
        lang_ty::Ty::Pred(asserted) => {
            let c_asserted = child!(*asserted, Polarity::Positive);
            arena.intern(SNode::Pred(c_asserted))
        }
        lang_ty::Ty::Inter(a, b) => {
            let ca = child!(*a, Polarity::Positive);
            let cb = child!(*b, Polarity::Positive);
            arena.intern(SNode::Intersection(vec![ca, cb]))
        }
        lang_ty::Ty::Union(a, b) => {
            let ca = child!(*a, Polarity::Positive);
            let cb = child!(*b, Polarity::Positive);
            arena.intern(SNode::Union(vec![ca, cb]))
        }
        lang_ty::Ty::Named(name, inner) => {
            let c = child!(*inner, Polarity::Positive);
            arena.intern(SNode::Named(name.clone(), c))
        }
        // An imported part: its scheme node.
        lang_ty::Ty::Frozen(frozen) => {
            arena.intern(SNode::Import(frozen.ty.clone(), lang_ty::OWN_SLOT))
        }
        lang_ty::Ty::Map { src, mapper, mods } => {
            let src = child!(*src, Polarity::Positive);
            let mapper = child!(*mapper, Polarity::Positive);
            let mods = *mods;
            arena.intern(SNode::Map { src, mapper, mods })
        }
        lang_ty::Ty::KeyOp(op) => {
            let op = op.map(|&arg| child!(arg, Polarity::Positive));
            crate::key_ops::reduce_output_key_op(arena, &op, None)
                .unwrap_or_else(|| arena.intern(SNode::KeyOp(op)))
        }
    }
}

/// How a diagnostic shows a literal string type at the top of a mismatch.
#[derive(Clone, Copy)]
enum LitDisplay {
    Exact,
    /// As `string`: the literal is not what the mismatch is about.
    Widened,
}

impl LitDisplay {
    fn value_lits(self) -> ValueLits {
        match self {
            LitDisplay::Exact => ValueLits::Exact,
            LitDisplay::Widened => ValueLits::Widened,
        }
    }
}

/// Whether a literal string type occurs in `ty`.
fn mentions_str_lit(arena: &SArena, ty: SRef) -> bool {
    if matches!(arena.get(ty), SNode::StrLit(..)) {
        return true;
    }

    let mut found = false;
    arena
        .get(ty)
        .for_each_child(&mut |child| found = found || mentions_str_lit(arena, child));
    found
}

/// `a` and `b` of `arena`, rendered into one display arena, value literals
/// shown as `lits` says for each.
fn render_pair(
    arena: &SArena,
    a: SRef,
    b: SRef,
    lits: [LitDisplay; 2],
) -> (Arc<TypeArena>, TyRef, TyRef) {
    let mut renderer = Renderer::new(arena);
    let a = renderer.render_lits(arena, a, lits[0].value_lits());
    let b = renderer.render_lits(arena, b, lits[1].value_lits());
    (Arc::new(renderer.finish()), a, b)
}

/// Wrap a `TyRef` and the arena it lives in as a self-contained `DiagTy`.
fn make_diag_ty(arena: Arc<TypeArena>, ty: TyRef) -> DiagTy {
    DiagTy(OwnedTy::new(arena, ty))
}

/// Check whether a TypeMismatch deserves a contextual hint and, if so, return
/// one. Currently recognised cases:
///
/// 1. **expected=path, actual=string on a StringInterpolation** — suggest path
///    concatenation with `+`.
/// 2. **expected=string, actual=non-string** — suggest `toString` (and
///    `"${...}"` when the actual type supports Nix string interpolation).
fn type_mismatch_hint(
    arena: &TypeArena,
    expected: lang_ty::TyRef,
    actual: lang_ty::TyRef,
    at_expr: ExprId,
    module: &Module,
) -> Option<String> {
    use lang_ty::PrimitiveTy;

    // Case 1: string interpolation used where path is expected.
    let is_expected_path = matches!(arena.get(expected), OutputTy::Primitive(PrimitiveTy::Path));
    let is_actual_string = matches!(arena.get(actual), OutputTy::Primitive(PrimitiveTy::String));

    if is_expected_path
        && is_actual_string
        && matches!(&module[at_expr], Expr::StringInterpolation(_))
    {
        return Some(
            "string interpolation always produces `string`; \
             use `path + \"/suffix\"` to preserve the `path` type"
                .to_string(),
        );
    }

    // Case 2: non-string passed where string is expected (Nix coercion).
    let is_expected_string = matches!(
        arena.get(expected),
        OutputTy::Primitive(PrimitiveTy::String)
    );
    if !is_expected_string || is_actual_string {
        return None;
    }

    if supports_string_interpolation(arena, actual) {
        return Some(
            "Nix coerces this type to `string` implicitly; \
             use `toString expr` or `\"${...}\"` to make the conversion explicit"
                .to_string(),
        );
    }

    if supports_to_string(arena, actual) {
        return Some("use `toString expr` to convert it to `string`".to_string());
    }

    None
}

/// Whether `builtins.toString` accepts a type: everything interpolation
/// accepts, plus int, float, bool, null and lists of those. Functions fail.
fn supports_to_string(arena: &TypeArena, ty: lang_ty::TyRef) -> bool {
    match arena.get(ty) {
        OutputTy::Primitive(_) => true,
        OutputTy::List(elem) => supports_to_string(arena, *elem),
        OutputTy::Named(_, inner) => supports_to_string(arena, *inner),
        OutputTy::Union(members) => members.iter().all(|m| supports_to_string(arena, *m)),
        _ => supports_string_interpolation(arena, ty),
    }
}

/// Whether a type supports Nix's `"${expr}"` string interpolation.
///
/// In Nix, interpolation works for strings, paths, and derivations (attrsets
/// with `outPath`). It does NOT work for int, bool, float, null, lists, or
/// lambdas — those require an explicit `toString` call.
fn supports_string_interpolation(arena: &TypeArena, ty: lang_ty::TyRef) -> bool {
    match arena.get(ty) {
        OutputTy::Primitive(lang_ty::PrimitiveTy::String)
        | OutputTy::Primitive(lang_ty::PrimitiveTy::Path)
        | OutputTy::StrLit(_)
        | OutputTy::AttrSet(_) => true,
        OutputTy::Named(_, inner) => supports_string_interpolation(arena, *inner),
        OutputTy::Union(members) => members
            .iter()
            .all(|m| supports_string_interpolation(arena, *m)),
        _ => false,
    }
}

/// Convert a single `LocatedError` into a `TixDiagnostic`.
///
/// Each error gets its own arena so that diagnostics are fully self-contained
/// and can be stored, cloned, or compared without keeping the TypeStorage alive.
fn error_to_diagnostic(
    error: &LocatedError,
    table: &TypeStorage,
    module: &Module,
) -> TixDiagnostic {
    let kind = match &error.payload {
        InferenceError::TypeMismatch(pair) => {
            let mut arena = SArena::new();
            let expected =
                canonicalize_ty_structural(&pair.1, table, &mut arena, LitDisplay::Exact);
            // `"c"` against `"a" | "b"`, but `string` against `int`.
            let actual_lit = if mentions_str_lit(&arena, expected) {
                LitDisplay::Exact
            } else {
                LitDisplay::Widened
            };
            let actual = canonicalize_ty_structural(&pair.0, table, &mut arena, actual_lit);
            let (arena, expected, actual) =
                render_pair(&arena, expected, actual, [LitDisplay::Exact, actual_lit]);

            // When expected=path and actual=string, check if the expression is
            // a StringInterpolation — suggest using path concatenation instead.
            let hint = type_mismatch_hint(&arena, expected, actual, error.at_expr, module);

            TixDiagnosticKind::TypeMismatch {
                expected: make_diag_ty(Arc::clone(&arena), expected),
                actual: make_diag_ty(Arc::clone(&arena), actual),
                hint,
            }
        }
        InferenceError::MissingField { field, available } => {
            let suggestion = suggest_similar(field, available.iter());
            TixDiagnosticKind::MissingField {
                field: field.clone(),
                available_fields: available.clone(),
                suggestion,
            }
        }
        InferenceError::UnexpectedField { field, expected } => {
            let suggestion = suggest_similar(field, expected.iter());
            TixDiagnosticKind::UnexpectedField {
                field: field.clone(),
                expected_fields: expected.clone(),
                suggestion,
            }
        }
        InferenceError::InvalidBinOp(triple) => {
            let mut arena = SArena::new();
            let lhs_ty =
                canonicalize_ty_structural(&triple.1, table, &mut arena, LitDisplay::Widened);
            let rhs_ty =
                canonicalize_ty_structural(&triple.2, table, &mut arena, LitDisplay::Widened);
            let (arena, lhs_ty, rhs_ty) =
                render_pair(&arena, lhs_ty, rhs_ty, [LitDisplay::Widened; 2]);
            TixDiagnosticKind::InvalidBinOp {
                op: triple.0,
                lhs_ty: make_diag_ty(Arc::clone(&arena), lhs_ty),
                rhs_ty: make_diag_ty(Arc::clone(&arena), rhs_ty),
            }
        }
        InferenceError::InvalidAttrMerge(pair) => {
            let mut arena = SArena::new();
            let lhs_ty =
                canonicalize_ty_structural(&pair.0, table, &mut arena, LitDisplay::Widened);
            let rhs_ty =
                canonicalize_ty_structural(&pair.1, table, &mut arena, LitDisplay::Widened);
            let (arena, lhs_ty, rhs_ty) =
                render_pair(&arena, lhs_ty, rhs_ty, [LitDisplay::Widened; 2]);
            TixDiagnosticKind::InvalidAttrMerge {
                lhs_ty: make_diag_ty(Arc::clone(&arena), lhs_ty),
                rhs_ty: make_diag_ty(Arc::clone(&arena), rhs_ty),
            }
        }
    };

    TixDiagnostic {
        at_expr: error.at_expr,
        kind,
    }
}

/// Convert a `LocatedWarning` into a `TixDiagnostic`.
fn warning_to_diagnostic(warning: &LocatedWarning) -> TixDiagnostic {
    let kind = match &warning.payload {
        Warning::UnresolvedName(name) => TixDiagnosticKind::UnresolvedName { name: name.clone() },
        Warning::AnnotationArityMismatch {
            name,
            annotation_arity,
            expression_arity,
        } => TixDiagnosticKind::AnnotationArityMismatch {
            name: name.clone(),
            annotation_arity: *annotation_arity,
            expression_arity: *expression_arity,
        },
        Warning::AnnotationUnchecked { name, reason } => TixDiagnosticKind::AnnotationUnchecked {
            name: name.clone(),
            reason: reason.clone(),
        },
        Warning::AnnotationParseError { name, error } => TixDiagnosticKind::AnnotationParseError {
            name: Some(name.clone()),
            error: error.clone(),
            range: None,
        },
        Warning::BudgetExceeded { names } => TixDiagnosticKind::BudgetExceeded {
            names: names.clone(),
        },
    };

    TixDiagnostic {
        at_expr: warning.at_expr,
        kind,
    }
}

/// Convert a batch of `LocatedError`s into `TixDiagnostic`s.
pub fn errors_to_diagnostics(
    errors: &[LocatedError],
    table: &TypeStorage,
    module: &Module,
) -> Vec<TixDiagnostic> {
    errors
        .iter()
        .map(|e| error_to_diagnostic(e, table, module))
        .collect()
}

/// Convert a batch of `LocatedWarning`s into `TixDiagnostic`s.
pub fn warnings_to_diagnostics(warnings: &[Located<Warning>]) -> Vec<TixDiagnostic> {
    warnings.iter().map(warning_to_diagnostic).collect()
}

// ==============================================================================
// Suppression Filtering
// ==============================================================================

/// Filter out diagnostics on lines suppressed by `# tix-ignore`.
///
/// `line_of` maps a byte offset to its 0-indexed line. Diagnostics without a
/// source location are kept.
pub fn filter_ignored_diagnostics(
    diagnostics: &mut Vec<TixDiagnostic>,
    ignore_lines: &rustc_hash::FxHashSet<u32>,
    source_map: &lang_ast::ModuleSourceMap,
    line_of: impl Fn(u32) -> u32,
) {
    if ignore_lines.is_empty() {
        return;
    }

    diagnostics.retain(|diag| {
        diag.range(source_map)
            .is_none_or(|range| !ignore_lines.contains(&line_of(range.start().into())))
    });
}

/// Convert lowering-phase diagnostics into `TixDiagnostic`s.
///
/// Lowering diagnostics carry their own `AstPtr` spans (they don't have an
/// `ExprId` location). We use `fallback_expr` (typically `module.entry_expr`)
/// for the `at_expr` field; the rendering code in CLI and LSP uses the
/// embedded spans directly for `DuplicateKey` and `SyntaxError`.
pub fn lower_diagnostics_to_tix(
    lower_diags: &[lang_ast::LowerDiagnostic],
    fallback_expr: ExprId,
) -> Vec<TixDiagnostic> {
    lower_diags
        .iter()
        .map(|ld| match ld {
            lang_ast::LowerDiagnostic::DuplicateKey { key, first, second } => TixDiagnostic {
                at_expr: fallback_expr,
                kind: TixDiagnosticKind::DuplicateKey {
                    key: key.clone(),
                    first: *first,
                    second: *second,
                },
            },
            lang_ast::LowerDiagnostic::SyntaxError { message, range } => TixDiagnostic {
                at_expr: fallback_expr,
                kind: TixDiagnosticKind::SyntaxError {
                    message: message.clone(),
                    range: *range,
                },
            },
            lang_ast::LowerDiagnostic::Lint { lint, range } => TixDiagnostic {
                at_expr: fallback_expr,
                kind: TixDiagnosticKind::Lint {
                    lint: lint.clone(),
                    range: *range,
                },
            },
            lang_ast::LowerDiagnostic::AnnotationError {
                name,
                message,
                range,
            } => TixDiagnostic {
                at_expr: fallback_expr,
                kind: TixDiagnosticKind::AnnotationParseError {
                    name: name.clone(),
                    error: message.into(),
                    range: Some(*range),
                },
            },
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use lang_ty::{OwnedTy, TypeArena};

    use super::*;

    /// Construct a `DiagTy` for a primitive type, for use in test assertions.
    ///
    /// `DiagTy::PartialEq` compares by display string, so two `DiagTy` values
    /// wrapping the same primitive type will compare equal even if they live in
    /// different arenas.
    fn prim_owned(p: lang_ty::PrimitiveTy) -> DiagTy {
        let mut arena = TypeArena::new();
        let ty = arena.intern(OutputTy::Primitive(p));
        DiagTy(OwnedTy::new(Arc::new(arena), ty))
    }

    #[test]
    fn edit_distance_identical() {
        assert_eq!(edit_distance("foo", "foo"), 0);
    }

    #[test]
    fn edit_distance_single_substitution() {
        assert_eq!(edit_distance("foo", "fop"), 1);
    }

    #[test]
    fn edit_distance_transposition_is_two() {
        assert_eq!(edit_distance("bar", "bra"), 2);
    }

    #[test]
    fn edit_distance_empty() {
        assert_eq!(edit_distance("", "abc"), 3);
        assert_eq!(edit_distance("abc", ""), 3);
        assert_eq!(edit_distance("", ""), 0);
    }

    #[test]
    fn suggest_similar_finds_close_match() {
        let candidates: Vec<SmolStr> = vec!["foo".into(), "bar".into(), "baz".into()];
        assert_eq!(
            suggest_similar("bra", candidates.iter()),
            Some(SmolStr::from("bar"))
        );
    }

    #[test]
    fn suggest_similar_rejects_distant_names() {
        let candidates: Vec<SmolStr> = vec!["foo".into(), "bar".into()];
        assert_eq!(suggest_similar("xyz", candidates.iter()), None);
    }

    #[test]
    fn suggest_similar_rejects_exact_match() {
        let candidates: Vec<SmolStr> = vec!["foo".into()];
        assert_eq!(suggest_similar("foo", candidates.iter()), None);
    }

    #[test]
    fn suggest_similar_no_false_positive_for_very_different() {
        let candidates: Vec<SmolStr> = vec!["foo".into()];
        assert_eq!(
            suggest_similar("completely_different", candidates.iter()),
            None
        );
    }

    #[test]
    fn type_mismatch_display() {
        let kind = TixDiagnosticKind::TypeMismatch {
            expected: prim_owned(lang_ty::PrimitiveTy::String),
            actual: prim_owned(lang_ty::PrimitiveTy::Int),
            hint: None,
        };
        assert_eq!(
            kind.to_string(),
            "type mismatch: expected `string`, got `int`"
        );
    }

    #[test]
    fn missing_field_display_with_suggestion() {
        let kind = TixDiagnosticKind::MissingField {
            field: "bra".into(),
            available_fields: vec!["foo".into(), "bar".into(), "baz".into()],
            suggestion: Some("bar".into()),
        };
        let msg = kind.to_string();
        assert!(msg.contains("missing field `bra`"));
        assert!(msg.contains("did you mean `bar`?"));
        assert!(msg.contains("available fields:"));
    }

    #[test]
    fn missing_field_display_without_suggestion() {
        let kind = TixDiagnosticKind::MissingField {
            field: "xyz".into(),
            available_fields: vec!["foo".into(), "bar".into()],
            suggestion: None,
        };
        let msg = kind.to_string();
        assert!(msg.contains("missing field `xyz`"));
        assert!(!msg.contains("did you mean"));
    }

    #[test]
    fn invalid_bin_op_display() {
        let kind = TixDiagnosticKind::InvalidBinOp {
            op: OverloadBinOp::Sub,
            lhs_ty: prim_owned(lang_ty::PrimitiveTy::String),
            rhs_ty: prim_owned(lang_ty::PrimitiveTy::Int),
        };
        assert_eq!(kind.to_string(), "cannot apply `-` to `string` and `int`");
    }

    #[test]
    fn invalid_attr_merge_display() {
        let kind = TixDiagnosticKind::InvalidAttrMerge {
            lhs_ty: prim_owned(lang_ty::PrimitiveTy::Int),
            rhs_ty: prim_owned(lang_ty::PrimitiveTy::Int),
        };
        let msg = kind.to_string();
        assert!(msg.contains("cannot merge"));
        assert!(msg.contains("both sides must be attribute sets"));
    }

    #[test]
    fn unresolved_name_display() {
        let kind = TixDiagnosticKind::UnresolvedName { name: "foo".into() };
        assert_eq!(kind.to_string(), "unresolved name `foo`");
    }

    #[test]
    fn annotation_unchecked_display() {
        let kind = TixDiagnosticKind::AnnotationUnchecked {
            name: "dispatch".into(),
            reason: "intersection-of-function annotations are accepted as declared types but not verified against the body".into(),
        };
        let msg = kind.to_string();
        assert!(msg.contains("dispatch"));
        assert!(msg.contains("not verified"));
    }

    #[test]
    fn import_not_found_display() {
        let kind = TixDiagnosticKind::ImportNotFound {
            path: "/tmp/missing.nix".to_string(),
        };
        let msg = kind.to_string();
        assert!(msg.contains("import target not found"));
        assert!(msg.contains("/tmp/missing.nix"));
    }

    #[test]
    fn inference_aborted_display_no_missing() {
        let kind = TixDiagnosticKind::InferenceAborted {
            missing_bindings: vec![],
        };
        let msg = kind.to_string();
        assert!(msg.contains("aborted"));
        assert!(msg.contains("partial results"));
    }

    #[test]
    fn inference_aborted_display_with_missing() {
        let kind = TixDiagnosticKind::InferenceAborted {
            missing_bindings: vec!["x".into(), "y".into()],
        };
        let msg = kind.to_string();
        assert!(msg.contains("aborted"));
        assert!(msg.contains("`x`"));
        assert!(msg.contains("`y`"));
        assert!(!msg.contains("and"), "should not truncate for <=5 items");
    }

    #[test]
    fn inference_aborted_display_truncated() {
        let kind = TixDiagnosticKind::InferenceAborted {
            missing_bindings: vec![
                "a".into(),
                "b".into(),
                "c".into(),
                "d".into(),
                "e".into(),
                "f".into(),
                "g".into(),
            ],
        };
        let msg = kind.to_string();
        assert!(msg.contains("aborted"));
        assert!(msg.contains("`a`"));
        assert!(msg.contains("`e`"));
        assert!(msg.contains("and 2 more"));
    }

    // ==================================================================
    // Error codes
    // ==================================================================

    #[test]
    fn diagnostic_codes_are_stable() {
        assert_eq!(
            TixDiagnosticKind::TypeMismatch {
                expected: prim_owned(lang_ty::PrimitiveTy::Int),
                actual: prim_owned(lang_ty::PrimitiveTy::String),
                hint: None,
            }
            .code(),
            "E001"
        );
        assert_eq!(
            TixDiagnosticKind::InvalidBinOp {
                op: OverloadBinOp::Add,
                lhs_ty: prim_owned(lang_ty::PrimitiveTy::Int),
                rhs_ty: prim_owned(lang_ty::PrimitiveTy::String),
            }
            .code(),
            "E003"
        );
        assert_eq!(
            TixDiagnosticKind::AngleBracketImport {
                path: "<nixpkgs>".to_string(),
            }
            .code(),
            "E012"
        );
        assert_eq!(
            TixDiagnosticKind::ImportUnresolved {
                path: "/foo.nix".to_string(),
            }
            .code(),
            "E013"
        );
    }

    #[test]
    fn docs_url_format() {
        let kind = TixDiagnosticKind::TypeMismatch {
            expected: prim_owned(lang_ty::PrimitiveTy::Int),
            actual: prim_owned(lang_ty::PrimitiveTy::String),
            hint: None,
        };
        assert_eq!(
            kind.docs_url(),
            "https://jrmurr.github.io/tix/diagnostics/e001.html"
        );
    }

    #[test]
    fn is_warning_classification() {
        assert!(TixDiagnosticKind::UnresolvedName { name: "x".into() }.is_warning());
        assert!(TixDiagnosticKind::AngleBracketImport {
            path: "<nixpkgs>".to_string()
        }
        .is_warning());
        assert!(TixDiagnosticKind::ImportUnresolved {
            path: "/foo.nix".to_string()
        }
        .is_warning());
        assert!(!TixDiagnosticKind::TypeMismatch {
            expected: prim_owned(lang_ty::PrimitiveTy::Int),
            actual: prim_owned(lang_ty::PrimitiveTy::String),
            hint: None,
        }
        .is_warning());
    }

    // ==================================================================
    // New variant display
    // ==================================================================

    #[test]
    fn angle_bracket_import_display() {
        let kind = TixDiagnosticKind::AngleBracketImport {
            path: "<nixpkgs>".to_string(),
        };
        let msg = kind.to_string();
        assert!(msg.contains("angle bracket import"));
        assert!(msg.contains("<nixpkgs>"));
        assert!(msg.contains("stub"));
    }

    #[test]
    fn import_unresolved_display() {
        let kind = TixDiagnosticKind::ImportUnresolved {
            path: "/tmp/lib.nix".to_string(),
        };
        let msg = kind.to_string();
        assert_eq!(
            msg,
            "imported file `/tmp/lib.nix` is not among the checked files, so its type is unknown — add it to [project] includes in tix.toml"
        );
    }

    // ==================================================================
    // Codes and names
    // ==================================================================

    #[test]
    fn resolve_code_accepts_code_or_name() {
        assert_eq!(resolve_code("E005"), Some("E005"));
        assert_eq!(resolve_code("unresolved-name"), Some("E005"));
        assert_eq!(resolve_code("syntax-error"), Some("E018"));
        assert_eq!(resolve_code("unknown-type"), Some("E014"));
        assert_eq!(resolve_code("no-such-lint"), None);
    }

    #[test]
    fn codes_and_names_are_unique() {
        let codes: std::collections::HashSet<_> = DIAGNOSTIC_NAMES.iter().map(|d| d.0).collect();
        let names: std::collections::HashSet<_> = DIAGNOSTIC_NAMES.iter().map(|d| d.1).collect();
        assert_eq!(codes.len(), DIAGNOSTIC_NAMES.len());
        assert_eq!(names.len(), DIAGNOSTIC_NAMES.len());
    }

    /// Overrides the docs location; the Nix build keeps docs out of the
    /// crate source.
    const DOCS_ENV: &str = "TIX_DIAGNOSTIC_DOCS";

    /// Each code has a docs page, listed with its name in the index.
    #[test]
    fn every_code_is_documented() {
        let docs = std::env::var_os(DOCS_ENV).map_or_else(
            || std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/src/diagnostics"),
            std::path::PathBuf::from,
        );
        let index = std::fs::read_to_string(docs.join("index.md")).unwrap();
        for (code, name) in DIAGNOSTIC_NAMES {
            let page = docs.join(format!("{}.md", code.to_ascii_lowercase()));
            assert!(page.exists(), "{code} has no page");
            let row = format!(
                "| [{code}](./{}.md) | `{name}` |",
                code.to_ascii_lowercase()
            );
            assert!(index.contains(&row), "index lacks {row}");
        }
    }

    fn lint(lint: lang_ast::lint::Lint) -> TixDiagnosticKind {
        TixDiagnosticKind::Lint {
            lint,
            range: rnix::TextRange::default(),
        }
    }

    #[test]
    fn lint_codes_names_and_severity() {
        use lang_ast::lint::Lint;

        let binding = lint(Lint::UnusedBinding { name: "x".into() });
        assert_eq!((binding.code(), binding.name()), ("E019", "unused-binding"));
        assert_eq!(binding.severity(), Severity::Warning);
        assert_eq!(binding.to_string(), "unused binding `x`");

        let closed = lint(Lint::UnusedFormal {
            name: "a".into(),
            args: None,
            ellipsis: false,
        });
        assert_eq!(closed.severity(), Severity::Warning);

        let via_args = lint(Lint::UnusedFormal {
            name: "a".into(),
            args: Some("args".into()),
            ellipsis: false,
        });
        assert_eq!(via_args.name(), "unused-formal");
        assert_eq!(via_args.severity(), Severity::Hint);

        let open = lint(Lint::UnusedFormal {
            name: "a".into(),
            args: None,
            ellipsis: true,
        });
        assert_eq!(open.severity(), Severity::Hint);

        let dup = lint(Lint::DuplicateFormal { name: "a".into() });
        assert_eq!(dup.severity(), Severity::Error);
        assert_eq!(lint(Lint::EmptyInherit).name(), "empty-inherit");
    }

    #[test]
    fn kind_name_matches_code() {
        let kind = TixDiagnosticKind::UnresolvedName { name: "x".into() };
        assert_eq!(kind.name(), "unresolved-name");
        assert_eq!(resolve_code(kind.name()), Some(kind.code()));
    }
}
