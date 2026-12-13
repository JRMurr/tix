// ==============================================================================
// TixDiagnostic -> LSP Diagnostic conversion
// ==============================================================================

use std::collections::HashSet;

use lang_ast::lint::Lint;
use lang_ast::{Module, ModuleSourceMap, NameId, NameKind};
use lang_check::diagnostic::{Severity, TixDiagnostic, TixDiagnosticKind};
use lang_check::CheckResult;
use lang_ty::OutputTy;
use lsp_types::{
    CodeDescription, Diagnostic, DiagnosticRelatedInformation, DiagnosticSeverity, DiagnosticTag,
    Location, NumberOrString, Range, Url,
};
use rowan::ast::AstNode;

use crate::config::{DiagnosticLevel, DiagnosticsConfig};
use crate::convert::LineIndex;
use tix_project::config::DiagnosticFilter;

/// Syntax-side inputs for [`build_lsp_diagnostics`], all from one analysis.
pub struct DiagnosticSource<'a> {
    pub module: &'a Module,
    pub source_map: &'a ModuleSourceMap,
    pub line_index: &'a LineIndex,
    pub root: &'a rnix::Root,
    pub source_text: &'a str,
}

/// Build the LSP diagnostics for one analyzed file: honors the diagnostics
/// config and the module's `# tix: nocheck` directive, applies `# tix-ignore`
/// line filtering, and appends unknown-type hints.
pub fn build_lsp_diagnostics(
    src: &DiagnosticSource,
    diagnostics: Vec<TixDiagnostic>,
    check_result: &CheckResult,
    uri: &Url,
    dc: &DiagnosticsConfig,
) -> Vec<Diagnostic> {
    if !dc.enable || src.module.nocheck {
        return vec![];
    }

    let filtered = if src.module.ignore_lines.is_empty() {
        diagnostics
    } else {
        lang_check::diagnostic::filter_ignored_diagnostics(
            diagnostics,
            &src.module.ignore_lines,
            src.source_map,
            src.root.syntax(),
            src.source_text,
        )
    };

    let mut diags = to_lsp_diagnostics(&filtered, src.source_map, src.line_index, src.root, uri);

    // Unknown types in a file that fails to parse are fallout of the parse
    // error, not a missing annotation.
    let unparsed = check_result
        .diagnostics
        .iter()
        .any(|d| matches!(d.kind, TixDiagnosticKind::SyntaxError { .. }));
    if unparsed {
        return diags;
    }

    diags.extend(unknown_type_diagnostics(
        check_result,
        src.module,
        src.source_map,
        src.line_index,
        src.root,
        dc.unknown_type,
    ));
    diags
}

/// Whether `filter` drops `diag` by its code.
pub fn suppressed(filter: &DiagnosticFilter, diag: &Diagnostic) -> bool {
    match &diag.code {
        Some(NumberOrString::String(code)) => filter.suppresses(code),
        _ => false,
    }
}

/// Convert collected TixDiagnostics into LSP diagnostics.
/// Each diagnostic is mapped to the source range of its associated expression,
/// falling back to the file start if the expression has no source location.
pub fn to_lsp_diagnostics(
    diagnostics: &[TixDiagnostic],
    source_map: &ModuleSourceMap,
    line_index: &LineIndex,
    root: &rnix::Root,
    uri: &Url,
) -> Vec<Diagnostic> {
    diagnostics
        .iter()
        .map(|diag| {
            // File-level diagnostics (like InferenceAborted) should only
            // highlight the first line, not the entire file.
            let (range, related_information) =
                if matches!(diag.kind, TixDiagnosticKind::InferenceAborted { .. }) {
                    (Range::new(Default::default(), Default::default()), None)
                } else if let Some(range) = diag.kind.own_range() {
                    (line_index.range(range), None)
                } else if let TixDiagnosticKind::DuplicateKey { first, second, .. } = &diag.kind {
                    // DuplicateKey carries its own AstPtr spans; point the diagnostic
                    // at the duplicate (second) definition for maximum visibility.
                    let second_node = second.to_node(root.syntax());
                    let range = line_index.range(second_node.text_range());

                    // Add related_information pointing to the first definition so
                    // users can navigate to it directly from the diagnostic.
                    let first_node = first.to_node(root.syntax());
                    let first_range = line_index.range(first_node.text_range());
                    let related = DiagnosticRelatedInformation {
                        location: Location {
                            uri: uri.clone(),
                            range: first_range,
                        },
                        message: "first defined here".to_string(),
                    };
                    (range, Some(vec![related]))
                } else {
                    let range = source_map
                        .node_for_expr(diag.at_expr)
                        .map(|ptr| {
                            let node = ptr.to_node(root.syntax());
                            line_index.range(node.text_range())
                        })
                        .unwrap_or_else(|| Range::new(Default::default(), Default::default()));
                    (range, None)
                };

            let severity = match diag.kind.severity() {
                // ImportUnresolved is hint-level (normal for unconfigured projects).
                _ if matches!(diag.kind, TixDiagnosticKind::ImportUnresolved { .. }) => {
                    DiagnosticSeverity::HINT
                }
                Severity::Hint => DiagnosticSeverity::HINT,
                Severity::Warning => DiagnosticSeverity::WARNING,
                Severity::Error => DiagnosticSeverity::ERROR,
            };

            Diagnostic {
                range,
                severity: Some(severity),
                code: Some(NumberOrString::String(diag.kind.code().to_string())),
                code_description: Url::parse(&diag.kind.docs_url())
                    .ok()
                    .map(|href| CodeDescription { href }),
                source: Some("tix".to_string()),
                message: diag.kind.to_string(),
                related_information,
                tags: tag(&diag.kind).map(|t| vec![t]),
                ..Default::default()
            }
        })
        .collect()
}

/// Editors fade unnecessary code and strike through deprecated code.
fn tag(kind: &TixDiagnosticKind) -> Option<DiagnosticTag> {
    let TixDiagnosticKind::Lint { lint, .. } = kind else {
        return None;
    };
    match lint {
        Lint::UnusedBinding { .. }
        | Lint::UnusedFormal { .. }
        | Lint::UnusedWith
        | Lint::UnnecessaryRec
        | Lint::EmptyInherit => Some(DiagnosticTag::UNNECESSARY),
        Lint::UrlLiteral | Lint::LegacyLet => Some(DiagnosticTag::DEPRECATED),
        Lint::DuplicateFormal { .. } => None,
    }
}

// ==============================================================================
// Unknown-type (`?`) diagnostics
// ==============================================================================
//
// When a non-param binding has a bare type variable (unconstrained), it shows
// as `?` in hover/inlay hints. This function generates configurable diagnostics
// for those bindings so users know what to do about it.

/// Stable error code for unknown-type diagnostics (E014).
const UNKNOWN_TYPE_CODE: &str = "E014";
const UNKNOWN_TYPE_DOCS_URL: &str = "https://jrmurr.github.io/tix/diagnostics/e014.html";

/// Generate LSP diagnostics for bindings whose inferred type is `?` (bare type
/// variable). Skips params/pat-fields (genuinely polymorphic) and names that
/// already have a diagnostic from the core checker.
pub fn unknown_type_diagnostics(
    check_result: &CheckResult,
    module: &Module,
    source_map: &ModuleSourceMap,
    line_index: &LineIndex,
    root: &rnix::Root,
    level: DiagnosticLevel,
) -> Vec<Diagnostic> {
    let severity = match crate::config::lsp_severity(level) {
        Some(s) => s,
        None => return vec![], // Off — skip entirely
    };

    let inference = match &check_result.inference {
        Some(inf) => inf,
        None => return vec![],
    };

    // Collect NameIds that already have a diagnostic to avoid double-reporting.
    // For example, UnresolvedName already explains why the type is unknown.
    let diagnosed_names: HashSet<NameId> =
        collect_diagnosed_names(&check_result.diagnostics, module, source_map);

    let mut diags = Vec::new();

    for (name_id, &ty_ref) in inference.name_ty_map.iter() {
        // Only bare type variables (unconstrained) — compound types like
        // `a -> a` are genuinely polymorphic, not unknown.
        if !matches!(inference.arena[ty_ref], OutputTy::TyVar(_)) {
            continue;
        }

        let name = &module[name_id];

        // Params and pattern fields are genuinely polymorphic — `x: x` has
        // type `a -> a` where `x :: a`, and that's correct.
        if matches!(name.kind, NameKind::Param | NameKind::PatField) {
            continue;
        }

        // Skip names that already have a diagnostic.
        if diagnosed_names.contains(&name_id) {
            continue;
        }

        // Find the source range for this name.
        let range = source_map
            .nodes_for_name(name_id)
            .next()
            .map(|ptr| {
                let node = ptr.to_node(root.syntax());
                line_index.range(node.text_range())
            })
            .unwrap_or_else(|| Range::new(Default::default(), Default::default()));

        let message = format!(
            "type of `{}` could not be inferred — consider adding a type annotation or stub",
            name.text
        );

        diags.push(Diagnostic {
            range,
            severity: Some(severity),
            code: Some(NumberOrString::String(UNKNOWN_TYPE_CODE.to_string())),
            code_description: Url::parse(UNKNOWN_TYPE_DOCS_URL)
                .ok()
                .map(|href| CodeDescription { href }),
            source: Some("tix".to_string()),
            message,
            ..Default::default()
        });
    }

    diags
}

/// Collect NameIds that have an existing diagnostic targeting them.
/// Uses the source map to map ExprId → NameId where possible.
fn collect_diagnosed_names(
    diagnostics: &[TixDiagnostic],
    _module: &Module,
    source_map: &ModuleSourceMap,
) -> HashSet<NameId> {
    let mut names = HashSet::new();
    for diag in diagnostics {
        // Map the diagnostic's expression location to a NameId.
        // Unresolved names typically don't appear in name_ty_map anyway
        // (they're not successfully inferred), so this covers the main case
        // of import-related diagnostics that would overlap with unknown-type.
        if let Some(ptr) = source_map.node_for_expr(diag.at_expr) {
            if let Some(name_id) = source_map.name_for_node(ptr) {
                names.insert(name_id);
            }
        }
    }
    names
}
