// ==============================================================================
// FileSnapshot (handler view of a file) and import-navigation helpers
// ==============================================================================

use rustc_hash::FxHashMap as HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use lang_ast::{
    Expr, ExprId, GroupedDefs, Literal, Module, ModuleIndices, ModuleScopes, ModuleSourceMap,
    NameId, NameResolution,
};
use lang_check::CheckResult;
use lang_ty::OwnedTy;

use smol_str::SmolStr;

use crate::convert::LineIndex;

// ==============================================================================
// FileSnapshot: lock-free handler-accessible data
// ==============================================================================
//
// Request handlers read one file's analysis from a FileSnapshot, built from
// database queries (`crate::snapshot`).

/// Syntax-level data. All fields come from the same text and are internally
/// consistent.
#[derive(Clone)]
pub struct SyntaxData {
    pub parsed: rnix::Parse<rnix::Root>,
    pub line_index: LineIndex,
    pub module: Arc<Module>,
    pub module_indices: Arc<ModuleIndices>,
    pub source_map: Arc<ModuleSourceMap>,
    pub name_res: Arc<NameResolution>,
    pub scopes: Arc<ModuleScopes>,
    pub import_targets: HashMap<ExprId, PathBuf>,
    pub name_to_import: HashMap<NameId, PathBuf>,
    pub context_arg_types: ContextArgTypes,
}

/// Context arg (tix.toml) types by name, shared across a file's edits.
pub type ContextArgTypes = Arc<HashMap<SmolStr, OwnedTy>>;

/// Type inference results from a completed analysis pass.
#[derive(Clone)]
pub struct InferenceData {
    pub check_result: Arc<CheckResult>,
}

/// One file's analysis, as request handlers see it.
pub struct FileSnapshot {
    pub syntax: Arc<SyntaxData>,
    pub inference: Option<InferenceData>,
}

impl FileSnapshot {
    /// Get inference even if stale (for graceful degradation).
    pub fn any_inference(&self) -> Option<&InferenceData> {
        self.inference.as_ref()
    }

    /// Convenience: get the InferenceResult if any inference data is available.
    pub fn inference_result(&self) -> Option<&lang_check::InferenceResult> {
        self.any_inference()
            .and_then(|inf| inf.check_result.inference.as_ref())
    }
}

/// Build a name→import-path mapping from grouped definitions and import targets.
///
/// For each let-binding or attrset field whose value expression is a resolved
/// import, records the name→path link. This powers Select-through-import
/// navigation (e.g. `x.child` where `x = import ./foo.nix` jumps to `child`
/// in foo.nix).
pub(crate) fn build_name_to_import(
    module: &Module,
    import_targets: &HashMap<ExprId, PathBuf>,
    grouped_defs: &GroupedDefs,
    file_dir: Option<&Path>,
) -> HashMap<NameId, PathBuf> {
    let mut name_to_import = HashMap::default();
    for group in grouped_defs.iter() {
        for typedef in group {
            // Import targets are canonical; canonicalize the fallback once
            // here so per-request consumers (e.g. import_nav's pass-through
            // scans) can compare directly.
            let target =
                chase_import_target(module, import_targets, typedef.expr()).or_else(|| {
                    let dir = file_dir?;
                    let path = find_path_literal_target(module, typedef.expr(), dir)?;
                    Some(path.canonicalize().unwrap_or(path))
                });
            if let Some(path) = target {
                name_to_import.insert(typedef.name(), path);
            }
        }
    }
    name_to_import
}

/// Chase through Apply chains to find an import target.
///
/// `import ./foo.nix { args }` desugars to `Apply(Apply(import, ./foo.nix), { args })`.
/// The inner `Apply(import, ./foo.nix)` is in `import_targets`, but the outer Apply
/// (the expression actually bound to the name) isn't. This function walks the `fun`
/// chain of nested Applies until it finds a match in `import_targets`.
fn chase_import_target(
    module: &Module,
    import_targets: &HashMap<ExprId, PathBuf>,
    expr_id: ExprId,
) -> Option<PathBuf> {
    if let Some(path) = import_targets.get(&expr_id) {
        return Some(path.clone());
    }
    if let Expr::Apply { fun, .. } = &module[expr_id] {
        return chase_import_target(module, import_targets, *fun);
    }
    None
}

/// Scan an expression subtree for a single path literal that resolves to a Nix file.
///
/// This is a heuristic fallback for patterns like `pkgs.callPackage ./foo.nix { }`:
/// the path literal `./foo.nix` isn't part of an `import` expression that we track,
/// but it's still the most likely navigation target for the binding's fields.
///
/// Returns the resolved path only if exactly one Nix-file path literal is found
/// in the subtree, to avoid ambiguity.
fn find_path_literal_target(module: &Module, expr_id: ExprId, base_dir: &Path) -> Option<PathBuf> {
    let mut paths = Vec::new();
    collect_path_literals(module, expr_id, base_dir, &mut paths);

    if paths.len() == 1 {
        Some(paths.remove(0))
    } else {
        None
    }
}

/// Recursively collect resolved Nix-file path literals from an expression subtree.
fn collect_path_literals(
    module: &Module,
    expr_id: ExprId,
    base_dir: &Path,
    out: &mut Vec<PathBuf>,
) {
    match &module[expr_id] {
        Expr::Literal(Literal::Path(p)) => {
            if let Some(resolved) = resolve_nix_path(base_dir, p) {
                out.push(resolved);
            }
        }
        // Recurse into child expressions. We only need to cover the variants
        // that appear in typical `callPackage`-style expressions (Apply chains,
        // Select, etc.), but covering all variants is cheap and more robust.
        Expr::Apply { fun, arg } => {
            collect_path_literals(module, *fun, base_dir, out);
            collect_path_literals(module, *arg, base_dir, out);
        }
        Expr::Select { set, .. } => {
            collect_path_literals(module, *set, base_dir, out);
        }
        // Don't recurse into lambdas, let-in bodies, attrsets, etc. — those are
        // unlikely to contain the "source file" path for a callPackage-style call.
        _ => {}
    }
}

/// Resolve a Nix path string to an actual `.nix` file on disk.
///
/// Handles Nix's directory-import convention: if the path points to a directory,
/// tries `<dir>/default.nix`. Returns `None` if no matching file exists.
pub fn resolve_nix_path(base_dir: &Path, path_str: &str) -> Option<PathBuf> {
    let resolved = base_dir.join(path_str);
    let resolved = resolved.canonicalize().ok()?;

    if resolved.is_file() {
        Some(resolved)
    } else if resolved.is_dir() {
        let default = resolved.join("default.nix");
        if default.is_file() {
            default.canonicalize().ok()
        } else {
            None
        }
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use crate::test_util::{temp_path, TempProject, TestDb};
    use lang_check::aliases::TypeAliasRegistry;
    use lang_check::diagnostic::TixDiagnosticKind;
    use lsp_types::Url;
    use rowan::ast::AstNode;

    #[test]
    fn cached_parse_roundtrips_source_text() {
        let src = "let x = 1; in x + x";
        let path = temp_path("parse_cache.nix");
        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(path.clone(), src.to_string());
        let analysis = state.snapshot(&path);

        let root = analysis.syntax.parsed.tree();
        assert_eq!(
            root.syntax().text().to_string(),
            src,
            "cached parse should reproduce the original source"
        );
    }

    #[test]
    fn missing_import_surfaces_as_diagnostic() {
        let project = TempProject::new(&[("main.nix", "import ./missing.nix")]);
        let nix_path = project.path("main.nix");

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(nix_path.clone(), "import ./missing.nix".to_string());
        let analysis = state.snapshot(&nix_path);
        let diagnostics = &analysis
            .inference
            .as_ref()
            .unwrap()
            .check_result
            .diagnostics;

        let import_diags: Vec<_> = diagnostics
            .iter()
            .filter(|d| matches!(d.kind, TixDiagnosticKind::ImportNotFound { .. }))
            .collect();
        assert!(
            !import_diags.is_empty(),
            "expected an ImportNotFound diagnostic, got: {:?}",
            diagnostics.iter().map(|d| &d.kind).collect::<Vec<_>>()
        );

        let msg = import_diags[0].kind.to_string();
        assert!(
            msg.contains("missing.nix"),
            "diagnostic message should mention the missing file: {msg}"
        );
    }

    #[test]
    fn missing_import_converts_to_lsp_diagnostic() {
        let project = TempProject::new(&[("main.nix", "import ./nonexistent.nix")]);
        let nix_path = project.path("main.nix");

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(nix_path.clone(), "import ./nonexistent.nix".to_string());
        let lsp_diags = state.db.file_diagnostics(&nix_path);

        let import_diags: Vec<_> = lsp_diags
            .iter()
            .filter(|d| d.message.contains("import target not found"))
            .collect();
        assert!(
            !import_diags.is_empty(),
            "expected an import-not-found LSP diagnostic, got: {:?}",
            lsp_diags.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        assert_eq!(
            import_diags[0].severity,
            Some(lsp_types::DiagnosticSeverity::WARNING),
            "import diagnostics should be warnings"
        );
    }

    #[test]
    fn syntax_error_is_error_diagnostic() {
        let src = indoc::indoc! {"
            let x = 1; y = ; in x
            #              ^1
        "};
        let markers = crate::test_util::parse_markers(src);
        let path = temp_path("syntax_error.nix");

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(path.clone(), src.to_string());
        let lsp_diags = state.db.file_diagnostics(&path);

        let syntax = lsp_diags
            .iter()
            .find(|d| d.code == Some(lsp_types::NumberOrString::String("E018".into())))
            .unwrap_or_else(|| panic!("expected a syntax error, got: {lsp_diags:?}"));
        assert_eq!(syntax.severity, Some(lsp_types::DiagnosticSeverity::ERROR));
        assert_eq!(syntax.range.start.line, 0);
        assert_eq!(syntax.range.start.character, markers[&1]);

        // `y` has no type because of the parse error; an annotation hint
        // would mislead.
        assert!(
            lsp_diags
                .iter()
                .all(|d| d.code != Some(lsp_types::NumberOrString::String("E014".into()))),
            "unknown-type hint alongside syntax error: {lsp_diags:?}"
        );
    }

    #[test]
    fn duplicate_key_diagnostic_has_related_information() {
        // A let block with duplicate key `x` should produce a diagnostic
        // with related_information pointing to the first definition.
        let src = "let x = 1; x = 2; in x";
        let path = temp_path("dup_key.nix");

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(path.clone(), src.to_string());
        let lsp_diags = state.db.file_diagnostics(&path);
        let test_uri = Url::from_file_path(&path).unwrap();

        let dup_diags: Vec<_> = lsp_diags
            .iter()
            .filter(|d| d.message.contains("duplicate key"))
            .collect();
        assert!(
            !dup_diags.is_empty(),
            "expected a duplicate key diagnostic, got: {:?}",
            lsp_diags.iter().map(|d| &d.message).collect::<Vec<_>>()
        );

        let related = dup_diags[0]
            .related_information
            .as_ref()
            .expect("duplicate key diagnostic should have related_information");
        assert_eq!(related.len(), 1);
        assert_eq!(related[0].message, "first defined here");
        assert_eq!(related[0].location.uri, test_uri);
    }

    #[test]
    fn cyclic_import_degrades_gracefully() {
        let project = TempProject::new(&[("a.nix", "import ./b.nix"), ("b.nix", "import ./a.nix")]);
        let a_path = project.path("a.nix");

        let mut state = TestDb::new(TypeAliasRegistry::default());
        state.update_file(a_path.clone(), "import ./b.nix".to_string());

        let analysis = state.snapshot(&a_path);
        assert!(
            analysis.inference_result().is_some(),
            "inference should produce results even with cyclic imports"
        );
    }
}
