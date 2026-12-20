// ==============================================================================
// diagnostics query: LSP diagnostics for an open file
// ==============================================================================

use std::sync::Arc;

use lang_check::diagnostic::lower_diagnostics_to_tix;
use lsp_types::{Diagnostic, Url};

use super::infer::full_check;
use super::inputs::{Config, SourceFile};
use super::source::{line_index, parse, syntax};
use super::Db;
use crate::diagnostics::{build_lsp_diagnostics, suppressed, DiagnosticSource};
use crate::snapshot::syntax_data;
use tix_project::config::DiagnosticFilter;
use tix_project::diagnostics::{finalize_diagnostics, DiagnosticSite, Hints};

/// Compared by value, so an edit that leaves the diagnostics unchanged
/// doesn't count as a change to them.
#[salsa::tracked(returns(ref))]
pub fn diagnostics(db: &dyn Db, file: SourceFile) -> Arc<Vec<Diagnostic>> {
    if !file.open(db) {
        return Arc::default();
    }

    // Checked before `check_file` so disabled diagnostics cost no inference.
    let dc = Config::get(db).diagnostics(db);
    let syntax = syntax(db, file);
    let module = &syntax.module(db).module;
    let filter = DiagnosticFilter::new(&dc.suppress, &dc.excluded_files);
    let skipped = Config::get(db).limits(db).skips(module);
    if !dc.enable || module.nocheck || skipped || filter.excludes(file.path(db)) {
        return Arc::default();
    }

    let Some(result) = full_check(db, file).get() else {
        return Arc::default();
    };
    db.note_complete_check(file, syntax_data(db, file), Arc::clone(&result));

    let root = parse(db, file).tree();
    let src = DiagnosticSource {
        module,
        source_map: syntax.source_map(db),
        line_index: line_index(db, file),
        root: &root,
    };
    let uri = Url::from_file_path(file.path(db))
        .unwrap_or_else(|_| Url::parse("file:///unknown").expect("static URL parses"));

    let mut tix_diags = result.diagnostics.clone();
    tix_diags.extend(lower_diagnostics_to_tix(
        syntax.lints(db),
        module.entry_expr,
    ));
    let site = DiagnosticSite {
        path: file.path(db),
        source_map: src.source_map,
        nocheck: module.nocheck,
        ignore_lines: &module.ignore_lines,
    };
    finalize_diagnostics(&mut tix_diags, &site, &filter, Hints::Keep, |offset| {
        src.line_index.position(offset).line
    });

    let mut diags = build_lsp_diagnostics(&src, tix_diags, &result, &uri, &dc);
    // Unknown-type hints are added after finalizing: suppress them by code.
    diags.retain(|d| !suppressed(&filter, d));
    Arc::new(diags)
}
