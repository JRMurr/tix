// ==============================================================================
// diagnostics query: LSP diagnostics for an open file
// ==============================================================================

use std::sync::Arc;

use lsp_types::{Diagnostic, Url};

use super::infer::check_file;
use super::inputs::{Config, SourceFile};
use super::source::{line_index, parse, syntax};
use super::Db;
use crate::diagnostics::{build_lsp_diagnostics, DiagnosticSource};
use crate::snapshot::syntax_data;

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
    if !dc.enable || module.nocheck {
        return Arc::default();
    }

    let Some(result) = check_file(db, file).get() else {
        return Arc::default();
    };
    db.note_complete_check(file, syntax_data(db, file), Arc::clone(&result));

    let root = parse(db, file).tree();
    let text = file.text(db).unwrap_or_default();
    let src = DiagnosticSource {
        module,
        source_map: syntax.source_map(db),
        line_index: line_index(db, file),
        root: &root,
        source_text: &text,
    };
    let uri = Url::from_file_path(file.path(db))
        .unwrap_or_else(|_| Url::parse("file:///unknown").expect("static URL parses"));

    Arc::new(build_lsp_diagnostics(
        &src,
        result.diagnostics.clone(),
        &result,
        &uri,
        &dc,
    ))
}
