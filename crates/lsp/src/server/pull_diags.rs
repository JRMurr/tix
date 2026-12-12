// ==============================================================================
// Pull diagnostics (`textDocument/diagnostic`, LSP 3.17)
// ==============================================================================
//
// Used only when the client declares `textDocument.diagnostic`; otherwise
// the main loop pushes `publishDiagnostics` as before.
//
// - Requests run on a normal-lane worker. A snapshot cancelled by a write is
//   retried on the server (like hover) rather than answered with
//   ServerCancelled + `retriggerRequest`: the answer then always reflects
//   the latest inputs, whether or not the client honours retrigger.
// - `resultId` is a hash of the diagnostics; a matching `previousResultId`
//   gets `unchanged`.
// - The client re-pulls a document it edits. Changes it can't see coming
//   (edits to a file another open file imports, watched files, config and
//   stub reloads) are announced with `workspace/diagnostic/refresh`, if the
//   client supports it, after the same debounce as the push path.

use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

use lsp_types::*;
use serde_json::Value;

use super::handlers::{uri_to_path, Ctx};
use crate::db::TixDatabase;

/// Identifier under which the client files our pulled diagnostics.
const IDENTIFIER: &str = "tix";

/// What an input change can affect, as far as refresh is concerned.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    /// Client edit of one open document (didOpen/didChange): the client
    /// re-pulls it itself; other open files may import it.
    Document,
    /// Anything else (didClose, watched files, config, stubs): any open
    /// file may be affected.
    Workspace,
}

/// Whether the client handles `workspace/diagnostic/refresh`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Refresh {
    Supported,
    Unsupported,
}

/// Server state while the client pulls diagnostics.
#[derive(Debug)]
pub struct PullState {
    refresh: Refresh,
    /// An input change since the last refresh may affect a file the client
    /// won't re-pull on its own.
    refresh_due: bool,
}

impl PullState {
    /// `Some` when the client supports pull diagnostics. Reads the raw
    /// `capabilities` JSON: lsp-types 0.94.1 maps the workspace capability
    /// to `workspace.diagnostic`, but the spec (and VS Code) say
    /// `workspace.diagnostics`.
    pub fn negotiate(caps: &Value) -> Option<Self> {
        caps.pointer("/textDocument/diagnostic")?;

        let refresh_support = caps
            .pointer("/workspace/diagnostics/refreshSupport")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let refresh = match refresh_support {
            true => Refresh::Supported,
            false => Refresh::Unsupported,
        };
        Some(Self {
            refresh,
            refresh_due: false,
        })
    }

    /// Record an input change, `open_files` counted after it was applied.
    ///
    /// Rule: refresh when some open file other than the one the client just
    /// edited may have changed. A document edit only matters if another
    /// file is open; any other change matters if any file is open.
    pub fn note_change(&mut self, scope: Scope, open_files: usize) {
        let others_open = match scope {
            Scope::Document => open_files > 1,
            Scope::Workspace => open_files > 0,
        };
        self.refresh_due |= others_open;
    }

    /// Whether to send a refresh now; clears the pending flag.
    pub fn take_refresh(&mut self) -> bool {
        let due = std::mem::take(&mut self.refresh_due);
        due && self.refresh == Refresh::Supported
    }
}

pub fn provider() -> DiagnosticServerCapabilities {
    DiagnosticServerCapabilities::Options(DiagnosticOptions {
        identifier: Some(IDENTIFIER.into()),
        inter_file_dependencies: true,
        workspace_diagnostics: false,
        work_done_progress_options: Default::default(),
    })
}

/// `textDocument/diagnostic`.
pub fn document_diagnostic(
    db: &TixDatabase,
    _: &Ctx,
    params: DocumentDiagnosticParams,
) -> DocumentDiagnosticReportResult {
    let diagnostics = match uri_to_path(&params.text_document.uri) {
        Some(path) => db.file_diagnostics(&path),
        None => Default::default(),
    };
    report(&diagnostics, params.previous_result_id.as_deref()).into()
}

fn report(diagnostics: &[Diagnostic], previous: Option<&str>) -> DocumentDiagnosticReport {
    let id = result_id(diagnostics);

    if previous == Some(id.as_str()) {
        return RelatedUnchangedDocumentDiagnosticReport {
            related_documents: None,
            unchanged_document_diagnostic_report: UnchangedDocumentDiagnosticReport {
                result_id: id,
            },
        }
        .into();
    }

    RelatedFullDocumentDiagnosticReport {
        related_documents: None,
        full_document_diagnostic_report: FullDocumentDiagnosticReport {
            result_id: Some(id),
            items: diagnostics.to_vec(),
        },
    }
    .into()
}

/// Hash of the diagnostics. `Diagnostic` holds JSON (`data`), which isn't
/// `Hash`, so its serialization is hashed. `DefaultHasher::new()` is fixed
/// within a build, which is all a result id needs (one server session).
fn result_id(diagnostics: &[Diagnostic]) -> String {
    let json = serde_json::to_vec(diagnostics).expect("diagnostics serialize");
    let mut hasher = DefaultHasher::new();
    json.hash(&mut hasher);
    format!("{:016x}", hasher.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn diagnostic(message: &str) -> Diagnostic {
        Diagnostic {
            message: message.into(),
            ..Default::default()
        }
    }

    #[test]
    fn push_without_diagnostic_capability() {
        assert!(PullState::negotiate(&json!({})).is_none());
    }

    #[test]
    fn pull_with_and_without_refresh() {
        let pull = json!({ "textDocument": { "diagnostic": {} } });
        let state = PullState::negotiate(&pull).unwrap();
        assert_eq!(state.refresh, Refresh::Unsupported);

        let refresh = json!({
            "textDocument": { "diagnostic": {} },
            "workspace": { "diagnostics": { "refreshSupport": true } },
        });
        let state = PullState::negotiate(&refresh).unwrap();
        assert_eq!(state.refresh, Refresh::Supported);
    }

    #[test]
    fn refresh_rule() {
        let mut state = PullState {
            refresh: Refresh::Supported,
            refresh_due: false,
        };

        state.note_change(Scope::Document, 1);
        assert!(!state.take_refresh(), "only the edited file is open");

        state.note_change(Scope::Document, 2);
        assert!(state.take_refresh());
        assert!(!state.take_refresh(), "taken once");

        state.note_change(Scope::Workspace, 1);
        assert!(state.take_refresh());

        state.note_change(Scope::Workspace, 0);
        assert!(!state.take_refresh(), "nothing open");

        state.refresh = Refresh::Unsupported;
        state.note_change(Scope::Workspace, 3);
        assert!(!state.take_refresh());
    }

    #[test]
    fn result_id_tracks_content() {
        let a = [diagnostic("a")];
        assert_eq!(result_id(&a), result_id(&[diagnostic("a")]));
        assert_ne!(result_id(&a), result_id(&[diagnostic("b")]));
        assert_ne!(result_id(&a), result_id(&[]));
    }

    #[test]
    fn matching_previous_id_is_unchanged() {
        let diags = [diagnostic("a")];
        let id = result_id(&diags);

        assert!(matches!(
            report(&diags, Some(&id)),
            DocumentDiagnosticReport::Unchanged(_)
        ));
        assert!(matches!(
            report(&diags, Some("stale")),
            DocumentDiagnosticReport::Full(_)
        ));
    }
}
