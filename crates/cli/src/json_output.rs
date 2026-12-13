// ==============================================================================
// JSON Output Mode
// ==============================================================================
//
// Machine-readable JSON output for diagnostics, bindings, and root types.
// Used by `--format json` in both single-file and project (`tix check`) modes.

use std::path::Path;

use lang_ast::LineIndex;
use lang_ast::ModuleSourceMap;
use lang_check::diagnostic::TixDiagnostic;
pub use tix_project::json::{JsonDiagnostic, JsonFileResult, JsonOutput, JsonSummary};

// ==============================================================================
// Diagnostic Conversion
// ==============================================================================

/// Convert diagnostics for a single file into JSON format.
/// Returns `(file_result, error_count, warning_count)`.
pub fn diagnostics_to_json(
    file_path: &Path,
    source_text: &str,
    line_index: &LineIndex,
    diagnostics: &[TixDiagnostic],
    source_map: &ModuleSourceMap,
) -> (JsonFileResult, usize, usize) {
    let mut error_count = 0;
    let mut warning_count = 0;
    let mut json_diags = Vec::with_capacity(diagnostics.len());

    for diag in diagnostics {
        let is_warning = diag.kind.is_warning();
        if is_warning {
            warning_count += 1;
        } else {
            error_count += 1;
        }

        let (start_offset, end_offset) = diag
            .range(source_map)
            .map_or((0, 0), |range| (range.start().into(), range.end().into()));

        let (line, column) = line_index.line_col(source_text, start_offset);
        let (end_line, end_column) = line_index.line_col(source_text, end_offset);

        json_diags.push(JsonDiagnostic {
            severity: if is_warning { "warning" } else { "error" }.to_string(),
            code: diag.kind.code().to_string(),
            message: diag.kind.to_string(),
            line,
            column,
            end_line,
            end_column,
            url: diag.kind.docs_url(),
        });
    }

    let result = JsonFileResult {
        file: file_path.display().to_string(),
        diagnostics: json_diags,
    };

    (result, error_count, warning_count)
}

/// Serialize the JSON output to stdout.
pub fn write_json_output(output: &JsonOutput) -> Result<(), Box<dyn std::error::Error>> {
    serde_json::to_writer_pretty(std::io::stdout().lock(), output)?;
    println!();
    Ok(())
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn json_output_serializes_without_optional_fields() {
        let output = JsonOutput {
            version: 1,
            files: vec![],
            summary: JsonSummary {
                files_checked: 0,
                errors: 0,
                warnings: 0,
            },
            bindings: None,
            root_type: None,
        };
        let json = serde_json::to_string(&output).unwrap();
        assert!(!json.contains("bindings"));
        assert!(!json.contains("root_type"));
    }

    #[test]
    fn json_output_serializes_with_optional_fields() {
        let mut bindings = BTreeMap::new();
        bindings.insert("x".to_string(), "int".to_string());
        let output = JsonOutput {
            version: 1,
            files: vec![],
            summary: JsonSummary {
                files_checked: 1,
                errors: 0,
                warnings: 0,
            },
            bindings: Some(bindings),
            root_type: Some("int".to_string()),
        };
        let json = serde_json::to_string(&output).unwrap();
        assert!(json.contains("\"bindings\""));
        assert!(json.contains("\"root_type\""));
        assert!(json.contains("\"x\""));
    }
}
