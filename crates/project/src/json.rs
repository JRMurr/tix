// ==============================================================================
// `--format json` schema
// ==============================================================================
//
// Written by `tix check`/`tix inspect`, read back by `tix-repo-check`.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

#[derive(Debug, Serialize, Deserialize)]
pub struct JsonOutput {
    pub version: u32,
    pub files: Vec<JsonFileResult>,
    pub summary: JsonSummary,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub bindings: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub root_type: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JsonFileResult {
    pub file: String,
    pub diagnostics: Vec<JsonDiagnostic>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct JsonDiagnostic {
    pub severity: String,
    pub code: String,
    pub message: String,
    pub line: u32,
    pub column: u32,
    pub end_line: u32,
    pub end_column: u32,
    /// Absent from repo-check snapshots recorded before the schema was shared.
    #[serde(default)]
    pub url: String,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct JsonSummary {
    pub files_checked: usize,
    pub errors: usize,
    pub warnings: usize,
}
