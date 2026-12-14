use std::collections::BTreeMap;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tix_project::json::{JsonFileResult, JsonOutput};

// ==============================================================================
// Snapshot — the top-level result of a run
// ==============================================================================

#[derive(Debug, Serialize, Deserialize)]
pub struct Snapshot {
    pub version: u32,
    pub timestamp: String,
    pub tix_version: String,
    pub tix_path: String,
    pub repos: Vec<RepoResult>,
    pub summary: Summary,
}

// ==============================================================================
// Per-repo results
// ==============================================================================

#[derive(Debug, Serialize, Deserialize)]
pub struct RepoResult {
    pub name: String,
    pub url: String,
    pub rev_resolved: Option<String>,
    pub outcome: RepoOutcome,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub init: Option<PhaseResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub check: Option<PhaseResult>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub check_stats: Option<CheckStats>,
    /// Per-file diagnostics from the check phase (only files with diagnostics).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub diagnostics: Vec<JsonFileResult>,
}

#[derive(Debug, Serialize, Deserialize, Clone, Copy, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum RepoOutcome {
    Clean,
    TypeErrors,
    InitFailed,
    CheckCrash,
    Timeout,
    CloneError,
    Skipped,
}

impl std::fmt::Display for RepoOutcome {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RepoOutcome::Clean => write!(f, "clean"),
            RepoOutcome::TypeErrors => write!(f, "type_errors"),
            RepoOutcome::InitFailed => write!(f, "init_failed"),
            RepoOutcome::CheckCrash => write!(f, "check_crash"),
            RepoOutcome::Timeout => write!(f, "timeout"),
            RepoOutcome::CloneError => write!(f, "clone_error"),
            RepoOutcome::Skipped => write!(f, "skipped"),
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
pub struct PhaseResult {
    pub exit_code: i32,
    pub duration_secs: f64,
    pub panicked: bool,
    pub timed_out: bool,
    /// Stderr output (only included if panicked or timed_out, to keep snapshots small).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stderr: Option<String>,
}

#[derive(Debug, Serialize, Deserialize, Default)]
pub struct CheckStats {
    pub files_checked: usize,
    pub errors: usize,
    pub warnings: usize,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub error_codes: BTreeMap<String, usize>,
}

// ==============================================================================
// Summary
// ==============================================================================

#[derive(Debug, Serialize, Deserialize, Default)]
pub struct Summary {
    pub total: usize,
    pub clean: usize,
    pub type_errors: usize,
    pub init_failed: usize,
    pub check_crash: usize,
    pub timeout: usize,
    pub clone_error: usize,
    pub skipped: usize,
}

impl Summary {
    pub fn from_results(results: &[RepoResult]) -> Self {
        let mut s = Summary {
            total: results.len(),
            ..Default::default()
        };
        for r in results {
            match r.outcome {
                RepoOutcome::Clean => s.clean += 1,
                RepoOutcome::TypeErrors => s.type_errors += 1,
                RepoOutcome::InitFailed => s.init_failed += 1,
                RepoOutcome::CheckCrash => s.check_crash += 1,
                RepoOutcome::Timeout => s.timeout += 1,
                RepoOutcome::CloneError => s.clone_error += 1,
                RepoOutcome::Skipped => s.skipped += 1,
            }
        }
        s
    }
}

// ==============================================================================
// Helpers — parse tix check JSON output
// ==============================================================================

/// Parsed output from `tix --format json check`.
pub struct CheckOutput {
    pub stats: CheckStats,
    pub diagnostics: Vec<JsonFileResult>,
}

/// Parse the JSON output from `tix --format json check` and extract stats + diagnostics.
pub fn parse_check_json(json_str: &str) -> Option<CheckOutput> {
    let output: JsonOutput = serde_json::from_str(json_str).ok()?;

    let mut error_codes: BTreeMap<String, usize> = BTreeMap::new();
    for diag in output.files.iter().flat_map(|f| &f.diagnostics) {
        *error_codes.entry(diag.code.clone()).or_default() += 1;
    }

    let diagnostics = output
        .files
        .into_iter()
        .filter(|f| !f.diagnostics.is_empty())
        .collect();

    Some(CheckOutput {
        stats: CheckStats {
            files_checked: output.summary.files_checked,
            errors: output.summary.errors,
            warnings: output.summary.warnings,
            error_codes,
        },
        diagnostics,
    })
}

/// Detect a panic in stderr output.
pub fn detect_panic(stderr: &str) -> bool {
    stderr.contains("panicked at") || stderr.contains("thread '") && stderr.contains("' panicked")
}

// ==============================================================================
// Snapshot I/O
// ==============================================================================

pub fn save_snapshot(snapshot: &Snapshot, path: &Path) -> Result<(), Box<dyn std::error::Error>> {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent)?;
    }
    let json = serde_json::to_string_pretty(snapshot)?;
    std::fs::write(path, json)?;
    Ok(())
}

pub fn load_snapshot(path: &Path) -> Result<Snapshot, Box<dyn std::error::Error>> {
    let content = std::fs::read_to_string(path)
        .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    let snapshot: Snapshot = serde_json::from_str(&content)
        .map_err(|e| format!("failed to parse {}: {e}", path.display()))?;
    Ok(snapshot)
}

// ==============================================================================
// Tests
// ==============================================================================

#[cfg(test)]
mod tests {
    /// A clean repo has no error codes; its snapshot must still load.
    #[test]
    fn check_stats_without_error_codes_round_trip() {
        let stats = CheckStats {
            files_checked: 3,
            ..Default::default()
        };
        let json = serde_json::to_string(&stats).unwrap();
        let back: CheckStats = serde_json::from_str(&json).unwrap();
        assert_eq!(back.files_checked, 3);
    }

    use super::*;

    #[test]
    fn parse_check_json_extracts_stats() {
        let json = r#"{
            "version": 1,
            "files": [
                {
                    "file": "lib/strings.nix",
                    "diagnostics": [
                        {"severity": "error", "code": "E001", "message": "type mismatch", "line": 1, "column": 1, "end_line": 1, "end_column": 5, "url": ""},
                        {"severity": "error", "code": "E001", "message": "type mismatch", "line": 2, "column": 1, "end_line": 2, "end_column": 5, "url": ""},
                        {"severity": "warning", "code": "W001", "message": "unused", "line": 3, "column": 1, "end_line": 3, "end_column": 5, "url": ""}
                    ]
                },
                {
                    "file": "lib/lists.nix",
                    "diagnostics": [
                        {"severity": "error", "code": "E003", "message": "missing attr", "line": 1, "column": 1, "end_line": 1, "end_column": 5, "url": ""}
                    ]
                }
            ],
            "summary": {
                "files_checked": 10,
                "errors": 3,
                "warnings": 1
            }
        }"#;

        let output = parse_check_json(json).unwrap();
        assert_eq!(output.stats.files_checked, 10);
        assert_eq!(output.stats.errors, 3);
        assert_eq!(output.stats.warnings, 1);
        assert_eq!(output.stats.error_codes.get("E001"), Some(&2));
        assert_eq!(output.stats.error_codes.get("E003"), Some(&1));
        assert_eq!(output.stats.error_codes.get("W001"), Some(&1));
        assert_eq!(output.diagnostics.len(), 2);
        assert_eq!(output.diagnostics[0].file, "lib/strings.nix");
        assert_eq!(output.diagnostics[0].diagnostics.len(), 3);
        assert_eq!(output.diagnostics[1].diagnostics[0].code, "E003");
    }

    #[test]
    fn parse_check_json_handles_empty() {
        let json =
            r#"{"version":1,"files":[],"summary":{"files_checked":0,"errors":0,"warnings":0}}"#;
        let output = parse_check_json(json).unwrap();
        assert_eq!(output.stats.files_checked, 0);
        assert!(output.stats.error_codes.is_empty());
        assert!(output.diagnostics.is_empty());
    }

    #[test]
    fn parse_check_json_returns_none_for_invalid() {
        assert!(parse_check_json("not json").is_none());
        assert!(parse_check_json("{}").is_none());
    }

    #[test]
    fn detect_panic_finds_panics() {
        assert!(detect_panic("thread 'main' panicked at 'oh no'"));
        assert!(detect_panic(
            "thread 'rayon-worker' panicked at crates/lang_check/src/infer.rs"
        ));
        assert!(detect_panic("panicked at 'index out of bounds'"));
        assert!(!detect_panic("everything is fine"));
        assert!(!detect_panic(""));
    }

    #[test]
    fn summary_from_results() {
        let results = vec![
            RepoResult {
                name: "a".into(),
                url: "".into(),
                rev_resolved: None,
                outcome: RepoOutcome::Clean,
                init: None,
                check: None,
                check_stats: None,
                diagnostics: vec![],
            },
            RepoResult {
                name: "b".into(),
                url: "".into(),
                rev_resolved: None,
                outcome: RepoOutcome::TypeErrors,
                init: None,
                check: None,
                check_stats: None,
                diagnostics: vec![],
            },
            RepoResult {
                name: "c".into(),
                url: "".into(),
                rev_resolved: None,
                outcome: RepoOutcome::CheckCrash,
                init: None,
                check: None,
                check_stats: None,
                diagnostics: vec![],
            },
        ];
        let s = Summary::from_results(&results);
        assert_eq!(s.total, 3);
        assert_eq!(s.clean, 1);
        assert_eq!(s.type_errors, 1);
        assert_eq!(s.check_crash, 1);
    }

    #[test]
    fn snapshot_round_trip() {
        let snapshot = Snapshot {
            version: 1,
            timestamp: "2026-03-22T00:00:00Z".to_string(),
            tix_version: "tix 0.1.0".to_string(),
            tix_path: "/usr/bin/tix".to_string(),
            repos: vec![],
            summary: Summary::default(),
        };
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("test.json");
        save_snapshot(&snapshot, &path).unwrap();
        let loaded = load_snapshot(&path).unwrap();
        assert_eq!(loaded.version, 1);
        assert_eq!(loaded.tix_version, "tix 0.1.0");
    }
}
