use std::path::PathBuf;

use lsp_types::DiagnosticSeverity;
use serde::Deserialize;

/// Runtime configuration for the Tix LSP, populated from `initializationOptions`
/// and `workspace/didChangeConfiguration`.
#[derive(Debug, Default, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct TixConfig {
    /// Paths to `.tix` stub files or directories (loaded in addition to CLI stubs).
    pub stubs: Vec<PathBuf>,
    pub inlay_hints: InlayHintsConfig,
    pub diagnostics: DiagnosticsConfig,
    pub embedded_highlight: EmbeddedHighlight,
}

/// Who highlights code embedded in strings (`tix/embeddedRegions`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EmbeddedHighlight {
    /// The server, in semantic tokens (where it has the language's grammar).
    #[default]
    Tokens,
    /// The client: the server sends no tokens for embedded code.
    Client,
    /// Nobody: embedded code is a string like any other.
    Off,
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct InlayHintsConfig {
    pub enable: bool,
}

impl Default for InlayHintsConfig {
    fn default() -> Self {
        Self { enable: true }
    }
}

pub use tix_project::config::DiagnosticLevel;

/// The LSP severity of `level`; `None` for `Off`.
pub fn lsp_severity(level: DiagnosticLevel) -> Option<DiagnosticSeverity> {
    match level {
        DiagnosticLevel::Off => None,
        DiagnosticLevel::Hint => Some(DiagnosticSeverity::HINT),
        DiagnosticLevel::Warning => Some(DiagnosticSeverity::WARNING),
        DiagnosticLevel::Error => Some(DiagnosticSeverity::ERROR),
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(rename_all = "camelCase", default)]
pub struct DiagnosticsConfig {
    pub enable: bool,
    /// Severity for "unknown type" (`?`) diagnostics on non-param bindings.
    /// Default: Hint (least intrusive).
    pub unknown_type: DiagnosticLevel,
    /// Diagnostic codes (`E005`) or names (`unresolved-name`) to drop.
    pub suppress: Vec<String>,
    /// Globs of files that get no diagnostics.
    pub excluded_files: Vec<String>,
}

impl Default for DiagnosticsConfig {
    fn default() -> Self {
        Self {
            enable: true,
            unknown_type: DiagnosticLevel::Hint,
            suppress: Vec::new(),
            excluded_files: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostic_level_from_json_camelcase() {
        let level: DiagnosticLevel = serde_json::from_str(r#""off""#).unwrap();
        assert_eq!(level, DiagnosticLevel::Off);

        let level: DiagnosticLevel = serde_json::from_str(r#""hint""#).unwrap();
        assert_eq!(level, DiagnosticLevel::Hint);

        let level: DiagnosticLevel = serde_json::from_str(r#""warning""#).unwrap();
        assert_eq!(level, DiagnosticLevel::Warning);

        let level: DiagnosticLevel = serde_json::from_str(r#""error""#).unwrap();
        assert_eq!(level, DiagnosticLevel::Error);
    }

    #[test]
    fn diagnostics_config_defaults() {
        let config: DiagnosticsConfig = serde_json::from_str("{}").unwrap();
        assert!(config.enable);
        assert_eq!(config.unknown_type, DiagnosticLevel::Hint);
    }

    #[test]
    fn diagnostics_config_with_unknown_type() {
        let config: DiagnosticsConfig =
            serde_json::from_str(r#"{"unknownType": "warning"}"#).unwrap();
        assert_eq!(config.unknown_type, DiagnosticLevel::Warning);
    }

    #[test]
    fn diagnostics_config_suppress_and_excluded_files() {
        let config: DiagnosticsConfig = serde_json::from_str(
            r#"{"suppress": ["unused-binding", "E005"], "excludedFiles": ["gen/**"]}"#,
        )
        .unwrap();
        assert_eq!(config.suppress, ["unused-binding", "E005"]);
        assert_eq!(config.excluded_files, ["gen/**"]);
    }

    #[test]
    fn embedded_highlight_modes() {
        let config: TixConfig = serde_json::from_str("{}").unwrap();
        assert_eq!(config.embedded_highlight, EmbeddedHighlight::Tokens);

        let config: TixConfig = serde_json::from_str(r#"{"embeddedHighlight": "client"}"#).unwrap();
        assert_eq!(config.embedded_highlight, EmbeddedHighlight::Client);
    }

    #[test]
    fn tix_config_with_diagnostics() {
        let config: TixConfig =
            serde_json::from_str(r#"{"diagnostics": {"enable": true, "unknownType": "error"}}"#)
                .unwrap();
        assert!(config.diagnostics.enable);
        assert_eq!(config.diagnostics.unknown_type, DiagnosticLevel::Error);
    }

    #[test]
    fn diagnostic_level_to_lsp_severity() {
        assert!(lsp_severity(DiagnosticLevel::Off).is_none());
        assert_eq!(
            lsp_severity(DiagnosticLevel::Hint),
            Some(DiagnosticSeverity::HINT)
        );
        assert_eq!(
            lsp_severity(DiagnosticLevel::Warning),
            Some(DiagnosticSeverity::WARNING)
        );
        assert_eq!(
            lsp_severity(DiagnosticLevel::Error),
            Some(DiagnosticSeverity::ERROR)
        );
    }
}
