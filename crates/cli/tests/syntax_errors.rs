//! `tix check` reports rnix parse errors as errors and fails.

use std::path::PathBuf;
use std::process::{Command, Output};

const BROKEN: &str = "let x = 1; y = ; in x";
const SYNTAX_ERROR_CODE: &str = "E018";

fn tix_cli() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_tix"))
}

/// Run `tix check` with `args` in a project holding one broken file.
fn check(args: &[&str]) -> Output {
    let tmp = tempfile::tempdir().expect("failed to create temp dir");
    std::fs::write(tmp.path().join("tix.toml"), "").unwrap();
    std::fs::write(tmp.path().join("broken.nix"), BROKEN).unwrap();

    Command::new(tix_cli())
        .arg("check")
        .args(args)
        .current_dir(tmp.path())
        .output()
        .expect("failed to run tix")
}

#[test]
fn check_fails_on_syntax_error() {
    let output = check(&[]);
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(!output.status.success(), "stderr: {stderr}");
    assert!(
        stderr.contains(&format!("error[{SYNTAX_ERROR_CODE}]")),
        "stderr: {stderr}"
    );
}

#[test]
fn check_json_reports_syntax_error() {
    let output = check(&["--format", "json"]);
    assert!(!output.status.success());

    let json: serde_json::Value = serde_json::from_slice(&output.stdout).expect("valid JSON");
    let diags = &json["files"][0]["diagnostics"];
    let syntax = diags
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["code"] == SYNTAX_ERROR_CODE)
        .unwrap_or_else(|| panic!("no syntax error in {json}"));

    assert_eq!(syntax["severity"], "error");
    assert_eq!(syntax["line"], 1);
    assert_eq!(syntax["column"], BROKEN.find(" ;").unwrap() + 2);
}
