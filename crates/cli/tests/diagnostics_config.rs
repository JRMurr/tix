//! `tix check` honours tix.toml's `[diagnostics]` settings and reports lints.

use std::path::PathBuf;
use std::process::{Command, Output};

const UNRESOLVED: &str = "let x = undefined_var; in x";
const BROKEN: &str = "let x = 1; y = ; in x";
const UNRESOLVED_CODE: &str = "E005";

fn tix_cli() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_tix"))
}

/// Run `tix check` in a project with `diagnostics` as tix.toml's
/// `[diagnostics]` body.
fn check(diagnostics: &str) -> Output {
    let tmp = tempfile::tempdir().expect("failed to create temp dir");
    let toml = format!("[diagnostics]\n{diagnostics}\n");
    std::fs::write(tmp.path().join("tix.toml"), toml).unwrap();
    std::fs::write(tmp.path().join("main.nix"), UNRESOLVED).unwrap();
    std::fs::create_dir(tmp.path().join("gen")).unwrap();
    std::fs::write(tmp.path().join("gen/out.nix"), BROKEN).unwrap();

    Command::new(tix_cli())
        .arg("check")
        .current_dir(tmp.path())
        .output()
        .expect("failed to run tix")
}

#[test]
fn excluded_files_report_nothing() {
    let output = check(r#"excluded_files = ["gen/**"]"#);
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(output.status.success(), "stderr: {stderr}");
    assert!(stderr.contains(UNRESOLVED_CODE), "stderr: {stderr}");
}

#[test]
fn suppress_by_name_or_code() {
    for entry in ["unresolved-name", UNRESOLVED_CODE] {
        let output = check(&format!(
            "suppress = [\"{entry}\"]\nexcluded_files = [\"gen/**\"]"
        ));
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!stderr.contains(UNRESOLVED_CODE), "{entry}: {stderr}");
    }
}

/// Lints are warnings: reported, but `tix check` still succeeds.
#[test]
fn lints_warn_without_failing() {
    let tmp = tempfile::tempdir().expect("failed to create temp dir");
    std::fs::write(tmp.path().join("tix.toml"), "").unwrap();
    std::fs::write(tmp.path().join("main.nix"), "let unused = 1; z = 2; in z").unwrap();

    let output = Command::new(tix_cli())
        .arg("check")
        .current_dir(tmp.path())
        .output()
        .expect("failed to run tix");
    let stderr = String::from_utf8_lossy(&output.stderr);

    assert!(output.status.success(), "stderr: {stderr}");
    assert!(stderr.contains("warning[E019]"), "stderr: {stderr}");
}
