//! `tix check` and `tix inspect` resolve annotation type imports
//! (`import("./x.nix").T`, `typeof import("./x.nix")`).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const MISMATCH: &str = "E001";

const TYPES: &str = "/** type Config = { x: int }; */\n{ }";

fn tix_cli() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_tix"))
}

fn tix(dir: &Path, args: &[&str]) -> String {
    let output: Output = Command::new(tix_cli())
        .args(args)
        .arg("--no-default-stubs")
        .current_dir(dir)
        .output()
        .expect("failed to run tix");
    String::from_utf8_lossy(&output.stderr).into_owned() + &String::from_utf8_lossy(&output.stdout)
}

/// A project with `types.nix` and `main` at `main_path`.
fn project(main_path: &str, main: &str) -> tempfile::TempDir {
    let tmp = tempfile::tempdir().expect("failed to create temp dir");
    std::fs::write(tmp.path().join("tix.toml"), "").unwrap();
    std::fs::write(tmp.path().join("types.nix"), TYPES).unwrap();
    let path = tmp.path().join(main_path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, main).unwrap();
    tmp
}

fn imported_config(path: &str) -> String {
    format!("let\n  /** type: c :: import(\"{path}\").Config */\n  c = {{ x = \"s\"; }};\nin c\n")
}

#[test]
fn check_reports_imported_type_mismatch() {
    for (main_path, import) in [
        ("main.nix", "./types.nix"),
        ("sub/main.nix", "../types.nix"),
    ] {
        let tmp = project(main_path, &imported_config(import));
        let out = tix(tmp.path(), &["check"]);
        assert!(out.contains(MISMATCH), "{import}: {out}");
    }
}

#[test]
fn inspect_reports_imported_type_mismatch() {
    let tmp = project("main.nix", &imported_config("./types.nix"));
    let out = tix(tmp.path(), &["inspect", "main.nix"]);
    assert!(out.contains(MISMATCH), "{out}");
}

#[test]
fn check_resolves_typeof_import() {
    let main = "let\n  /** type: c :: typeof import(\"./value.nix\") */\n  c = \"s\";\nin c\n";
    let tmp = project("main.nix", main);
    std::fs::write(tmp.path().join("value.nix"), "1").unwrap();
    let out = tix(tmp.path(), &["check"]);
    assert!(out.contains(MISMATCH), "{out}");
}

#[test]
fn check_resolves_typeof_export() {
    let tmp = project("main.nix", &imported_config("./inferred.nix"));
    let inferred = "/** type Config = typeof v; */\nlet v = { x = 1; }; in v";
    std::fs::write(tmp.path().join("inferred.nix"), inferred).unwrap();
    let out = tix(tmp.path(), &["check"]);
    assert!(out.contains(MISMATCH), "{out}");
}
