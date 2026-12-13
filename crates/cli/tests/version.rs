use std::process::Command;

/// Regression: clap took the name from the `cli` crate, printing `cli 0.2.0`.
#[test]
fn version_names_tix() {
    let output = Command::new(env!("CARGO_BIN_EXE_tix"))
        .arg("--version")
        .output()
        .expect("failed to run tix");

    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.trim(), format!("tix {}", tix_project::VERSION));
}
