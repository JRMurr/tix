//! Parse `src/builtins.tix` at build time; see `src/builtins.rs`.

use std::path::PathBuf;

const BUILTINS_TIX: &str = "src/builtins.tix";

fn main() {
    println!("cargo::rerun-if-changed={BUILTINS_TIX}");

    let source = std::fs::read_to_string(BUILTINS_TIX).expect("read builtins.tix");
    let file = comment_parser::parse_tix_file(&source).expect("builtins.tix parses");

    let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("cargo sets OUT_DIR"));
    let bytes = comment_parser::compiled::encode(&source, &file);
    std::fs::write(out_dir.join("builtins.tixb"), bytes).expect("write builtins.tixb");
}
