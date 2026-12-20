//! Parse the compiled-in stubs at build time, so each run decodes them
//! instead of parsing: see `src/builtins.rs` and `src/aliases.rs`.

use std::path::{Path, PathBuf};

/// Each compiled-in stub, and the name of its encoded form in `OUT_DIR`.
const STUBS: &[(&str, &str)] = &[
    ("src/builtins.tix", "builtins.tixb"),
    ("../../stubs/lib.tix", "lib.tixb"),
    ("../../stubs/contexts/nixos.tix", "nixos.tixb"),
    ("../../stubs/contexts/home-manager.tix", "home-manager.tixb"),
];

fn main() {
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").expect("cargo sets OUT_DIR"));

    for (tix, tixb) in STUBS {
        println!("cargo::rerun-if-changed={tix}");
        encode(Path::new(tix), &out_dir.join(tixb));
    }
}

fn encode(tix: &Path, out: &Path) {
    let source = std::fs::read_to_string(tix).expect("read a compiled-in stub");
    let file = comment_parser::parse_tix_file(&source)
        .unwrap_or_else(|e| panic!("{} parses: {e}", tix.display()));
    let bytes = comment_parser::compiled::encode(&source, &file);
    std::fs::write(out, bytes).expect("write an encoded stub");
}
