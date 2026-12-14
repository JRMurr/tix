//! Parsed `.tix` files cached beside them as `.tixb`.
//!
//! Parsing the generated NixOS and nixpkgs stubs takes about a second; decoding
//! their cache takes tens of milliseconds. The `.tix` stays the source of truth
//! (go-to-definition opens it): a cache is used only when its key matches the
//! text and this build's parser, and is otherwise ignored.

use std::hash::Hasher;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::LazyLock;

use rustc_hash::FxHasher;

use crate::{parse_tix_file, TixDeclFile, TixError};

const MAGIC: &[u8; 4] = b"TIXB";
pub const EXTENSION: &str = "tixb";
/// Magic, then the key.
const HEADER_LEN: usize = MAGIC.len() + size_of::<u64>();

/// Everything that decides what parsing produces or how it encodes: the
/// grammars, the collectors, and the types they build.
const PARSER_SOURCES: &[&str] = &[
    include_str!("tix_decl.pest"),
    include_str!("type_expr.pest"),
    include_str!("lib.rs"),
    include_str!("tix_collect.rs"),
    include_str!("tix_parser.rs"),
    include_str!("type_expr_collect.rs"),
    include_str!("collect_shared.rs"),
    include_str!("alias_app.rs"),
    include_str!("compiled.rs"),
    include_str!("../../lang_ty/src/attrset.rs"),
    include_str!("../../lang_ty/src/key_op.rs"),
    include_str!("../../lang_ty/src/primitive.rs"),
];

static PARSER_KEY: LazyLock<u64> = LazyLock::new(|| {
    let mut hasher = FxHasher::default();
    for source in PARSER_SOURCES {
        hasher.write(source.as_bytes());
    }
    hasher.finish()
});

/// Where `tix_path`'s cache lives.
pub fn cache_path(tix_path: &Path) -> PathBuf {
    tix_path.with_extension(EXTENSION)
}

/// Parse `source`, read from `tix_path`, through its cache when that is current.
pub fn parse_tix_path(tix_path: &Path, source: &str) -> Result<TixDeclFile, TixError> {
    if let Ok(bytes) = std::fs::read(cache_path(tix_path)) {
        if let Some(file) = decode(&bytes, source) {
            return Ok(file);
        }
        log::debug!("stale stub cache for {}", tix_path.display());
    }

    parse_tix_file(source)
}

/// Parse `tix_path` and write its cache.
pub fn compile(tix_path: &Path) -> Result<PathBuf, CompileError> {
    let source = std::fs::read_to_string(tix_path)?;
    let file = parse_tix_file(&source)?;
    let out = cache_path(tix_path);
    std::fs::write(&out, encode(&source, &file))?;
    Ok(out)
}

#[derive(Debug, derive_more::Display, derive_more::From)]
pub enum CompileError {
    #[display("{_0}")]
    Io(io::Error),
    #[display("{_0}")]
    Parse(TixError),
}

impl std::error::Error for CompileError {}

pub fn encode(source: &str, file: &TixDeclFile) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(source.len());
    bytes.extend_from_slice(MAGIC);
    bytes.extend_from_slice(&key(source).to_le_bytes());
    postcard::to_io(file, &mut bytes).expect("writing to a Vec can't fail");
    bytes
}

/// `bytes` decoded, if they are a cache of `source` from this parser.
pub fn decode(bytes: &[u8], source: &str) -> Option<TixDeclFile> {
    let (header, body) = bytes.split_at_checked(HEADER_LEN)?;
    let (magic, stored_key) = header.split_at(MAGIC.len());
    if magic != MAGIC || stored_key != key(source).to_le_bytes() {
        return None;
    }

    postcard::from_bytes(body).ok()
}

fn key(source: &str) -> u64 {
    let mut hasher = FxHasher::default();
    hasher.write_u64(*PARSER_KEY);
    hasher.write(source.as_bytes());
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    const STUB: &str = "type Foo = { a: int, b?: string, ... };\nval f :: Foo -> [a];\nmodule m { val x :: int; }\n";

    #[test]
    fn round_trip() {
        let file = parse_tix_file(STUB).unwrap();
        let bytes = encode(STUB, &file);

        assert_eq!(decode(&bytes, STUB), Some(file));
    }

    /// A cache of other text is ignored, not trusted.
    #[test]
    fn edited_source_misses() {
        let file = parse_tix_file(STUB).unwrap();
        let bytes = encode(STUB, &file);

        assert_eq!(decode(&bytes, "val g :: int;\n"), None);
    }

    /// Every stub tix ships decodes to what parsing gives.
    #[test]
    fn shipped_stubs_round_trip() {
        let shipped = [
            include_str!("../../../stubs/lib.tix"),
            include_str!("../../../stubs/contexts/nixos.tix"),
            include_str!("../../../stubs/contexts/home-manager.tix"),
        ];
        for source in shipped {
            let file = parse_tix_file(source).unwrap();
            assert_eq!(decode(&encode(source, &file), source), Some(file));
        }
    }

    #[test]
    fn garbage_misses() {
        assert_eq!(decode(b"TIXB", STUB), None);
        assert_eq!(decode(b"not a cache at all", STUB), None);
    }

    #[test]
    fn compile_then_parse_uses_cache() {
        let dir = tempfile::tempdir().unwrap();
        let tix = dir.path().join("lib.tix");
        std::fs::write(&tix, STUB).unwrap();
        compile(&tix).unwrap();

        // A cache that decodes to something else proves it was read.
        let other = parse_tix_file("val cached :: int;\n").unwrap();
        std::fs::write(cache_path(&tix), encode(STUB, &other)).unwrap();

        assert_eq!(parse_tix_path(&tix, STUB).unwrap(), other);
    }
}
