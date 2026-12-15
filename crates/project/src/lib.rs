// ==============================================================================
// Project-level tix plumbing shared by the CLI and the LSP
// ==============================================================================
//
// tix.toml configuration, stub loading and generation, context resolution
// and diagnostic filtering.

pub mod config;
pub mod diagnostics;
pub mod gen_stubs;
mod gitignore;
pub mod json;
pub mod store_stubs;

use lang_check::aliases::TypeAliasRegistry;

/// Version shown by `tix --version` and the LSP. Nix builds set
/// `TIX_VERSION` to the crate version plus the git rev (e.g. `0.1.0+abc1234`).
pub const VERSION: &str = match option_env!("TIX_VERSION") {
    Some(version) => version,
    None => env!("CARGO_PKG_VERSION"),
};

/// Load .tix files from a path. If the path is a file, load it directly.
/// If it's a directory, recursively find all .tix files and load them in
/// path order, so colliding declarations resolve the same on every filesystem.
pub fn load_stubs(
    registry: &mut TypeAliasRegistry,
    path: &std::path::Path,
) -> Result<(), Box<dyn std::error::Error>> {
    if path.is_dir() {
        let mut entries = std::fs::read_dir(path)?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<Result<Vec<_>, _>>()?;
        entries.sort();

        for entry_path in entries {
            if entry_path.is_dir() {
                if let Some(name) = entry_path.file_name().and_then(|n| n.to_str()) {
                    if comment_parser::SKIP_STUB_DIRS.contains(&name) {
                        continue;
                    }
                }
                load_stubs(registry, &entry_path)?;
            } else if entry_path.extension().is_some_and(|ext| ext == "tix") {
                let source = std::fs::read_to_string(&entry_path)?;
                let file = comment_parser::compiled::parse_tix_path(&entry_path, &source)
                    .map_err(|e| format!("Error parsing {}: {e}", entry_path.display()))?;
                registry.load_tix_file_with_path(&file, &entry_path);
            }
        }
    } else {
        let source = std::fs::read_to_string(path)?;
        let file = comment_parser::compiled::parse_tix_path(path, &source)
            .map_err(|e| format!("Error parsing {}: {e}", path.display()))?;
        registry.load_tix_file_with_path(&file, path);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_stubs_dir_in_sorted_order() {
        let dir = tempfile::tempdir().unwrap();
        let names = ["m", "c", "x", "a", "q", "f", "z", "b"];
        for name in names {
            std::fs::write(
                dir.path().join(format!("{name}.tix")),
                format!("type Foo = \"{name}\";\n"),
            )
            .unwrap();
        }

        let mut registry = TypeAliasRegistry::new();
        load_stubs(&mut registry, dir.path()).unwrap();

        let loaded: Vec<_> = registry
            .decl_locations("Foo")
            .iter()
            .map(|loc| loc.file_path.clone())
            .collect();
        let mut sorted = loaded.clone();
        sorted.sort();
        assert_eq!(loaded.len(), names.len());
        assert_eq!(loaded, sorted);
    }
}
