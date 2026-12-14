mod code_actions;
mod completion;
mod config;
pub mod convert;
pub mod db;
mod diagnostics;
mod document_highlight;
mod document_link;
mod document_symbol;
mod folding_range;
mod formatting;
#[cfg(feature = "test_support")]
pub mod gate;
mod goto_def;
mod hover;
mod import_nav;
mod inlay_hint;
mod mem_limit;
#[cfg(test)]
mod pbt;
#[cfg(test)]
mod pbt_stubs;
pub mod project_config;
mod references;
mod rename;
mod selection_range;
mod semantic_tokens;
pub mod server;
mod signature_help;
mod snapshot;
mod state;
pub mod store_stubs;
#[cfg(any(test, feature = "test_support"))]
pub mod test_util;
mod ty_nav;
mod type_def;
#[cfg(test)]
mod workspace_symbols;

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
                let file = comment_parser::parse_tix_file(&source)
                    .map_err(|e| format!("Error parsing {}: {e}", entry_path.display()))?;
                registry.load_tix_file_with_path(&file, &entry_path);
            }
        }
    } else {
        let source = std::fs::read_to_string(path)?;
        let file = comment_parser::parse_tix_file(&source)
            .map_err(|e| format!("Error parsing {}: {e}", path.display()))?;
        registry.load_tix_file_with_path(&file, path);
    }
    Ok(())
}

/// Run the Tix LSP server on stdin/stdout. Initializes logging; requests run
/// on worker threads with 16 MB stacks (see `server`).
///
/// Stubs are loaded from `tix.toml` (discovered from the workspace root)
/// and editor settings (`nix.serverSettings.stubs`). Built-in nixpkgs stubs
/// are always included; use `TIX_BUILTIN_STUBS` env var to override the
/// compiled-in context stubs with richer generated ones.
/// `mem_limit_override`: if `Some(mib)`, use that value as the memory limit
/// instead of reading `TIX_MEM_LIMIT` from the environment. `Some(0)` disables
/// the limit entirely.
/// `log_level_override`: if `Some(level)`, use that level for tix crates
/// instead of the default "info". Common values: "debug", "trace", "warn".
/// The RUST_LOG env var takes precedence if set.
pub fn run_lsp(mem_limit_override: Option<u64>, log_level_override: Option<String>) {
    // Default to info-level for tix/lang crates, warn for everything else.
    // RUST_LOG env var overrides this if set. The --log-level CLI flag
    // changes the tix crate level (e.g. "debug" to see per-file analysis).
    let tix_level = log_level_override.as_deref().unwrap_or("info");
    let default_filter =
        format!("warn,tix_lsp={tix_level},lang_check={tix_level},lang_ast={tix_level}");
    env_logger::Builder::from_env(env_logger::Env::default().default_filter_or(&default_filter))
        .init();

    log::info!("tix lsp {} starting (pid {})", VERSION, std::process::id(),);

    let rss_limit_mb = mem_limit::rss_limit_mb(mem_limit_override);

    let mut registry = TypeAliasRegistry::with_builtins();

    // Allow overriding built-in context stubs via env var. When set, @nixos
    // and @home-manager resolve from this directory instead of the compiled-in
    // minimal stubs, enabling richer stubs with doc comments.
    if let Ok(dir) = std::env::var("TIX_BUILTIN_STUBS") {
        log::info!("TIX_BUILTIN_STUBS override: {dir}");
        registry.set_builtin_stubs_dir(std::path::PathBuf::from(dir));
    }

    log::info!(
        "Initial registry: {} type aliases, {} global vals",
        registry.alias_count(),
        registry.global_vals().len(),
    );

    let (connection, io_threads) = lsp_server::Connection::stdio();
    if let Err(e) = server::run(connection, registry, rss_limit_mb) {
        log::error!("LSP protocol error: {e}");
    }
    if let Err(e) = io_threads.join() {
        log::error!("LSP I/O error: {e}");
    }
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
