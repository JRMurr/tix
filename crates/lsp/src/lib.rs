mod code_actions;
mod completion;
mod config;
pub mod convert;
pub mod db;
mod diagnostics;
mod document_highlight;
mod document_link;
mod document_symbol;
mod embedded;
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
mod references;
mod rename;
mod selection_range;
mod semantic_tokens;
pub mod server;
mod signature_help;
mod snapshot;
mod state;
#[cfg(any(test, feature = "test_support"))]
pub mod test_util;
mod ty_nav;
mod type_def;
#[cfg(test)]
mod workspace_symbols;

use lang_check::aliases::TypeAliasRegistry;
pub use tix_project::VERSION;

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
        format!("warn,tix_lsp={tix_level},tix_project={tix_level},lang_check={tix_level},lang_ast={tix_level}");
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
