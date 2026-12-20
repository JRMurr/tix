// ==============================================================================
// Limits on inference work, set by tix.toml's `[inference]` section
// ==============================================================================

use lang_ast::Module;

/// Whether files marked `@generated` are inferred.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub enum GeneratedFiles {
    /// Not inferred: no diagnostics, and importers see `any`.
    #[default]
    Skip,
    Check,
}

/// Work one SCC group may spend before its bindings are abandoned: constrain
/// steps plus members flattened by set operations. The largest group in
/// repo-check and the nixpkgs files `dev lsp-mem` opens spends about 36k;
/// crate2nix's generated `Cargo.nix` spends up to 3.6M.
pub const DEFAULT_BINDING_BUDGET: u64 = 1_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct InferenceLimits {
    pub generated: GeneratedFiles,
    pub binding_budget: u64,
}

impl Default for InferenceLimits {
    fn default() -> Self {
        Self {
            generated: GeneratedFiles::default(),
            binding_budget: DEFAULT_BINDING_BUDGET,
        }
    }
}

impl InferenceLimits {
    /// Whether `module` is left uninferred.
    pub fn skips(&self, module: &Module) -> bool {
        module.generated && self.generated == GeneratedFiles::Skip
    }
}
