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

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct InferenceLimits {
    pub generated: GeneratedFiles,
}

impl InferenceLimits {
    /// Whether `module` is left uninferred.
    pub fn skips(&self, module: &Module) -> bool {
        module.generated && self.generated == GeneratedFiles::Skip
    }
}
