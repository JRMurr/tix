// ==============================================================================
// Type Narrowing — re-exports from lang_ast::narrow
// ==============================================================================
//
// The purely syntactic condition analysis lives in lang_ast::narrow so the
// SCC grouping pass can detect narrowing scopes during its existing AST walk.
// Predicates carry lang_ty::PrimitiveTy directly (lang_ast depends on
// lang_ty), so no conversion layer is needed here.

pub(crate) use lang_ast::narrow::{NarrowBinding, NarrowInfo, NarrowPredicate};

use lang_ast::NameId;
use smol_str::SmolStr;

use crate::TyId;

/// `name.path` is a `fact` in the current branch.
#[derive(Debug, Clone)]
pub(crate) struct PathFact {
    pub name: NameId,
    pub path: Vec<SmolStr>,
    pub fact: TyId,
}

/// Narrowing state to restore when a branch ends.
#[must_use]
pub(crate) struct SavedNarrowing {
    pub names: Vec<(NameId, Option<TyId>)>,
    pub paths: usize,
}
