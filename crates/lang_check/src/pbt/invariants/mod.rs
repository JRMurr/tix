// ==============================================================================
// Invariant suite: properties every checker revision must keep
// ==============================================================================
//
// Whole-bug-class properties, the baseline for architecture work:
//
// - `order`: permuting let bindings, attrset fields, set-op members in
//   annotations, or the order files are checked in gives an equal `Scheme`.
// - `print_parse`: printing a type and parsing the text back (`.tix` `val`
//   and doc-comment `type:` grammars) gives an equal type, for generated
//   types and for inferred ones (what `tix stubs infer` emits).
// - `export`: a binding used locally has the same type as the same binding
//   used through `import` of a file exporting it.
// - `oracle`: `nix eval` succeeding implies tix reports no error, and the
//   value inhabits the inferred type. Needs `nix`; ignored by default.
//
// Each general test is restricted to the fragment that holds today; every
// known counterexample outside it is an `#[ignore]`d test named after the
// behaviour, so fixes show up as ignored tests that start passing:
//
//   cargo nextest run -p lang_check -E 'test(pbt::invariants)' --run-ignored only
//
// Run the suite with more cases (default counts keep it fast):
//
//   HEGEL_TEST_CASES=5000 cargo nextest run -p lang_check -E 'test(pbt::invariants)'
//   TIX_NIX_ORACLE=1 HEGEL_TEST_CASES=500 cargo nextest run -p lang_check \
//       -E 'test(pbt::invariants::oracle)' --run-ignored only
//
// `./scripts/pbt.sh` runs it too (the oracle only with `TIX_NIX_ORACLE=1`).

mod export;
mod oracle;
mod order;
mod print_parse;
mod programs;
mod project;

use std::sync::Arc;

use lang_ty::{OutputTy, Owned, OwnedTy, SArena, SNode, Scheme, TyNode, TyRef, TypeArena};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::aliases::TypeAliasRegistry;
use crate::{extract_file_signature, CheckBuilder};

/// The exported type of a single-file program (what other files import),
/// as displayed.
fn signature_ty(src: &str) -> Option<OwnedTy> {
    let result = CheckBuilder::from_source(
        src,
        Arc::new(TypeAliasRegistry::default()),
        HashMap::default(),
        Arc::default(),
    )
    .run();
    extract_file_signature(&result).map(|sig| sig.scheme.ty().render())
}

/// Whether any node under `root` satisfies `pred`.
fn any_node(arena: &TypeArena, root: TyRef, pred: &impl Fn(&TypeArena, &OutputTy) -> bool) -> bool {
    let mut seen = HashSet::default();
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        if !seen.insert(ty) {
            continue;
        }
        let node = &arena[ty];
        if pred(arena, node) {
            return true;
        }
        node.for_each_child(&mut |child| stack.push(child));
    }
    false
}

/// `~T` with `T` not an atom (e.g. `~{ a: b, ... }` from `x ? a`): the
/// annotation grammar only negates atoms.
fn has_compound_negation(arena: &TypeArena, root: TyRef) -> bool {
    any_node(arena, root, &|arena, node| {
        let OutputTy::Neg(inner) = node else {
            return false;
        };
        matches!(
            arena[*inner],
            OutputTy::AttrSet(_) | OutputTy::List(_) | OutputTy::Lambda { .. }
        )
    })
}

/// An optional field shown with its default (`b?: b = int`): the annotation
/// grammar has no default syntax.
fn has_shown_default(arena: &TypeArena, root: TyRef) -> bool {
    any_node(arena, root, &|_, node| {
        let OutputTy::AttrSet(attr) = node else {
            return false;
        };
        attr.fields.keys().any(|k| attr.shown_default(k).is_some())
    })
}

/// `ty` as a scheme of its own: every `Import` copied in.
fn inlined(ty: &OwnedTy) -> Owned<SNode> {
    let mut arena = SArena::new();
    let root = arena.lift(&ty.arena, ty.root);
    Owned::new(Arc::new(arena), root)
}

/// Scheme with union/intersection members flattened and deduplicated, so
/// `(a | b) | c` and `a | b | c` compare equal.
fn flat_signature(arena: &TypeArena, root: TyRef) -> Arc<Scheme> {
    let mut arena = arena.clone();
    let root = arena.normalize_set_ops(root);
    Scheme::new(&inlined(&OwnedTy::new(Arc::new(arena), root)))
}
