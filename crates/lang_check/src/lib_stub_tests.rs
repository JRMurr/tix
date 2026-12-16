//! The shipped nixpkgs lib stubs (`stubs/lib.tix`) against code written
//! the way nixpkgs writes it.

use crate::aliases::TypeAliasRegistry;
use indoc::indoc;

use super::check_str_with_aliases;

#[track_caller]
fn no_error(src: &str) {
    let registry = TypeAliasRegistry::with_builtins();
    if let Err(err) = check_str_with_aliases(src, &registry).1 {
        panic!("{src}\nunexpected error: {err:?}");
    }
}

/// nixpkgs' own `FileSet` is the internal record; paths are coerced first.
#[test]
fn fileset_is_the_internal_record() {
    no_error(indoc! {r#"
        let
          /**
            # Type

            ```
            _isEmpty :: FileSet -> Bool
            ```
          */
          _isEmpty = fileset: fileset._internalIsEmptyWithoutBase;
        in _isEmpty
    "#});
}

/// The public functions still take a bare path.
#[test]
fn fileset_functions_accept_paths() {
    no_error(indoc! {"
        let
          /** type: lib :: Lib */
          lib = import <nixpkgs/lib>;
        in lib.fileset.union ./a (lib.fileset.unions [ ./b ./c ])
    "});
}
