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

/// `toDerivation` builds a derivation-like record without `drvPath` etc.
#[test]
fn derivation_needs_only_core_fields() {
    no_error(indoc! {r#"
        let
          /**
            # Type

            ```
            toDerivation :: Path -> Derivation
            ```
          */
          toDerivation =
            path:
            let
              res = {
                type = "derivation";
                name = "x";
                outPath = builtins.storePath path;
                outputs = [ "out" ];
                out = res;
                outputName = "out";
              };
            in
            res;
        in toDerivation
    "#});
}

#[test]
fn lib_predicates_narrow() {
    for (pred, use_) in [
        ("isString", "builtins.stringLength v"),
        ("isInt", "v + 1"),
        ("isBool", "v && true"),
        ("isFloat", "v + 1.0"),
        ("isPath", "v + /x"),
        ("isList", "builtins.length v"),
        ("isFunction", "v 1"),
    ] {
        no_error(&format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
               inherit (lib) {pred};
               f = v: if {pred} v then {use_} else 0;
               g = v: if lib.{pred} v then {use_} else 0;
             in [ (f null) (g null) ]"
        ));
    }
}

/// A submodule may be a path to a module file.
#[test]
fn submodule_accepts_path() {
    no_error(indoc! {"
        let
          /** type: lib :: Lib */
          lib = import <nixpkgs/lib>;
        in lib.types.submodule ./server.nix
    "});
}

/// `callPackage` takes a string naming a file (`\"${modulesPath}/x.nix\"`).
#[test]
fn call_package_accepts_string() {
    no_error(indoc! {r#"
        let
          /** type: pkgs :: Pkgs */
          pkgs = import <nixpkgs> { };
        in pkgs.callPackage "${./.}/pkg.nix" { }
    "#});
}

#[track_caller]
fn has_error(src: &str) {
    let registry = TypeAliasRegistry::with_builtins();
    if check_str_with_aliases(src, &registry).1.is_ok() {
        panic!("{src}\nexpected an error");
    }
}

/// A file set is tagged `_type = "fileset"`.
#[test]
fn fileset_tag_is_literal() {
    let fileset = |tag: &str| {
        format!(
            r#"let
                 /** type: fs :: FileSet */
                 fs = {{ _type = "{tag}"; _internalVersion = 3; _internalIsEmptyWithoutBase = true; }};
               in fs"#
        )
    };
    no_error(&fileset("fileset"));
    has_error(&fileset("derivation"));
}

/// `symlinkJoin` derives `name` from `pname` and `version`.
#[test]
fn symlink_join_accepts_pname_version() {
    no_error(indoc! {r#"
        let
          /** type: pkgs :: Pkgs */
          pkgs = import <nixpkgs> { };
        in [
          (pkgs.symlinkJoin { pname = "tools"; version = "1"; paths = [ ]; })
          (pkgs.symlinkJoin { name = "tools"; paths = [ ]; })
        ]
    "#});
    has_error(indoc! {r#"
        let
          /** type: pkgs :: Pkgs */
          pkgs = import <nixpkgs> { };
        in pkgs.symlinkJoin { pname = "tools"; paths = [ ]; }
    "#});
}

/// `mkShell` comes from `callPackage`, so it has `override`.
#[test]
fn mk_shell_overridable() {
    no_error(indoc! {r#"
        let
          /** type: pkgs :: Pkgs */
          pkgs = import <nixpkgs> { };
        in [
          (pkgs.mkShell { packages = [ ]; })
          ((pkgs.mkShell.override { stdenv = pkgs.stdenv; }) { packages = [ ]; }).name
          ((pkgs.mkShellNoCC.override { }) { }).name
        ]
    "#});
}

/// noogle's named types map to real types, not free variables.
#[test]
fn noogle_named_types_are_defined() {
    let lib_call = |expr: &str| {
        format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
             in {expr}"
        )
    };
    no_error(&lib_call(
        r#"[ ((lib.network.fromString "::1").prefixLength + 1) (lib.gvariant.mkInt32 1)._type ]"#,
    ));
    has_error(&lib_call(r#"(lib.network.fromString "::1").address + 1"#));
    has_error(&lib_call("lib.gvariant.mkInt32 1 + 1"));
    has_error(&lib_call(r#"lib.gvariant.mkEmptyArray 1"#));
    has_error(&lib_call(
        "(lib.makeScope lib.callPackageWith (self: { })) + 1",
    ));
}

/// `catAttrs` gives the selected field, not every field of the records.
#[test]
fn cat_attrs_selects_one_field() {
    no_error(indoc! {r#"
        let
          /** type: lib :: Lib */
          lib = import ./lib.nix;
          names = lib.catAttrs "name" [ { name = "a"; enable = true; } ];
        in lib.concatStringsSep ", " names
    "#});
}
