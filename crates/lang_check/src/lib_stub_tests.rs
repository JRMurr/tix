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

/// `makeScope` returns `f`'s attributes plus the scope functions.
#[test]
fn make_scope_keeps_attributes() {
    let scope = |expr: &str| {
        format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
               scope = lib.makeScope lib.callPackageWith (self: {{ a = 1; b = self.a + 1; }});
             in {expr}"
        )
    };
    no_error(&scope(
        "[
           (scope.a + scope.b)
           (scope.callPackage ({ a, b }: a + b) { } + 1)
           ((scope.overrideScope (final: prev: { })).a + 1)
           (scope.newScope { x = 1; } ./pkg.nix { })
           (scope.packages scope).a
         ]",
    ));
    has_error(&scope(r#"scope.a + "s""#));
    has_error(&scope(
        r#"(scope.overrideScope (final: prev: { })).a + "s""#,
    ));
    has_error(&scope("scope.missing"));
}

/// A scope through a let binding, and attributes `overrideScope` adds.
#[test]
fn make_scope_override_adds_attributes() {
    let scope = |expr: &str| {
        format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
               scope = lib.makeScope lib.callPackageWith (self: {{ a = 1; }});
               extended = scope.overrideScope (final: prev: {{ n = prev.a + 1; }});
             in {expr}"
        )
    };
    no_error(&scope(
        "[ (extended.n + extended.a) (extended.callPackage ./pkg.nix { }) ]",
    ));
    has_error(&scope(r#"extended.n + "s""#));
}

/// nixdoc's `Scope` (lib.makeScope's `# Type`) names a stub type.
#[test]
fn nixdoc_scope_is_a_type() {
    let src = indoc! {r#"
        let
          /**
            # Type

            ```
            mkScope :: AttrSet -> Scope
            ```
          */
          mkScope = attrs: attrs // {
            callPackage = f: args: f args;
            newScope = extra: f: args: f args;
            overrideScope = g: { };
            packages = self: { };
          };
        in (mkScope { a = 1; }).callPackage
    "#};
    let registry = std::sync::Arc::new(TypeAliasRegistry::with_builtins());
    let diags =
        crate::CheckBuilder::from_source(src, registry, Default::default(), Default::default())
            .run()
            .diagnostics;
    assert!(diags.is_empty(), "{diags:?}");
}

/// Builtins lib re-exports, record signatures and defaulted options.
#[test]
fn lib_functions_without_noogle_records() {
    let lib_call = |expr: &str| {
        format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
             in {expr}"
        )
    };
    no_error(&lib_call(
        r#"[
          (lib.elemAt [ 1 ] 0 + 1)
          (lib.strings.stringLength "a" + 1)
          (lib.nameValuePair "a" 1).value
          (lib.mapAttrs' (n: v: lib.nameValuePair n (v + 1)) { a = 1; })
          ((lib.partition (x: x > 1) [ 1 2 ]).right)
          (lib.strings.trimWith { start = true; } " a")
          (lib.generators.toLua { } 1)
        ]"#,
    ));
    has_error(&lib_call(r#"lib.elemAt [ 1 ] 0 + "s""#));
    has_error(&lib_call(r#"(lib.nameValuePair "a" 1).value + "s""#));
    has_error(&lib_call("(lib.partition (x: x > 1) [ 1 ]).left"));
    has_error(&lib_call(r#"lib.strings.trimWith { middle = true; } " a""#));
}

/// Record functions keep their inputs' fields.
#[test]
fn record_functions_keep_fields() {
    let lib_call = |expr: &str| {
        format!(
            "let
               /** type: lib :: Lib */
               lib = import <nixpkgs/lib>;
             in {expr}"
        )
    };
    no_error(&lib_call(
        "[
          ((lib.mergeAttrs { a = 1; } { b = 2; }).b + 1)
          ((lib.recurseIntoAttrs { a = 1; }).a + 1)
          (({ b = 1; } // lib.optionalAttrs true { a = 1; }).b + 1)
        ]",
    ));
    has_error(&lib_call(
        r#"(lib.mergeAttrs { a = 1; } { b = 2; }).b + "s""#,
    ));
    has_error(&lib_call("(lib.recurseIntoAttrs { a = 1; }).c"));
    has_error(&lib_call(r#"(lib.optionalAttrs true { a = 1; }).a + "s""#));
}

/// `lib.hasAttr` narrows like `builtins.hasAttr` (disko's toposort check).
#[test]
fn lib_has_attr_narrows() {
    no_error(indoc! {r#"
        let
          /** type: lib :: Lib */
          lib = import <nixpkgs/lib>;
          sorted = lib.toposort (a: b: a < b) [ 1 2 ];
        in
        if lib.hasAttr "cycle" sorted then sorted.cycle else sorted.result
    "#});
}
