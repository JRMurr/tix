use indoc::indoc;
use lang_check::aliases::TypeAliasRegistry;

use super::*;
use crate::test_util::TestAnalysis;

const STUBS: &str = indoc! {r#"
    type Embedded(lang) = string;
    type Bash = Embedded("bash");
    type Python = Embedded("python");

    val writeShellScript :: string -> Bash -> int;
    val writePython :: string -> { ... } -> Python -> int;
    val writeText :: string -> string -> int;
    val mkDerivation :: ({ name: string, buildPhase?: Bash, ... } | ({ ... } -> { name: string, buildPhase?: Bash, ... })) -> int;
    val mkShell :: { packages?: [int], shellHook?: Bash, ... } -> int;
    val scripts :: [Bash] -> int;
    val runNullable :: (Bash | null) -> int;
    val optionalString :: bool -> string -> string;
    val strlen :: string -> int;
"#};

fn registry() -> TypeAliasRegistry {
    let mut registry = TypeAliasRegistry::default();
    let file = comment_parser::parse_tix_file(STUBS).expect("parse stubs");
    registry.load_tix_file(&file);
    registry
}

/// Each region's literal source and language.
fn found(src: &str) -> Vec<(String, String)> {
    let t = TestAnalysis::with_registry(src, registry());
    regions(&t.snapshot(), &t.root)
        .into_iter()
        .map(|r| (src[r.range].to_owned(), r.lang.to_string()))
        .collect()
}

fn bash(literal: &str) -> (String, String) {
    (literal.to_owned(), "bash".to_owned())
}

#[test]
fn argument_of_a_function() {
    let src = r#"writeShellScript "name" ''echo hi''"#;
    assert_eq!(found(src), [bash("''echo hi''")]);
}

#[test]
fn field_of_an_attrset_argument() {
    let src = r#"mkDerivation { name = "x"; buildPhase = ''make''; }"#;
    assert_eq!(found(src), [bash("''make''")]);
}

#[test]
fn field_of_a_final_attrs_lambda() {
    let src = r#"mkDerivation (finalAttrs: { name = "x"; buildPhase = ''make''; })"#;
    assert_eq!(found(src), [bash("''make''")]);
}

#[test]
fn list_element() {
    let src = r#"scripts [ "ls" ''pwd'' ]"#;
    assert_eq!(found(src), [bash(r#""ls""#), bash("''pwd''")]);
}

#[test]
fn operands_of_a_concatenation() {
    let src = r#"writeShellScript "n" (''make'' + ''install'')"#;
    assert_eq!(found(src), [bash("''make''"), bash("''install''")]);
}

#[test]
fn argument_of_a_string_function() {
    let src =
        r#"mkDerivation { name = "x"; buildPhase = ''make'' + optionalString true ''check''; }"#;
    assert_eq!(found(src), [bash("''make''"), bash("''check''")]);
}

#[test]
fn string_function_outside_code_is_not_code() {
    assert_eq!(
        found(r#"writeShellScript (optionalString true "n") "ls""#),
        [bash(r#""ls""#)]
    );
}

#[test]
fn argument_of_a_non_string_function_is_not_code() {
    // `strlen`'s result isn't a string, so its argument isn't the code.
    assert_eq!(
        found(r#"runNullable (if strlen "a" == 1 then "ls" else null)"#),
        [bash(r#""ls""#)]
    );
}

#[test]
fn nullable_parameter() {
    assert_eq!(found(r#"runNullable "ls""#), [bash(r#""ls""#)]);
}

#[test]
fn second_language() {
    let src = r#"writePython "p" { } ''print(1)''"#;
    assert_eq!(
        found(src),
        [("''print(1)''".to_owned(), "python".to_owned())]
    );
}

#[test]
fn through_parens_and_branches() {
    let src = r#"c: writeShellScript "n" (if c then ''a'' else "b")"#;
    assert_eq!(found(src), [bash("''a''"), bash(r#""b""#)]);
}

#[test]
fn plain_string_parameter_is_not_a_region() {
    assert_eq!(found(r#"writeText "n" ''hello''"#), []);
}

#[test]
fn let_bound_with_agreeing_uses() {
    let src = indoc! {r#"
        let s = ''echo''; in [ (writeShellScript "a" s) (mkShell { shellHook = s; }) ]
    "#};
    assert_eq!(found(src), [bash("''echo''")]);
}

#[test]
fn let_bound_with_disagreeing_uses() {
    let src = indoc! {r#"
        let s = ''echo''; in [ (writeShellScript "a" s) (writeText "b" s) ]
    "#};
    assert_eq!(found(src), []);
}

#[test]
fn let_bound_attrset_argument() {
    let src = indoc! {r#"
        let attrs = { name = "x"; buildPhase = ''make''; }; in mkDerivation attrs
    "#};
    assert_eq!(found(src), [bash("''make''")]);
}

#[test]
fn annotated_binding() {
    let src = indoc! {r#"
        let
          /** type: s :: Bash */
          s = ''echo'';
        in s
    "#};
    assert_eq!(found(src), [bash("''echo''")]);
}

#[test]
fn annotated_function_parameter() {
    let src = indoc! {r#"
        let
          /** type: run :: Bash -> int */
          run = script: 1;
        in run ''ls''
    "#};
    assert_eq!(found(src), [bash("''ls''")]);
}

#[test]
fn region_in_a_region_hole() {
    let src = r#"x: writeShellScript "n" ''echo ${writeShellScript "m" "ls"}''"#;
    assert_eq!(
        found(src),
        [
            bash(r#"''echo ${writeShellScript "m" "ls"}''"#),
            bash(r#""ls""#)
        ]
    );
}

#[test]
fn self_referential_binding_terminates() {
    let src = r#"let s = s; t = ''x''; in t"#;
    assert_eq!(found(src), []);
}

#[test]
fn embedded_alias_names() {
    assert_eq!(
        embedded_lang(r#"Embedded("bash")"#).as_deref(),
        Some("bash")
    );
    assert_eq!(embedded_lang("Embedded(a)"), None);
    assert_eq!(embedded_lang("Bash"), None);
}

/// Each region's literal source and language, with the built-in stubs.
fn found_builtin(src: &str) -> Vec<(String, String)> {
    let t = TestAnalysis::with_registry(src, TypeAliasRegistry::with_builtins());
    regions(&t.snapshot(), &t.root)
        .into_iter()
        .map(|r| (src[r.range].to_owned(), r.lang.to_string()))
        .collect()
}

fn lang(literal: &str, lang: &str) -> (String, String) {
    (literal.to_owned(), lang.to_owned())
}

#[test]
fn builtin_stub_languages() {
    let src = indoc! {r#"
        {
          # type: pkgs :: Pkgs
          pkgs,
        }:
        [
          (pkgs.testers.runNixOSTest { name = "t"; testScript = ''start_all()''; })
          (pkgs.testers.runNixOSTest { name = "t"; testScript = { nodes, ... }: ''machine.wait()''; })
          (pkgs.writers.writeLua "l" { } ''print(1)'')
          (pkgs.writers.writeFish "f" ''echo hi'')
        ]
    "#};
    assert_eq!(
        found_builtin(src),
        [
            lang("''start_all()''", "python"),
            lang("''machine.wait()''", "python"),
            lang("''print(1)''", "lua"),
            lang("''echo hi''", "fish"),
        ]
    );
}

const MODULE_STUBS: &str = indoc! {r#"
    type Embedded(lang) = string;
    type Bash = Embedded("bash");
    type Fish = Embedded("fish");
    val config :: {
      systemd: { services: { _: { script: Bash, description: string, ... } }, ... },
      programs: { fish: { interactiveShellInit: Fish, ... }, ... },
      ...
    };
    val lib :: {
      mkIf: bool -> a -> a,
      mkMerge: [a] -> a,
      mkAfter: a -> a,
      mkDefault: a -> a,
      ...
    };
"#};

/// Each region's literal source and language, in a module context.
fn found_in_module(src: &str) -> Vec<(String, String)> {
    let ctx = crate::test_util::ContextTestSetup::new(src, MODULE_STUBS);
    let root = ctx.root();
    regions(&ctx.snapshot(), &root)
        .into_iter()
        .map(|r| (src[r.range].to_owned(), r.lang.to_string()))
        .collect()
}

#[test]
fn module_option_definitions() {
    let src = indoc! {r#"
        { lib, ... }:
        {
          systemd.services.hello.script = ''echo top'';
          systemd.services.hello.description = "not code";
          programs.fish.interactiveShellInit = lib.mkAfter ''set -x A 1'';
        }
    "#};
    assert_eq!(
        found_in_module(src),
        [lang("''echo top''", "bash"), lang("''set -x A 1''", "fish")]
    );
}

#[test]
fn module_config_through_wrappers() {
    let src = indoc! {r#"
        { lib, ... }:
        {
          options = { };
          config = lib.mkIf true (lib.mkMerge [
            { systemd.services.a.script = ''echo a''; }
            (lib.mkDefault { systemd.services.b.script = ''echo b''; })
          ]);
        }
    "#};
    assert_eq!(
        found_in_module(src),
        [lang("''echo a''", "bash"), lang("''echo b''", "bash")]
    );
}

#[test]
fn non_module_files_have_no_option_regions() {
    // Without a context, a top-level attrset is not a module.
    assert_eq!(
        found(r#"{ systemd.services.hello.script = ''echo''; }"#),
        []
    );
}
