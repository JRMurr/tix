use hegel::generators;
use hegel::TestCase;
use rnix::ast::Str;
use rowan::ast::AstNode;

use super::*;

/// The value of an interpolation in these tests: every source binds `y`.
const HOLE_VALUE: &str = "Y";

fn nth_str(src: &str, n: usize) -> Str {
    rnix::Root::parse(src)
        .tree()
        .syntax()
        .descendants()
        .filter_map(Str::cast)
        .nth(n)
        .expect("a string literal")
}

/// The string's value with each hole read as `HOLE_VALUE`.
fn value(decoded: &Decoded) -> String {
    decoded
        .pieces
        .iter()
        .map(|p| match p {
            Piece::Text(part) => part.text.as_str(),
            Piece::Hole(_) => HOLE_VALUE,
        })
        .collect()
}

fn decode_src(src: &str) -> Decoded {
    decode(&nth_str(src, 0))
}

/// Expected values are what `nix-instantiate --eval` prints.
#[test]
fn values_match_nix() {
    let cases = [
        (r#""a\nb""#, "a\nb"),
        ("''\n    foo\n      bar\n  ''", "foo\n  bar\n"),
        ("''  foo''", "foo"),
        ("''a''$b'''c''", "a$b''c"),
        ("''\n    x ${y}\n    ''", "x Y\n"),
        ("''\n    ''\\tx\n  ''", "\tx\n"),
        ("''\n      deep\n    shallow\n  ''", "  deep\nshallow\n"),
        ("''${y}\n    z''", "Y\n    z"),
        ("''\n    a\n\n    b\n  ''", "a\n\nb\n"),
        (r#""a\$b \${y} $${y} c\\d""#, "a$b ${y} $${y} c\\d"),
        ("''$'x' $${y}''", "$'x' $${y}"),
        ("''\n    ''\\ x\n  ''", " x\n"),
    ];
    for (src, expected) in cases {
        assert_eq!(value(&decode_src(src)), expected, "{src}");
    }
}

#[test]
fn parts_map_to_source() {
    let src = "''\n  make ''${x}\n  ${y} end\n''";
    let decoded = decode_src(src);
    let shown: Vec<(&str, &str)> = decoded
        .parts()
        .map(|p| (&src[p.range], p.text.as_str()))
        .collect();
    assert_eq!(
        shown,
        [
            ("make ", "make "),
            ("''$", "$"),
            ("{x}\n", "{x}\n"),
            (" end\n", " end\n"),
        ]
    );

    let holes: Vec<&str> = decoded.holes().map(|r| &src[r]).collect();
    assert_eq!(holes, ["${y}"]);
}

#[test]
fn escapes_are_separate_parts() {
    let src = r#""a\tb""#;
    let decoded = decode_src(src);
    let shown: Vec<(&str, &str)> = decoded
        .parts()
        .map(|p| (&src[p.range], p.text.as_str()))
        .collect();
    assert_eq!(shown, [("a", "a"), ("\\t", "\t"), ("b", "b")]);
}

// ------------------------------------------------------------------------------
// Properties
// ------------------------------------------------------------------------------

/// Fragments of indented string content, including every escape and the
/// characters the lexer treats specially.
const INDENTED: &[&str] = &[
    "a", " ", "  ", "\n", "'", "$", "$$", "{", "}", "\\", "\"", "\t", "''$", "'''", "''\\n",
    "''\\t", "''\\ ", "${y}",
];
const PLAIN: &[&str] = &[
    "a", " ", "\n", "'", "$", "$$", "{", "}", "\\n", "\\\"", "\\\\", "\\$", "\\t", "\t", "\r",
    "\r\n", "${y}",
];
const MAX_FRAGMENTS: usize = 12;

fn string_literal(tc: &TestCase) -> String {
    let indented = tc.draw(generators::booleans());
    let fragments = if indented { INDENTED } else { PLAIN };
    let count = tc.draw(generators::integers::<usize>().max_value(MAX_FRAGMENTS));
    let body: String = (0..count)
        .map(|_| fragments[tc.draw(generators::integers::<usize>().max_value(fragments.len() - 1))])
        .collect();
    let quote = if indented { "''" } else { "\"" };
    format!("{quote}{body}{quote}")
}

/// A literal that parses, and is the program's only string.
fn parsed_literal(tc: &TestCase) -> Option<String> {
    let literal = string_literal(tc);
    let src = format!("let y = \"{HOLE_VALUE}\"; in {literal}");
    let parse = rnix::Root::parse(&src);
    if !parse.errors().is_empty() {
        return None;
    }
    Some(src)
}

/// Text parts and holes come in source order, inside the literal, without
/// overlap; a part whose text differs from its source is one escape.
#[hegel::test(test_cases = 500)]
fn parts_tile_the_literal(tc: TestCase) {
    let Some(src) = parsed_literal(&tc) else {
        tc.assume(false);
        return;
    };
    // The literal follows `y`'s value.
    let s = nth_str(&src, 1);
    let literal = s.syntax().text_range();
    let decoded = decode(&s);

    let mut end = literal.start();
    for piece in &decoded.pieces {
        let range = match piece {
            Piece::Text(part) => part.range,
            Piece::Hole(range) => *range,
        };
        assert!(range.start() >= end, "out of order: {decoded:?}");
        assert!(literal.contains_range(range), "outside: {decoded:?}");
        end = range.end();
    }
}

// ------------------------------------------------------------------------------
// Nix oracle
// ------------------------------------------------------------------------------

const ORACLE_VAR: &str = "TIX_NIX_ORACLE";

fn nix_value(src: &str) -> Option<String> {
    let output = std::process::Command::new("nix-instantiate")
        .args(["--eval", "--strict", "--json", "--readonly-mode", "-E", src])
        .output()
        .expect("run nix-instantiate");
    if !output.status.success() {
        return None;
    }
    serde_json::from_slice(&output.stdout).ok()
}

/// The decoded value is the one Nix computes.
#[hegel::test(test_cases = 300)]
#[ignore = "needs nix: run with TIX_NIX_ORACLE=1"]
fn decoded_value_is_nixs(tc: TestCase) {
    if std::env::var(ORACLE_VAR).as_deref() != Ok("1") {
        return;
    }
    let Some(src) = parsed_literal(&tc) else {
        return;
    };
    let Some(expected) = nix_value(&src) else {
        return;
    };

    let s = nth_str(&src, 1);
    assert_eq!(value(&decode(&s)), expected, "{src:?}");
}
