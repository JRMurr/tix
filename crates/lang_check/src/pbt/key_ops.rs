// ==============================================================================
// Property-Based Tests for Key Operators — monotonicity
// ==============================================================================
//
// For a closed record `R1 <: R2` (R1 keeps all of R2's required fields and
// some optional ones) and keys `K`, every operator must keep the order:
// `Op(R1) <: Op(R2)`. Checked both on concrete records (reduced when
// interned) and through a generic `op :: r -> Op(r)` (the `Ty::KeyOp` rules).

use hegel::generators;
use hegel::TestCase;

use crate::aliases::TypeAliasRegistry;
use crate::tests::check_str_with_aliases;

const FIELDS: [&str; 4] = ["a", "b", "c", "d"];
const FIELD_TYS: [&str; 3] = ["int", "string", "bool"];

struct Field {
    name: &'static str,
    ty: &'static str,
    optional: bool,
}

fn record(fields: &[&Field]) -> String {
    let fields: Vec<String> = fields
        .iter()
        .map(|f| format!("{}{}: {}", f.name, if f.optional { "?" } else { "" }, f.ty))
        .collect();
    format!("{{ {} }}", fields.join(", "))
}

/// `(R1, R2)` with `R1 <: R2`.
fn record_pair(tc: &TestCase) -> (String, String) {
    let mut wide = Vec::new();
    for name in FIELDS {
        if !tc.draw(generators::booleans()) {
            continue;
        }
        wide.push(Field {
            name,
            ty: tc.draw(generators::sampled_from(FIELD_TYS.to_vec())),
            optional: tc.draw(generators::booleans()),
        });
    }
    let narrow: Vec<&Field> = wide
        .iter()
        .filter(|f| !f.optional || tc.draw(generators::booleans()))
        .collect();
    (record(&narrow), record(&wide.iter().collect::<Vec<_>>()))
}

/// A non-empty literal key union over `FIELDS` and one absent key.
fn key_union(tc: &TestCase) -> String {
    let keys: Vec<String> = FIELDS
        .iter()
        .chain(["z"].iter())
        .filter(|_| tc.draw(generators::booleans()))
        .map(|key| format!("\"{key}\""))
        .collect();
    if keys.is_empty() {
        return "\"a\"".into();
    }
    keys.join(" | ")
}

/// `Op(r)` for a record placeholder `r`.
fn operator(tc: &TestCase) -> String {
    match tc.draw(generators::integers::<u8>().max_value(2)) {
        0 => "[Keys(r)]".into(),
        1 => format!("Pick(r, {})", key_union(tc)),
        _ => format!("Omit(r, {})", key_union(tc)),
    }
}

fn checks(tix: &str, nix: &str) -> Result<(), String> {
    let file = comment_parser::parse_tix_file(tix).expect("parse tix");
    let mut registry = TypeAliasRegistry::new();
    registry.load_tix_file(&file);
    check_str_with_aliases(nix, &registry)
        .1
        .map(|_| ())
        .map_err(|err| format!("{:?}", err.kind))
}

#[hegel::test(test_cases = 300)]
fn key_ops_monotone(tc: TestCase) {
    let (narrow, wide) = record_pair(&tc);
    let op = operator(&tc);
    let of = |src: &str| op.replace("(r", &format!("({src}"));
    let wide_op = of(&wide);

    let tix = format!(
        "val narrowOp :: {}; val need :: {wide_op} -> int; val x :: {narrow}; val op :: r -> {op};",
        of(&narrow)
    );
    let concrete = checks(&tix, "need narrowOp");
    assert!(concrete.is_ok(), "{tix}: concrete: {concrete:?}");
    let generic = checks(&tix, "need (op x)");
    assert!(generic.is_ok(), "{tix}: generic: {generic:?}");
}
