//! E015 on unions: the verdict depends on the members, not on their order.

use hegel::generators;
use hegel::TestCase;
use lang_ty::hegel_gen::shuffle;

use crate::diagnostic::TixDiagnosticKind;
use crate::tests::check_str;

/// Branch values, with whether `"${value}"` evaluates in Nix.
const MEMBERS: &[(&str, bool)] = &[
    (r#""text""#, true),
    ("./file", true),
    ("null", false),
    ("0", false),
    ("true", false),
    ("[ ]", false),
];

/// `v: if v == 0 then m0 else if v == 1 then m1 else … mN`.
fn chooser(members: &[(&str, bool)]) -> String {
    let (last, init) = members.split_last().expect("at least one member");
    let branches: String = init
        .iter()
        .enumerate()
        .map(|(index, (value, _))| format!("if v == {index} then {value} else "))
        .collect();

    format!("v: {branches}{}", last.0)
}

fn rejects_interpolation(members: &[(&str, bool)]) -> bool {
    let nix = format!(
        r#"let choose = {}; in key: "value: ${{choose key}}""#,
        chooser(members)
    );

    match check_str(&nix).1 {
        Ok(_) => false,
        Err(diagnostic) => match diagnostic.kind {
            TixDiagnosticKind::InvalidInterpolation { .. } => true,
            other => panic!("unexpected error for {nix}: {other}"),
        },
    }
}

#[hegel::test]
fn union_interpolation_ignores_member_order(tc: TestCase) {
    let mut members = MEMBERS.to_vec();
    shuffle(&tc, &mut members);
    let count = tc.draw(
        generators::integers::<usize>()
            .min_value(1)
            .max_value(members.len()),
    );
    members.truncate(count);

    let none_interpolable = members.iter().all(|&(_, interpolable)| !interpolable);
    assert_eq!(
        rejects_interpolation(&members),
        none_interpolable,
        "{}",
        chooser(&members)
    );

    members.reverse();
    assert_eq!(
        rejects_interpolation(&members),
        none_interpolable,
        "{}",
        chooser(&members)
    );
}
