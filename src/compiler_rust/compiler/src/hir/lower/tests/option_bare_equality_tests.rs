//! `T? == T` is a type error, not an implicit unwrap.
//! Bug: doc/08_tracking/bug/seed_option_equality_unwraps_inconsistently_2026-12-09.md

use simple_parser::Parser;

use super::parse_and_lower;

const PRELUDE: &str = "fn oi() -> i64?:\n    Some(3)\nfn ob() -> bool?:\n    Some(false)\nfn ot() -> text?:\n    Some(\"abc\")\nfn none_i() -> i64?:\n    None\nfn otx() -> Option<text>:\n    Some(\"abc\")\n";

fn lower(body: &str) -> Result<(), String> {
    parse_and_lower(&format!("{PRELUDE}fn main() -> i64:\n{body}")).map(|_| ()).map_err(|e| e.to_string())
}

fn eval(source: &str) -> Result<i32, String> {
    let mut parser = Parser::new(source);
    let ast = parser.parse().map_err(|e| format!("parse error: {e:?}"))?;
    crate::interpreter::evaluate_module(&ast.items).map_err(|e| e.to_string())
}

#[test]
fn hir_rejects_optional_compared_with_bare_payload() {
    let cases = [
        ("fn i64? == int", "    if oi() == 3:\n        return 1\n    0\n"),
        ("fn bool? == bool", "    if ob() == false:\n        return 1\n    0\n"),
        ("fn text? == text", "    if ot() == \"abc\":\n        return 1\n    0\n"),
        ("fn text? != text", "    if ot() != \"abc\":\n        return 1\n    0\n"),
        ("Option<text> == text", "    if otx() == \"abc\":\n        return 1\n    0\n"),
        ("bare on the left", "    if 3 == oi():\n        return 1\n    0\n"),
        ("Some literal == int", "    if Some(3) == 3:\n        return 1\n    0\n"),
        ("typed local", "    val a: i64? = oi()\n    if a == 3:\n        return 1\n    0\n"),
        ("to_equal matcher", "    expect(ot()).to_equal(\"abc\")\n    0\n"),
        ("to_not_equal matcher", "    expect(oi()).to_not_equal(4)\n    0\n"),
        (".? == int", "    if oi().? == 3:\n        return 1\n    0\n"),
        (".? != typed text var", "    val bare: text = \"abc\"\n    if ot().? != bare:\n        return 1\n    0\n"),
        ("bound .? == int", "    val e = oi().?\n    if e == 3:\n        return 1\n    0\n"),
        ("expect(.?) to_equal int", "    expect(oi().?).to_equal(3)\n    0\n"),
    ];
    for (label, body) in cases {
        let msg = lower(body).expect_err(label);
        assert!(
            msg.contains(crate::hir::LOWERING_TYPE_ERROR_TAG) && msg.contains("cannot compare an optional"),
            "{label}: expected the E1003 Option-vs-bare error, got: {msg}"
        );
    }
}

#[test]
fn hir_accepts_option_vs_option_absence_and_unwrapped_comparisons() {
    let cases = [
        ("Some constructor", "    if oi() == Some(3):\n        return 1\n    0\n"),
        ("Some constructor vs text?", "    if ot() == Some(\"abc\"):\n        return 1\n    0\n"),
        ("list last vs Some", "    val xs: [text] = [\"a\"]\n    if xs.last() != Some(\"..\"):\n        return 1\n    0\n"),
        ("two optionals", "    val a: i64? = 3\n    if a == oi():\n        return 1\n    0\n"),
        ("None", "    if none_i() == None:\n        return 1\n    0\n"),
        ("coalesced", "    if (oi() ?? -1) == 3:\n        return 1\n    0\n"),
        ("presence", "    if oi().is_some():\n        return 1\n    0\n"),
        ("Option<text> coalesced", "    if (otx() ?? \"\") == \"abc\":\n        return 1\n    0\n"),
        ("matcher on coalesced", "    expect(ot() ?? \"\").to_equal(\"abc\")\n    0\n"),
        ("payload class differs", "    if ot() == 3:\n        return 1\n    0\n"),
    ];
    for (label, body) in cases {
        if let Err(msg) = lower(body) {
            assert!(!msg.contains("cannot compare an optional"), "{label}: rejected as Option-vs-bare: {msg}");
        }
    }
}

/// The interpreter itself has no value-level Option-vs-bare rule: the driver
/// runs the static HIR check before interpreting
/// (`reject_option_vs_bare_eq_in_interpreted_code`). A value rule refused
/// bare-declared slots that still hold `Some` at runtime.
#[test]
fn interpreter_assertion_keeps_option_vs_option_and_bare_slots() {
    let ok = [
        "expect(oi()).to_equal(Some(3))",
        "expect(oi() ?? -1).to_equal(3)",
        // A literal assigned to a `T?` slot stays bare at runtime: Option
        // vs Option, which the value-level bridge must keep comparing.
        "val a: i64? = 3\n    expect(a).to_equal(oi())",
        "val plain: i64 = oi()\n    expect(plain).to_equal(3)",
    ];
    for matcher in ok {
        let src = format!("{PRELUDE}fn main() -> i64:\n    {matcher}\n    0\nmain()\n");
        if let Err(msg) = eval(&src) {
            assert!(!msg.contains("cannot compare an optional value"), "{matcher}: {msg}");
        }
    }
}
