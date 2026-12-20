//! Named arguments re-ordered into declared slots keep SOURCE evaluation
//! order (`keep_source_evaluation_order`): a call whose order flip cannot be
//! observed keeps the plain re-ordered arguments (no `LetIn`), a conflicting
//! one binds the source-earlier arguments first.
//!
//! Bug: `doc/08_tracking/bug/jit_named_method_args_bound_by_position_2026-12-02.md`.

use super::parse_and_lower;
use crate::hir::types::*;

const PRELUDE: &str = "class Pt:\n    x: i64\n    y: i64\n\n\
class W:\n    k: i64\n\n    fn plus(a: Pt, b: Pt) -> i64:\n        a.x + b.x\n\n\
fn next() -> i64:\n    1\n\n\
fn pair(a: i64, b: i64) -> i64:\n    a * 10 + b\n\n";

/// The arguments of the call returned by `func_name`'s `return`.
fn returned_call_args(module: &HirModule, func_name: &str) -> Vec<HirExpr> {
    let func = module
        .functions
        .iter()
        .find(|f| f.name == func_name)
        .unwrap_or_else(|| panic!("function `{func_name}` not lowered"));
    let value = func
        .body
        .iter()
        .find_map(|stmt| match stmt {
            HirStmt::Return(Some(value)) => Some(value.clone()),
            _ => None,
        })
        .expect("return value");
    match value.kind {
        HirExprKind::Call { args, .. } | HirExprKind::MethodCall { args, .. } => args,
        other => panic!("expected a call, got {other:?}"),
    }
}

fn lower(body: &str) -> HirModule {
    parse_and_lower(&format!("{PRELUDE}fn t(q: Pt, w: W) -> i64:\n{body}")).expect("lower ok")
}

fn has_let_in(args: &[HirExpr]) -> bool {
    format!("{args:?}").contains("LetIn")
}

#[test]
fn in_order_named_args_keep_the_plain_call() {
    let args = returned_call_args(&lower("    return pair(a: next(), b: next())\n"), "t");
    assert!(!has_let_in(&args), "in-order call must not bind temporaries: {args:?}");
}

#[test]
fn crossing_an_inert_argument_keeps_the_plain_call() {
    let args = returned_call_args(&lower("    val x = 5\n    return pair(b: x, a: next())\n"), "t");
    assert!(
        !has_let_in(&args),
        "a literal or `val` cannot observe the flip: {args:?}"
    );
    let args = returned_call_args(&lower("    return pair(b: 7, a: next())\n"), "t");
    assert!(!has_let_in(&args), "{args:?}");
}

#[test]
fn crossing_pure_reads_keeps_the_plain_call() {
    let args = returned_call_args(
        &lower("    var u = 1\n    var v = 2\n    return pair(b: u, a: v)\n"),
        "t",
    );
    assert!(!has_let_in(&args), "two reads cannot observe each other: {args:?}");
    let args = returned_call_args(&lower("    return w.plus(b: Pt(x: 3, y: 4), a: q)\n"), "t");
    assert!(
        !has_let_in(&args),
        "a literal of pure parts is unchanged (todo 611 frees it): {args:?}"
    );
    assert!(matches!(args[1].kind, HirExprKind::StructInit { .. }));
}

#[test]
fn conflicting_args_are_bound_in_source_order() {
    let args = returned_call_args(&lower("    return pair(b: next(), a: next())\n"), "t");
    let HirExprKind::LetIn { local_idx, body, .. } = &args[0].kind else {
        panic!("slot 0 must run the source-order bindings first: {args:?}");
    };
    // `b` (source 0) is bound; `a` (source 1) is evaluated inline after it.
    assert!(
        matches!(args[1].kind, HirExprKind::Local(i) if i == *local_idx),
        "{args:?}"
    );
    assert!(matches!(body.kind, HirExprKind::Call { .. }), "{args:?}");
}

#[test]
fn a_read_overtaken_by_an_effect_is_bound() {
    let args = returned_call_args(&lower("    var u = 1\n    return pair(b: u, a: next())\n"), "t");
    assert!(
        has_let_in(&args),
        "a `var` read must happen before the later call: {args:?}"
    );
}

#[test]
fn constructor_literal_binds_its_fields_not_itself() {
    let args = returned_call_args(
        &lower("    return w.plus(b: Pt(x: next(), y: 4), a: Pt(x: next(), y: 2))\n"),
        "t",
    );
    // Both literals stay direct arguments: the binding runs inside the first
    // field of slot 0, before that literal allocates.
    let HirExprKind::StructInit { fields: first, .. } = &args[0].kind else {
        panic!("slot 0 must stay a constructor literal: {args:?}");
    };
    assert!(matches!(first[0].kind, HirExprKind::LetIn { .. }), "{args:?}");
    // `b` stays a direct constructor literal (its field is bound), so the
    // unbound-temporary release still frees it.
    let HirExprKind::StructInit { fields, .. } = &args[1].kind else {
        panic!("the literal must stay a direct argument: {args:?}");
    };
    assert!(matches!(fields[0].kind, HirExprKind::Local(_)), "{args:?}");
    assert!(matches!(fields[1].kind, HirExprKind::Integer(4)), "{args:?}");
}

#[test]
fn slot_zero_direct_call_takes_the_bindings_in_its_first_argument() {
    let module = parse_and_lower(&format!(
        "{PRELUDE}fn mk(x: i64) -> Pt:\n    Pt(x: x, y: 1)\n\n\
         fn t(w: W) -> i64:\n    return w.plus(b: Pt(x: next(), y: 4), a: mk(next()))\n"
    ))
    .expect("lower ok");
    let args = returned_call_args(&module, "t");
    // `mk(..)` stays a direct call (a fresh-factory temporary todo 611 frees).
    let HirExprKind::Call { args: inner, .. } = &args[0].kind else {
        panic!("slot 0 must stay a direct call: {args:?}");
    };
    assert!(matches!(inner[0].kind, HirExprKind::LetIn { .. }), "{args:?}");
}
