//! BDD matcher operands must cross into `rt_bdd_expect_*_rv` as tagged
//! RuntimeValues. A raw scalar compared against a tagged `any` value made
//! equal values fail under the JIT ("Expected nil to equal 0").
//! Bug: doc/08_tracking/bug/seed_jit_spec_files_never_jit_2026-11-04.md

use super::common::compile_to_mir;
use crate::mir::{CallTarget, MirInst};

#[test]
fn expect_eq_boxes_typed_int_operands() {
    let mir = compile_to_mir("fn check(n: i64):\n    expect(n).to_equal(0)\n").expect("fixture lowers");
    let f = mir.functions.iter().find(|f| f.name == "check").expect("check fn");
    let insts: Vec<_> = f.blocks.iter().flat_map(|b| b.instructions.iter()).collect();
    let boxed: std::collections::HashSet<_> = insts
        .iter()
        .filter_map(|i| match i {
            MirInst::BoxInt { dest, .. } => Some(*dest),
            _ => None,
        })
        .collect();
    let args = insts
        .iter()
        .find_map(|i| match i {
            MirInst::Call { target, args, .. } if target == &CallTarget::from_name("rt_bdd_expect_eq_rv") => {
                Some(args.clone())
            }
            _ => None,
        })
        .expect("rt_bdd_expect_eq_rv call");
    assert_eq!(args.len(), 2);
    for a in &args {
        assert!(boxed.contains(a), "operand {a:?} reached rt_bdd_expect_eq_rv raw");
    }
}

/// `expect(p.?).to_equal(true)` asks about presence, as the interpreter's
/// `eval_assertion_operand` does; value-position `.?` would pass the payload.
#[test]
fn expect_eq_exists_check_operand_is_presence_bool() {
    let mir = compile_to_mir("fn check(p: i64?):\n    expect(p.?).to_equal(true)\n").expect("fixture lowers");
    let f = mir.functions.iter().find(|f| f.name == "check").expect("check fn");
    let has_present = f.blocks.iter().flat_map(|b| b.instructions.iter()).any(|i| {
        matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name("rt_is_present"))
    });
    assert!(has_present, "expect(p.?) must lower to the rt_is_present predicate");
}

fn calls_in(mir: &crate::mir::function::MirModule, func: &str) -> Vec<String> {
    let f = mir.functions.iter().find(|f| f.name == func).expect("fn");
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter_map(|i| match i {
            MirInst::Call { target, .. } => Some(target.name().to_string()),
            _ => None,
        })
        .collect()
}

/// `to_be_none` / `to_be_some` ask whether an Optional is present. They must
/// not lower to an equality against nil (`rt_bdd_expect_eq_rv(p, nil)`): in
/// compiled code `None == nil` is false.
/// Bug: doc/08_tracking/bug/seed_to_be_none_lowered_to_nil_compare_2026-12-09.md
#[test]
fn expect_to_be_none_and_some_are_presence_checks_not_nil_compares() {
    for matcher in ["to_be_none()", "to_be_none", "to_be_some()", "to_be_some"] {
        let src = format!("fn check(p: i64?):\n    expect(p).{matcher}\n");
        let mir = compile_to_mir(&src).unwrap_or_else(|e| panic!("{matcher}: fixture lowers: {e:?}"));
        let calls = calls_in(&mir, "check");
        assert!(
            !calls.iter().any(|c| c == "rt_bdd_expect_eq_rv"),
            "{matcher}: lowered to an equality (nil compare): {calls:?}"
        );
        assert!(
            calls.iter().any(|c| c == "rt_bdd_expect_truthy_rv"),
            "{matcher}: expected a truthiness assertion over the presence test: {calls:?}"
        );
    }
}

/// A non-Optional subject asks the same presence question; it must not trip
/// the Option-receiver shape check (SPL-PAT-001), which dropped the whole
/// module to the interpreter.
#[test]
fn expect_presence_matchers_accept_non_optional_subjects() {
    for (param, matcher) in [("p: i64", "to_be_some()"), ("p: text", "to_be_none()"), ("p: [i64]", "to_be_some()")] {
        let src = format!("fn check({param}):\n    expect(p).{matcher}\n");
        let mir = compile_to_mir(&src).unwrap_or_else(|e| panic!("{param} {matcher}: fixture lowers: {e:?}"));
        assert!(calls_in(&mir, "check").iter().any(|c| c == "rt_bdd_expect_truthy_rv"), "{param} {matcher}");
    }
}

/// `to_be_nil` stays the raw-nil matcher.
#[test]
fn expect_to_be_nil_keeps_nil_compare() {
    let mir = compile_to_mir("fn check(p: i64?):\n    expect(p).to_be_nil\n").expect("fixture lowers");
    assert!(calls_in(&mir, "check").iter().any(|c| c == "rt_bdd_expect_eq_rv"));
}
