//! A `()` whose value is discarded lowers to nothing: no `TupleLit` with zero
//! elements (codegen turns that into an `rt_tuple_new(0)` call) may survive in
//! a function whose unit values all go unused. A `()` whose value IS used
//! (a lambda's return, `Ok(())`, a bound local) keeps its `TupleLit`; the
//! runtime answers `rt_tuple_new(0)` with one immortal unit tuple.
//! Bug: doc/08_tracking/bug/unit_match_arm_allocates_tuple_2026-12-09.md.

use super::common::compile_to_mir;
use crate::mir::function::MirModule;
use crate::mir::MirInst;

const SOURCE: &str = "enum Shape:
    Circle(r: i64)
    Square

fn arm_form(s: Shape) -> i64:
    var n = 0
    match s:
        case Shape.Circle(r): n = r
        case _: ()
    n

fn else_form(b: bool) -> i64:
    var n = 0
    if b:
        n = 1
    else:
        ()
    n

fn stmt_form() -> i64:
    ()
    7

fn expr_body_unit() -> ():
    ()

fn call0(f: fn() -> ()):
    f()

fn lambda_form() -> i64:
    call0(\\: ())
    9

fn used_unit() -> Result<(), text>:
    Ok(())

fn nested_arm(s: Shape, t: Shape) -> i64:
    var n = 0
    match s:
        case Shape.Circle(r):
            match t:
                case Shape.Square: n = r
                case _: ()
        case _: n = 2
    n

fn arm_in_if(s: Shape, b: bool) -> i64:
    var n = 0
    if b:
        match s:
            case Shape.Circle(r): n = r
            case _: ()
    n

fn tail_match_unit(s: Shape) -> ():
    match s:
        case Shape.Circle(r): print(\"c\")
        case _: ()

fn merged_value_read(b: bool) -> text:
    val u = if b: () else: ()
    \"{u}\"
";

fn unit_tuples_in(mir: &MirModule, name: &str) -> usize {
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("function {name} not found"));
    f.blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .filter(|i| matches!(i, MirInst::TupleLit { elements, .. } if elements.is_empty()))
        .count()
}

#[test]
fn discarded_unit_in_match_arm_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "arm_form"), 0);
}

#[test]
fn discarded_unit_in_else_branch_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "else_form"), 0);
}

#[test]
fn discarded_unit_statement_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "stmt_form"), 0);
}

#[test]
fn unit_body_of_unit_returning_fn_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "expr_body_unit"), 0);
}

#[test]
fn lambda_returning_unit_keeps_its_value() {
    // The lambda body (lowered inside `lambda_form`) RETURNS its `()`: that
    // value is read, so it stays; `rt_tuple_new(0)` hands back the shared
    // unit tuple instead of allocating (runtime test
    // `unit_tuple_is_shared_immortal_and_untracked`).
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "lambda_form"), 1);
}

#[test]
fn used_unit_value_is_kept() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "used_unit"), 1);
}

#[test]
fn discarded_unit_arm_nested_in_arm_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "nested_arm"), 0);
}

#[test]
fn discarded_unit_arm_nested_in_if_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "arm_in_if"), 0);
}

#[test]
fn discarded_unit_arm_of_tail_match_allocates_nothing() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert_eq!(unit_tuples_in(&mir, "tail_match_unit"), 0);
}

#[test]
fn merged_unit_value_that_is_read_is_kept() {
    let mir = compile_to_mir(SOURCE).expect("lower");
    assert!(unit_tuples_in(&mir, "merged_value_read") >= 1);
}
