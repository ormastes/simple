//! Regression tests for `match_arm_rebound_pattern_binding_copies_back_2026-12-05`.
//!
//! Redeclaring or mutating a pattern-bound variable inside a value-position
//! `match` arm (or `if val` branch) must never copy the pattern binding back
//! into a same-named outer variable via `copy_back_block_writes`.

use simple_compiler::interpreter::{clear_interpreter_state, clear_module_cache, evaluate_module};
use simple_parser::Parser;

fn eval(source: &str) -> i32 {
    clear_module_cache();
    clear_interpreter_state();
    let module = Parser::new(source).parse().expect("parse");
    evaluate_module(&module.items).expect("eval")
}

const MY_OPT: &str = "enum MyOpt:
    Some(i64)
    None
";

#[test]
fn rebound_pattern_binding_in_match_expr_does_not_copy_back_to_outer_var() {
    let source = format!(
        "{MY_OPT}
fn main() -> i64:
    var v = 0
    val r = match MyOpt.Some(5):
        case MyOpt.Some(v):
            val v = v + 1
            v
        case MyOpt.None:
            0
    r * 100 + v
"
    );
    assert_eq!(eval(&source), 600);
}

#[test]
fn mutated_pattern_binding_in_match_expr_does_not_copy_back_to_outer_var() {
    let source = format!(
        "{MY_OPT}
fn main() -> i64:
    var v = 10
    val r = match MyOpt.Some(5):
        case MyOpt.Some(v):
            v = v + 2
            v
        case MyOpt.None:
            0
    r * 100 + v
"
    );
    assert_eq!(eval(&source), 710);
}

#[test]
fn other_outer_var_written_in_match_expr_still_copies_back() {
    let source = format!(
        "{MY_OPT}
fn main() -> i64:
    var v = 10
    var out = 0
    val r = match MyOpt.Some(5):
        case MyOpt.Some(v):
            val v = v + 1
            out = v + 10
            v
        case MyOpt.None:
            0
    r * 10000 + out * 100 + v
"
    );
    assert_eq!(eval(&source), 61610);
}

#[test]
fn rebound_pattern_binding_in_if_val_expr_does_not_copy_back() {
    let source = format!(
        "{MY_OPT}
fn main() -> i64:
    var v = 10
    val r = if val MyOpt.Some(v) = MyOpt.Some(5):
        val v = v + 1
        v
    else:
        0
    r * 100 + v
"
    );
    assert_eq!(eval(&source), 610);
}
