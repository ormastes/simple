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

#[test]
fn continue_in_match_initializer_skips_the_binding_and_keeps_writes() {
    let source = "
fn main() -> i64:
    var score = 0
    for i in [1, 2, 3]:
        val value = match i:
            case 2:
                score = score + 10
                continue
            case _: i
        score = score + 1
    score
";
    assert_eq!(eval(source), 12);
}

#[test]
fn break_in_match_initializer_exits_only_the_inner_loop() {
    let source = "
fn main() -> i64:
    var score = 0
    for outer in [1, 2]:
        for i in [1, 2, 3]:
            val value = match i:
                case 2:
                    break
                case _: i
            score = score + 1
    score
";
    assert_eq!(eval(source), 2);
}

#[test]
fn nested_match_tail_keeps_loop_control_and_regular_values() {
    let source = "
fn main() -> i64:
    var score = 0
    var i = 0
    while i < 5:
        i = i + 1
        val value = match i:
            case 2:
                if i == 2:
                    continue
                else:
                    9
            case 4:
                match i:
                    case 4: break
                    case _: 9
            case _: i
        score = score + value
    score
";
    assert_eq!(eval(source), 4);
}

#[test]
fn match_jumps_keep_the_outer_loop_label() {
    let source = "
fn main() -> i64:
    var score = 0
    'group: for i in [1, 2, 3, 4]:
        for j in [1, 2]:
            val value = match i:
                case 2: continue 'group
                case 3: break 'group
                case _: j
            score = score + value
        score = score + 10
    score
";
    assert_eq!(eval(source), 13);
}

#[test]
fn if_initializer_does_not_consume_continue() {
    let source = "
fn main() -> i64:
    var score = 0
    for i in [1, 2, 3]:
        val value = if i == 2:
            continue
        else:
            i
        score = score + 1
    score
";
    assert_eq!(eval(source), 2);
}

#[test]
fn nested_initializer_commits_outer_arm_writes_before_continue() {
    let source = "
fn main() -> i64:
    var score = 0
    for i in [1, 2, 3]:
        val answer = match i:
            case 2:
                score = score + 10
                val inner = match i:
                    case 2: continue
                    case _: 0
                inner
            case _: i
        score = score + answer
    score
";
    assert_eq!(eval(source), 14);
}

#[test]
fn initializer_jump_cannot_terminate_a_callers_loop() {
    // The interpreter permits a bare jump in a unit function. As with a
    // statement-position jump it must stop at that function's boundary.
    let source = "
fn helper(i: i64):
    val value = match i:
        case 1: break
        case _: continue

fn main() -> i64:
    var score = 0
    for i in [1, 2]:
        helper(i)
        score = score + 1
    score
";
    assert_eq!(eval(source), 2);
}
