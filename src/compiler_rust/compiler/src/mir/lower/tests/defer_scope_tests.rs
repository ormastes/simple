//! Every block is a `defer` scope (`lowering_core.rs` `close_defer_scope`),
//! as in the interpreter: a loop body's or an `if`/`else` branch's defers run
//! where that block ends, and `break`/`continue` leave only the loop body's
//! scopes. The runtime order is pinned by
//! test/01_unit/compiler_core/interpreter/jit_defer_loop_scope_spec.spl; these
//! pin the emitted call sites. Each deferred call must be emitted on each exit
//! of its own block and nowhere else.

use crate::hir;
use crate::mir::lower::lower_to_mir_jit;
use crate::mir::{CallTarget, MirInst};
use simple_parser::Parser;

const PRELUDE: &str = "fn a():
    pass

fn b():
    pass

";

fn calls_in_f(body: &str, callee: &str) -> usize {
    let source = format!("{PRELUDE}{body}");
    let mut parser = Parser::new(&source);
    let ast = parser.parse().expect("parse failed");
    let hir_module = hir::lower(&ast).expect("hir lower failed");
    let mir = lower_to_mir_jit(&hir_module).expect("source must lower to MIR");
    let f = mir
        .functions
        .iter()
        .find(|f| f.name == "f")
        .expect("function f not found");
    f.blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i, MirInst::Call { target, .. } if target == &CallTarget::from_name(callee)))
        .count()
}

/// A `continue` leaves the iteration, not the function: the function's own
/// defer is emitted once, at its exit.
#[test]
fn continue_does_not_emit_the_function_defer() {
    let src = "fn f(k: i64) -> i64:\n    defer a()\n    var i = 0\n    while i < k:\n        i = i + 1\n        if i == 2:\n            continue\n    i\n";
    assert_eq!(calls_in_f(src, "a"), 1);
}

/// A loop-body defer is emitted at the body's end only, not again at a
/// later `return` or at the function's exit.
#[test]
fn loop_body_defer_stays_in_the_body() {
    let src = "fn f(k: i64) -> i64:\n    var n = 0\n    for i in 0..k:\n        defer a()\n        n = n + 1\n    if n > 3:\n        return 0\n    n\n";
    assert_eq!(calls_in_f(src, "a"), 1);
}

/// A loop-body defer is emitted at the body's end and on its `break` edge;
/// the function's own defer is not emitted on the `break` edge.
#[test]
fn break_emits_the_body_defer() {
    let src = "fn f(s: text) -> i64:\n    defer b()\n    var n = 0\n    for c in s.chars():\n        defer a()\n        if c == \"y\":\n            break\n        n = n + 1\n    n\n";
    assert_eq!(calls_in_f(src, "a"), 2);
    assert_eq!(calls_in_f(src, "b"), 1);
}

/// An inner `break` leaves the inner body only: the outer body's defer is
/// emitted once, at the outer body's end.
#[test]
fn inner_break_leaves_the_outer_body_defer() {
    let src = "fn f(k: i64) -> i64:\n    var n = 0\n    for i in 0..k:\n        defer a()\n        for j in 0..k:\n            defer b()\n            if j == 1:\n                break\n            n = n + 1\n    n\n";
    assert_eq!(calls_in_f(src, "a"), 1);
    assert_eq!(calls_in_f(src, "b"), 2);
}

/// Each branch's defer is emitted in that branch only.
#[test]
fn if_branch_defer_stays_in_its_branch() {
    let src = "fn f(x: bool) -> i64:\n    if x:\n        defer a()\n    else:\n        defer b()\n    if x:\n        return 1\n    0\n";
    assert_eq!(calls_in_f(src, "a"), 1);
    assert_eq!(calls_in_f(src, "b"), 1);
}

/// A `?` inside a deferred block must pop the currently-running defer before
/// lowering it so the exit path never re-enters the same defer (which caused a
/// stack overflow), while still emitting earlier defers once.
#[test]
fn question_mark_in_defer_does_not_overflow_and_runs_earlier_defer_once() {
    let src = "fn bad(i: i64) -> Result<i64, text>:\n    if i == 1:\n        return Err(\"e\")\n    Ok(i)\n\nfn f(i: i64) -> Result<i64, text>:\n    defer a()\n    defer:\n        b()\n        val z = bad(i)?\n    Ok(5)\n";
    // `b` runs only once (the defer is never re-entered on `?` exit).
    assert_eq!(calls_in_f(src, "b"), 1);
    // `a` runs on the `?` early-return edge and on the normal fallthrough edge.
    assert_eq!(calls_in_f(src, "a"), 2);
}

/// An unconditional `return` inside a deferred block emits earlier defers on
/// its return edge and must NOT emit them a second time into the unreachable
/// fallthrough block.
#[test]
fn unconditional_return_in_defer_emits_earlier_defer_once() {
    let src = "fn f() -> i64:\n    defer a()\n    defer:\n        b()\n        return 42\n    0\n";
    assert_eq!(calls_in_f(src, "b"), 1);
    assert_eq!(calls_in_f(src, "a"), 1);
}

/// Conditional early return restores the outer defer stack so fallthrough code
/// still runs all enclosing defers.
#[test]
fn conditional_early_return_preserves_outer_defers_on_fallthrough() {
    let src = "fn f(c: bool) -> i64:\n    defer a()\n    defer b()\n    if c:\n        return 1\n    2\n";
    assert_eq!(calls_in_f(src, "a"), 2);
    assert_eq!(calls_in_f(src, "b"), 2);
}

/// A nested `defer` registered inside a deferred block runs before earlier
/// outer defers on both the `?` exit edge and normal fallthrough.
#[test]
fn nested_defer_inside_defer_runs_before_earlier_outer_defer() {
    let src = "fn bad(i: i64) -> Result<i64, text>:\n    if i == 1:\n        return Err(\"e\")\n    Ok(i)\n\nfn f(i: i64) -> Result<i64, text>:\n    defer a()\n    defer:\n        defer b()\n        val z = bad(i)?\n    Ok(5)\n";
    assert_eq!(calls_in_f(src, "b"), 2);
    assert_eq!(calls_in_f(src, "a"), 2);
}
