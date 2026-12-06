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
