//! A function with no return-type annotation returns its tail value (or the
//! value of `return x`) on every seed engine (todo 1131).
//!
//! The interpreter's scalar fast path (`interpreter_call/core/fast_fn.rs`)
//! classified a missing annotation as a unit return and threw the value away,
//! so `fn h(x: i64): x - 12` gave nil under `--mode=interpreter` while the JIT
//! gave -5. Fixed by `FastRet::Undeclared` (917c8cc2682). A body that really
//! yields no value must still return unit.

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn jit_run(src: &str) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

fn interp_run(src: &str) -> Result<i64, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = Parser::new(&source).parse().map_err(|e| e.to_string())?;
    interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn check_both(cases: &[(&str, i64)]) {
    let mut failures = Vec::new();
    for (src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] {src:?}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {src:?}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn unannotated_fn_returns_its_value_on_both_engines() {
    let cases: Vec<(&str, i64)> = vec![
        // implicit int tail (the todo 1131 repro: h(7) == -5, h(7) + 1 == -4)
        ("fn h(x: i64):\n    x - 12\n\nfn main() -> i64:\n    h(7)\n", -5),
        ("fn h(x: i64):\n    x - 12\n\nfn main() -> i64:\n    val q = h(7)\n    q + 1\n", -4),
        ("fn h(x: i64):\n    x\n\nfn main() -> i64:\n    h(7)\n", 7),
        ("fn h(x: i64):\n    5\n\nfn main() -> i64:\n    h(7)\n", 5),
        // a pure-i64 caller loops over an unannotated helper
        ("fn h(x: i64):\n    x + 1\n\nfn sum(n: i64) -> i64:\n    var s = 0\n    var i = 0\n    while i < n:\n        s = s + h(i)\n        i = i + 1\n    s\n\nfn main() -> i64:\n    sum(4)\n", 10),
        // explicit return
        ("fn h(x: i64):\n    return x + 12\n\nfn main() -> i64:\n    h(7)\n", 19),
        // early return inside if, tail value otherwise
        ("fn h(x: i64):\n    if x > 3:\n        return 100\n    x\n\nfn main() -> i64:\n    h(7) + h(2)\n", 102),
        // if/else tail
        ("fn h(x: i64):\n    if x > 3:\n        1\n    else:\n        2\n\nfn main() -> i64:\n    h(7) * 10 + h(2)\n", 12),
        // locals then tail
        ("fn h(x: i64):\n    var y = x\n    y = y * 3\n    y\n\nfn main() -> i64:\n    h(7)\n", 21),
        // bool tail
        ("fn h(x: i64):\n    x > 3\n\nfn main() -> i64:\n    if h(7):\n        1\n    else:\n        0\n", 1),
        // implicit text tail
        ("fn h(s: text):\n    s + \"cd\"\n\nfn main() -> i64:\n    h(\"ab\").len()\n", 4),
        // implicit f64 tail
        ("fn h(x: f64):\n    x * 2.0\n\nfn main() -> i64:\n    (h(1.25) * 4.0) as i64\n", 10),
        // a unit-bodied unannotated fn still runs for its effect and the caller continues
        ("fn u(x: i64):\n    var y = x\n    y = y + 1\n\nfn main() -> i64:\n    u(3)\n    7\n", 7),
        ("fn u(x: i64):\n    var y = 0\n    while y < x:\n        y = y + 1\n\nfn main() -> i64:\n    u(3)\n    8\n", 8),
    ];
    check_both(&cases);
}

/// An untyped parameter is interpreter-only: the JIT requires parameter
/// annotations ("Parameter 'x' in function 'h' requires explicit type
/// annotation"), so there is no JIT value to compare against.
#[test]
fn unannotated_fn_with_untyped_param_returns_its_value_in_interpreter() {
    assert_eq!(interp_run("fn h(x):\n    x + 12\n\nfn main() -> i64:\n    h(7)\n"), Ok(19));
    assert_eq!(
        interp_run("fn h(x):\n    if x > 3:\n        return x\n    0\n\nfn main() -> i64:\n    h(7) + h(1)\n"),
        Ok(7)
    );
}

/// A body that yields no value returns nil (unit) in the interpreter - the
/// fix must not widen a unit body into a value-returning one.
#[test]
fn unannotated_unit_body_still_returns_unit_in_interpreter() {
    let cases = [
        "fn u(x: i64):\n    var y = x\n    y = y + 1\n\nfn main() -> i64:\n    val r = u(3)\n    if r == nil:\n        1\n    else:\n        0\n",
        "fn u(x: i64):\n    var y = 0\n    while y < x:\n        y = y + 1\n\nfn main() -> i64:\n    val r = u(3)\n    if r == nil:\n        1\n    else:\n        0\n",
        "fn u(x: i64):\n    if x > 100:\n        return\n    var y = x\n\nfn main() -> i64:\n    val r = u(3)\n    if r == nil:\n        1\n    else:\n        0\n",
        // a bare `return` taken
        "fn u(x: i64):\n    if x > 1:\n        return\n    var y = x\n\nfn main() -> i64:\n    val r = u(3)\n    if r == nil:\n        1\n    else:\n        0\n",
        // tail `if` with no else whose condition is false yields no value
        "fn u(x: i64):\n    var y = x\n    if x > 100:\n        y = 1\n\nfn main() -> i64:\n    val r = u(3)\n    if r == nil:\n        1\n    else:\n        0\n",
    ];
    for src in cases {
        assert_eq!(interp_run(src), Ok(1), "{src:?}");
    }
}
