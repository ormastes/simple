//! Nested tuple patterns (`val ((x, a), b) = ...`, `for ((a, b), c) in ...`)
//! bind every leaf on every seed engine. HIR lowering only bound top-level
//! identifier elements, so a nested leaf failed with "Unknown variable".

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
fn nested_tuple_destructuring_on_both_engines() {
    check_both(&[
        ("fn main() -> i64:\n    val ((x, a), b) = ((1, 2), 3)\n    x * 100 + a * 10 + b\n", 123),
        ("fn main() -> i64:\n    var ((x, a), b) = ((1, 2), 3)\n    x = x + 4\n    x * 100 + a * 10 + b\n", 523),
        ("fn main() -> i64:\n    val (p, (q, r)) = (1, (2, 3))\n    p * 100 + q * 10 + r\n", 123),
        ("fn main() -> i64:\n    val t = ((4, 5), (6, 7))\n    val ((a, b), (c, d)) = t\n    a * 1000 + b * 100 + c * 10 + d\n", 4567),
    ]);
}

#[test]
fn nested_tuple_destructuring_in_for_loop_on_both_engines() {
    check_both(&[(
        "fn main() -> i64:\n    var s = 0\n    for ((a, b), c) in [((1, 2), 3), ((4, 5), 6)]:\n        s = s + a * 100 + b * 10 + c\n    s\n",
        579,
    ),
    // the loop's nested names stay scoped to the loop
    (
        "fn main() -> i64:\n    val a = 1000\n    var s = 0\n    for ((a, b), c) in [((1, 2), 3)]:\n        s = s + a + b + c\n    s + a\n",
        1006,
    )]);
}

#[test]
fn nested_destructuring_shapes_and_loop_control_on_both_engines() {
    check_both(&[
        ("fn main() -> i64:\n    val ([x, y], z) = ([1, 2], 3)\n    x * 100 + y * 10 + z\n", 123),
        ("fn main() -> i64:\n    val [(a, b), (c, d)] = [(1, 2), (3, 4)]\n    a * 1000 + b * 100 + c * 10 + d\n", 1234),
        ("fn main() -> i64:\n    val (((a, b), c), d) = (((1, 2), 3), 4)\n    a * 1000 + b * 100 + c * 10 + d\n", 1234),
        ("fn main() -> i64:\n    val ((a, b), (c, d), e) = ((1, 2), (3, 4), 5)\n    a * 10000 + b * 1000 + c * 100 + d * 10 + e\n", 12345),
        ("fn main() -> i64:\n    val ((_, a), _) = ((1, 2), 3)\n    a\n", 2),
        // element type unknown at the binding site
        ("fn mk():\n    ((1, 2), 3)\n\nfn main() -> i64:\n    val ((x, a), b) = mk()\n    x * 100 + a * 10 + b\n", 123),
        // continue / break with nested bindings
        (
            "fn main() -> i64:\n    var s = 0\n    for ((a, b), c) in [((1, 2), 3), ((4, 5), 6), ((7, 8), 9), ((1, 1), 1)]:\n        if a == 4:\n            continue\n        if a == 7:\n            break\n        s = s + a * 100 + b * 10 + c\n    s\n",
            123,
        ),
        // a name bound twice by one pattern is restored to the outer binding
        (
            "fn main() -> i64:\n    val a = 1000\n    var s = 0\n    for ((a, b), a) in [((1, 2), 3)]:\n        s = s + a\n    s + a\n",
            1003,
        ),
        // nested loops each use their own nested temps
        (
            "fn main() -> i64:\n    var s = 0\n    for ((a, b), c) in [((1, 2), 3)]:\n        for ((d, e), f) in [((4, 5), 6)]:\n            s = s + a + b + c + d + e + f\n        s = s + a + b + c\n    s\n",
            27,
        ),
    ]);
}

#[test]
fn tuple_slice_destructuring_on_both_engines() {
    check_both(&[
        (
            "fn main() -> i64:\n    val t = (10, 20, 30, 40)\n    val (a, b, c) = t[0:3]\n    a * 100 + b * 10 + c\n",
            1230,
        ),
        (
            "fn main() -> i64:\n    val t = (1, \"hi\", 4, 9)\n    val (s, n) = t[1:3]\n    if s == \"hi\" and n == 4:\n        return 1\n    0\n",
            1,
        ),
        (
            "fn main() -> i64:\n    val t = (2, 4, 6, 8, 10)\n    val (a, b, c) = t[0:5:2]\n    a * 100 + b * 10 + c\n",
            270,
        ),
        (
            "fn main() -> i64:\n    val t = (10, 20, 30, 40)\n    val start = 1\n    val stop = 4\n    val (a, b, c) = t[start:stop]\n    a + b + c\n",
            90,
        ),
    ]);
}
