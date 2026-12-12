//! Todos 1145/1146: shapes the HIR fn-slot checks ACCEPT must also RUN
//! correctly. A named fn with no annotated result written into a typed fn
//! local, and an untyped lambda local answering an array literal, are
//! executed on the interpreter and the Cranelift JIT; the reviewed garbage
//! shapes are E1003 (`assert_type_mismatch`).

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};

fn lower(main: &str) -> Result<mir::MirModule, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, main).unwrap();
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    mir::lower_to_mir(&hir_module).map_err(|e| e.to_string())
}

fn interp_run(src: &str) -> Result<i64, String> {
    simple_compiler::interpreter::clear_module_cache();
    simple_compiler::interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = simple_parser::Parser::new(&source).parse().map_err(|e| e.to_string())?;
    simple_compiler::interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn jit_run(src: &str) -> Result<i64, String> {
    let m = lower(src)?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&m).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

/// Every case on the interpreter AND the Cranelift JIT.
fn check_both(cases: &[(String, i64)]) {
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

fn assert_type_mismatch(src: &str) {
    let err = lower(src).expect_err("the program must not lower");
    assert!(err.contains("E1003") && err.contains("type mismatch"), "unexpected error: {err}");
}

#[test]
fn accepted_fn_slot_shapes_run_on_both_engines() {
    let cases: Vec<(String, i64)> = vec![
        // 1145: unannotated named fn into a typed fn local.
        ("fn mk(x: f64):\n    x * 2.0\n\nfn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    if g(3.0) == 6.0: 1 else: 0\n".to_string(), 1),
        ("fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    if g(3.0) == 6.0: 1 else: 0\n\nfn mk(x: f64):\n    x * 2.0\n".to_string(), 1),
        ("fn mk(x: i64):\n    val b: u8 = 200\n    b\n\nfn main() -> i64:\n    var g: fn(i64) -> i64 = \\x: x + 1\n    g = mk\n    g(3)\n".to_string(), 200),
        ("fn mk(x: f64):\n    [x, x]\n\nfn main() -> i64:\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = mk\n    if g(1.5)[1] == 1.5: 1 else: 0\n".to_string(), 1),
        // 1146: untyped lambda local answering an array literal.
        ("fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0] + g(x)[1]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    if apply(h, 2.5) == 5.0: 1 else: 0\n".to_string(), 1),
        ("fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0] + g(x)[1]\n\nfn main() -> i64:\n    val h = \\x: [x, 1.0]\n    val h2 = h\n    if apply(h2, 2.5) == 3.5: 1 else: 0\n".to_string(), 1),
        ("fn main() -> i64:\n    val h = \\x: [x, x]\n    var g: fn(f64) -> [f64] = \\x: [x]\n    g = h\n    if g(2.5)[1] == 2.5: 1 else: 0\n".to_string(), 1),
        ("fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.5)\n    if h(1.5)[1] == 1.5: 1 else: 0\n".to_string(), 1),
        ("fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h)\n    if h(x: 1.5)[1] == 1.5: 1 else: 0\n".to_string(), 1),
        ("fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0] + g(2.0)[1]\n\nfn main() -> i64:\n    val captured = 1.25\n    val h = \\x: [x, captured]\n    if apply(h) == 3.25: 1 else: 0\n".to_string(), 1),
    ];
    check_both(&cases);
}

#[test]
fn reviewed_garbage_shapes_are_type_errors() {
    const G: &str = "fn main() -> i64:\n    var g: fn(f64) -> f64 = \\x: x + 1.0\n    g = mk\n    0\n";
    for mk in [
        "fn helper(x: f64):\n    \"txt\"\n\nfn mk(x: f64):\n    helper(x)\n",
        "fn mk(x: f64):\n    if x > 1.0:\n        return 7\n    x\n",
        "fn mk(x: f64):\n    if x > 1.0:\n        return nil\n    x\n",
        "fn mk(x: f64):\n    var y = x\n    y = y + 1.0\n",
        "fn mk(x: f64):\n    var i = 0\n    while i < 2:\n        i = i + 1\n",
    ] {
        assert_type_mismatch(&format!("{mk}\n{G}"));
    }
    const APPLY2: &str = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0] + g(x)[1]\n";
    for lambda in ["\\x: [1.0, nil]", "\\x: [1.0, \"a\"]", "\\x: [x, \"a\"]", "\\x: [x / 2, x > 1.0]", "\\x: [x, nil]"] {
        assert_type_mismatch(&format!("{APPLY2}\nfn main() -> i64:\n    val h = {lambda}\n    val r = apply(h, 2.5)\n    0\n"));
    }
    assert_type_mismatch(
        "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0]\n\nfn main() -> i64:\n    val h = \\x: [x, x]\n    val r = apply(h, 2.5)\n    val z = h(\"s\")\n    0\n",
    );
    assert_type_mismatch(
        "fn apply(g: fn(f64) -> [f64]) -> f64:\n    g(2.0)[0]\nfn main() -> i64:\n    val captured = [1.0, \"bad\"]\n    val h = \\x: [x, captured[1]]\n    apply(h)\n",
    );
    assert_type_mismatch(
        "fn apply_any(g: fn(f64) -> any):\n    g(2.0)\nfn apply(g: fn(f64) -> f64) -> f64:\n    g(2.0)\nfn main() -> i64:\n    val h = \\x: [x, \"bad\"][1]\n    apply_any(h)\n    apply(h)\n",
    );
}
