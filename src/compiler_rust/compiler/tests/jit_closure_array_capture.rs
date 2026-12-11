//! Todo 1139: closures capture enclosing locals BY VALUE. The interpreter
//! snapshots a captured array when the closure is built and starts every call
//! from that snapshot; the seed JIT seated the array HANDLE, so a `push` in
//! the body reached the parent (`var a = [1]; val f = \: a.push(2)`, three
//! calls, `a.len()` was 4 under the JIT and 1 under the interpreter) and a
//! parent write after the closure was built reached the closure.
//!
//! Todo 1144: a literal mixing integers and floats (`[1, 2.5, 4, 0.5]`) was
//! typed by its first element, so the JIT stored the floats as boxed handles
//! in an `[i64]`: `a[1]` read a heap address and `filter(\x: x > 2)` kept 3.
//!
//! Every case runs both engines; the interpreter is the oracle.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

static SERIAL: Mutex<()> = Mutex::new(());

fn jit_compile(src: &str) -> Result<JitCompiler, String> {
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
    Ok(jit)
}

fn jit_run(src: &str) -> Result<i64, String> {
    let jit = jit_compile(src)?;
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

fn check_both(cases: &[(&str, &str, i64)]) {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut failures = Vec::new();
    for (label, src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] {label}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {label}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn body_push_on_captured_array_does_not_reach_the_parent() {
    check_both(&[(
        "push x3 then parent len",
        "fn main() -> i64:\n    var a = [1]\n    val f = \\: a.push(2)\n    f()\n    f()\n    f()\n    a.len()\n",
        1,
    )]);
}

#[test]
fn every_call_starts_from_the_snapshot() {
    check_both(&[(
        "third call sees one push",
        "fn main() -> i64:\n    var a = [1]\n    val f = \\: a.push(2).len()\n    f()\n    f()\n    f() * 10 + a.len()\n",
        21,
    )]);
}

#[test]
fn parent_writes_after_creation_do_not_reach_the_closure() {
    check_both(&[
        (
            "index store after capture",
            "fn main() -> i64:\n    var a = [1, 2]\n    val f = \\: a[0]\n    a[0] = 9\n    f()\n",
            1,
        ),
        (
            "push after capture",
            "fn main() -> i64:\n    var a = [1, 2]\n    val g = \\: a.len()\n    a.push(3)\n    g()\n",
            2,
        ),
        (
            "closures built in a loop each keep their snapshot",
            "fn main() -> i64:\n    var a = [0]\n    var fs = []\n    for i in 0..3:\n        a.push(i)\n        fs.push(\\: a.len())\n    var total = 0\n    for f in fs:\n        total = total * 10 + f()\n    total\n",
            234,
        ),
        (
            "write between creation and call in a loop",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    var i = 0\n    while i < 3:\n        val f = \\: a.len()\n        a.push(i)\n        total = total * 10 + f()\n        i = i + 1\n    total\n",
            123,
        ),
        (
            "write after the last call of a loop-scoped closure",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    var i = 0\n    while i < 3:\n        val f = \\: a.len()\n        total = total * 10 + f()\n        a.push(i)\n        i = i + 1\n    total\n",
            123,
        ),
        (
            "closure called in a loop after its creation",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    val f = \\: a.len()\n    for j in 0..3:\n        total = total * 10 + f()\n        a.push(j)\n    total\n",
            111,
        ),
    ]);
}

#[test]
fn read_only_and_pre_creation_uses_still_see_the_value() {
    check_both(&[
        (
            "built before capture, read in body",
            "fn main() -> i64:\n    var a = [1]\n    a.push(5)\n    val f = \\x: a.contains(x)\n    if f(5): a.len() else: 0\n",
            2,
        ),
        (
            "filter over a captured lookup",
            "fn main() -> i64:\n    val keep = [2, 4]\n    val xs = [1, 2, 3, 4]\n    xs.filter(\\x: keep.contains(x)).len()\n",
            2,
        ),
    ]);
}

#[test]
fn mixed_int_float_literal_is_a_float_array() {
    check_both(&[
        (
            "a[1] is 2.5",
            "fn main() -> i64:\n    val a = [1, 2.5, 4, 0.5]\n    if a[1] == 2.5: 1 else: 0\n",
            1,
        ),
        (
            "filter x > 2 keeps 2",
            "fn main() -> i64:\n    val a = [1, 2.5, 4, 0.5]\n    a.filter(\\x: x > 2).len()\n",
            2,
        ),
        (
            "float first, int later",
            "fn main() -> i64:\n    val a = [0.5, 3]\n    if a[0] + a[1] > 3.4: 1 else: 0\n",
            1,
        ),
    ]);
}
