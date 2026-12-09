//! Todo 1124: a closure call that leaves the raw-ABI fast path (an open `any`
//! lambda, a closure read out of an untyped array, a typed lambda reached
//! through a mismatched slot) went through the lambda's boxed entry and leaked
//! every `f64` box crossing it: the argument box, the box of a float operand
//! inside the body (`x - k`), and the result box. An open `\x: x - k` local
//! called 1e6 times reached ~118 MB RSS; two closures in an untyped array,
//! 205 MB at 2e6 calls.
//!
//! The call site now frees a box it made for the call when the callee is one
//! of the lambdas this function creates (entry-pointer compare) whose facts
//! (`mir::LambdaBoundaryFacts`) prove the box dies with the call, and MIR
//! frees an operand box right after the `rt_any_*` helper that read it.
//!
//! The escape tests run both engines (interpreter = oracle): a lambda that
//! returns, stores, captures or ignores its argument, or answers a value held
//! elsewhere, must keep it alive. A wrong release reads a recycled box, so
//! the sums below change.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::{rt_heap_live_count_by_kind, HeapObjectType};

/// The heap counters are process-wide; tests in this file run one at a time.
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

fn live_floats() -> i64 {
    rt_heap_live_count_by_kind(HeapObjectType::Float as i64)
}

/// Runs `main` (which must answer 1) and returns the growth of live
/// `HeapFloat` boxes across the run.
fn float_growth(src: &str) -> i64 {
    let jit = jit_compile(src).expect("compile");
    let before = live_floats();
    let ok = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(ok, 1, "wrong value:\n{src}");
    live_floats() - before
}

const OPEN_LOCAL: &str = "fn bench(c: bool) -> f64:
    val k = 0.1
    var f = \\x: x - k
    if c:
        f = \\x: x + k
    var acc = 0.0
    var i = 0
    while i < 2000:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench(true)
    if r > 199.9 and r < 200.1:
        return 1
    0
";

const UNTYPED_ARRAY: &str = "fn bench() -> f64:
    val fs = [\\x: x + 0.5, \\x: x - 0.25]
    var acc = 0.0
    var i = 0
    while i < 2000:
        val f = fs[i % 2]
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    if bench() == 250.0:
        return 1
    0
";

/// An open lambda in a typed `fn(f64) -> f64` slot: the call site boxes the
/// argument itself (`box_for_closure_boundary`) and decodes the result.
const OPEN_INTO_TYPED: &str = "fn bench() -> f64:
    val t = \\x: x * 0.5 + 1.0
    var f: fn(f64) -> f64 = \\x: x + 1.0
    f = t
    var acc = 0.0
    var i = 0
    while i < 2000:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench()
    if r > 1.99 and r < 2.01:
        return 1
    0
";

/// A typed `f64` lambda read back out of an array: the entry decodes the
/// argument and boxes the result.
const TYPED_IN_ARRAY: &str = "fn bench() -> f64:
    val f: fn(f64) -> f64 = \\x: x * 0.5
    val fs = [f, f]
    var acc = 0.0
    var i = 0
    while i < 2000:
        val g = fs[i % 2]
        acc = acc + g(3.0)
        i = i + 1
    acc

fn main() -> i64:
    if bench() == 3000.0:
        return 1
    0
";

/// An `any` parameter compared with an f64 literal (`rt_any_gt` / `rt_any_lt`
/// operand boxes) behind two closures of one array.
const ANY_COMPARE: &str = "fn bench() -> i64:
    val fs = [\\x: x > 1.0, \\x: x < 2.0]
    var n = 0
    var i = 0
    while i < 1200:
        val f = fs[i % 2]
        if f(0.5 + (i % 3)):
            n = n + 1
        i = i + 1
    n

fn main() -> i64:
    if bench() == 800:
        return 1
    0
";

#[test]
fn open_lambda_local_call_frees_its_float_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Base: three HeapFloats per call (argument, `k` operand, result) = ~6000.
    let grown = float_growth(OPEN_LOCAL);
    assert!(
        grown < 100,
        "2000 calls of an open f64 lambda local left {grown} live HeapFloat boxes"
    );
}

#[test]
fn untyped_array_closure_call_frees_its_float_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(UNTYPED_ARRAY);
    assert!(
        grown < 100,
        "2000 calls of closures held in an untyped array left {grown} live HeapFloat boxes"
    );
}

#[test]
fn open_lambda_in_typed_slot_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(OPEN_INTO_TYPED);
    assert!(
        grown < 100,
        "2000 calls of an open lambda through fn(f64) -> f64 left {grown} live HeapFloat boxes"
    );
}

#[test]
fn typed_lambda_through_array_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(TYPED_IN_ARRAY);
    assert!(
        grown < 100,
        "2000 boxed-door calls of a typed f64 lambda left {grown} live HeapFloat boxes"
    );
}

#[test]
fn any_operand_box_is_freed_after_the_helper() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(ANY_COMPARE);
    assert!(
        grown < 100,
        "1200 `any` comparisons against f64 literals left {grown} live HeapFloat boxes"
    );
}

#[test]
fn released_shapes_match_interpreter() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    check_both(&[
        ("open local", OPEN_LOCAL, 1),
        ("untyped array", UNTYPED_ARRAY, 1),
        ("open into typed slot", OPEN_INTO_TYPED, 1),
        ("typed lambda in array", TYPED_IN_ARRAY, 1),
        ("any compare", ANY_COMPARE, 1),
    ]);
}

/// Each case keeps the callee behind an untyped array (or a conditional
/// reassignment), so the call takes the boxed door and the release guard,
/// never the inliner; and each array pairs a lambda that keeps (or answers)
/// a box it was handed or holds with one that consumes it, so the guard must
/// free for one callee and not the other. A wrong release recycles the box
/// into a later `rt_value_float`, which changes the sums.
#[test]
fn escaping_float_arguments_and_results_keep_their_values() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Returned: the result IS the argument box.
    let returned = "fn main() -> i64:
    val fs = [\\x: x, \\x: x + 0.5]
    var acc = 0.0
    var i = 0
    while i < 1000:
        val f = fs[i % 2]
        acc = f(acc + 0.25)
        i = i + 1
    if acc == 500.0:
        return 1
    0
";
    // Stored into an array the caller keeps.
    let stored_in_array = "fn main() -> i64:
    val fs = [\\x: [x], \\x: [x * 1.0]]
    var held = []
    var i = 0
    while i < 100:
        val f = fs[i % 2]
        held.push(f(0.5 + i))
        i = i + 1
    var acc = 0.0
    for a in held:
        acc = acc + a[0]
    if acc == 5000.0:
        return 1
    0
";
    // Stored as a dict value (a typed struct field would hold the raw
    // double, not the box).
    let stored_in_dict = "fn main() -> i64:
    val fs = [\\x: {\"v\": x}, \\x: {\"v\": x * 1.0}]
    var held = []
    var i = 0
    while i < 100:
        val f = fs[i % 2]
        held.push(f(0.25 + i))
        i = i + 1
    var acc = 0.0
    for d in held:
        acc = acc + d[\"v\"]
    if acc == 4975.0:
        return 1
    0
";
    // Captured by the closure it returns.
    let captured = "fn main() -> i64:
    val fs = [\\x: \\y: x + y, \\x: \\y: x * y]
    var gs = []
    var i = 0
    while i < 100:
        val f = fs[i % 2]
        gs.push(f(0.5 + i))
        i = i + 1
    var acc = 0.0
    for g in gs:
        acc = acc + g(1.0)
    if acc == 5050.0:
        return 1
    0
";
    // The argument is a box an untyped array holds (passed as is, no
    // `BoxFloat`), and `\x: x` answers that same box: the `UnboxFloat` of the
    // result must not free it, or `kept` reads a recycled box.
    let held_elsewhere = "fn main() -> i64:
    val fs = [\\x: x, \\x: x + 0.5]
    var hs = []
    var i = 0
    while i < 50:
        val g = fs[1]
        hs.push(g(0.25 + i))
        i = i + 1
    var acc = 0.0
    i = 0
    while i < 50:
        val f = fs[i % 2]
        val r: f64 = f(hs[i])
        acc = acc + r
        i = i + 1
    var kept = 0.0
    for h in hs:
        kept = kept + h
    if acc == 1275.0 and kept == 1262.5:
        return 1
    0
";
    // An i64 argument converted to f64 at a typed slot (#15702).
    let int_argument = "fn run(c: bool) -> i64:
    val t = \\x: x + 0.5
    var f: fn(f64) -> f64 = \\x: x - 1.0
    if c:
        f = t
    var acc = 0.0
    var i = 0
    while i < 1000:
        acc = acc + f(3)
        i = i + 1
    if acc == 3500.0:
        return 1
    0

fn main() -> i64:
    run(true)
";
    // The other operand is an `any` integer (`x + 0`, `x * 1`): the
    // helper must answer a fresh box, never the consumed argument box.
    let any_int_partner = "fn main() -> i64:
    val zs = [0, \"pad\"]
    val z = zs[0]
    val one = zs[0] + 1
    val fs = [\\x: x + z, \\x: x * one]
    var held = []
    var i = 0
    while i < 200:
        val f = fs[i % 2]
        held.push(f(0.5 + i))
        i = i + 1
    var acc = 0.0
    for h in held:
        acc = acc + h
    if acc == 20000.0:
        return 1
    0
";
    // The runtime calls one closure (`arr.map`), then the caller calls both.
    let mapped = "fn main() -> i64:
    val fs = [\\x: x * 2.0 - 0.5, \\x: x]
    val ys = [0.25, 1.5, 4.0].map(fs[0])
    val g = fs[0]
    val h = fs[1]
    val r = ys[0] + ys[1] + ys[2] + g(0.25) + h(0.75)
    if r == 10.75:
        return 1
    0
";
    check_both(&[
        ("returned", returned, 1),
        ("stored in array", stored_in_array, 1),
        ("stored in dict", stored_in_dict, 1),
        ("captured", captured, 1),
        ("held elsewhere", held_elsewhere, 1),
        ("i64 argument", int_argument, 1),
        ("any int partner", any_int_partner, 1),
        ("mapped", mapped, 1),
    ]);
}
