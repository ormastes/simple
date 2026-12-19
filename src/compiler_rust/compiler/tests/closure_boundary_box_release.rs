//! Todo 1124: a closure call that leaves the raw-ABI fast path (an open `any`
//! lambda, a closure read out of an untyped array, a typed lambda reached
//! through a mismatched slot) went through the lambda's boxed entry and leaked
//! every `f64` box crossing it: the argument box, the box of a float operand
//! inside the body (`x - k`), and the result box. An open `\x: x - k` local
//! called 1e6 times reached ~118 MB RSS; two closures in an untyped array,
//! 205 MB at 2e6 calls.
//!
//! The call site now frees a box it made for the call when the callee
//! closure's facts (`mir::LambdaBoundaryFacts`, stamped on the closure object
//! at creation and read with `rt_closure_boundary_facts`) prove the box dies
//! with the call -- wherever the closure was created -- and MIR frees an
//! operand box right after the `rt_any_*` helper that read it.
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

// ---------------------------------------------------------------------------
// Closures PASSED IN from another function (the residual of todo 1124). The
// callee did not create the closure, so it has no same-function facts: the
// facts now travel with the closure object (`rt_closure_boundary_facts`).
// Every callee below is a separate function reached through a fn-typed or
// untyped parameter.
// ---------------------------------------------------------------------------

/// `fn(f64) -> f64` parameter called in a loop inside the callee.
const PASSED_TYPED: &str = "fn run(f: fn(f64) -> f64, n: i64) -> f64:
    var acc = 0.0
    var i = 0
    while i < n:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val k = 0.5
    val r = run(\\x: x * 0.5 + k, 2000)
    if r > 0.99 and r < 1.01:
        return 1
    0
";

/// The callee keeps its two closure parameters in an untyped array and calls
/// them through it.
const PASSED_UNTYPED: &str = "fn run(f: fn(f64) -> f64, g: fn(f64) -> f64, n: i64) -> f64:
    val fs = [f, g]
    var acc = 0.0
    var i = 0
    while i < n:
        val h = fs[i % 2]
        acc = h(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = run(\\x: x * 0.5 + 0.5, \\x: x * 0.5 + 0.5, 2000)
    if r > 0.99 and r < 1.01:
        return 1
    0
";

/// One call per helper invocation (`apply` is small enough to be inlined into
/// `main`, so this is a value check, not a growth check).
const PASSED_APPLY: &str = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn main() -> i64:
    val g = \\x: x * 0.5 + 0.5
    var acc = 0.0
    var i = 0
    while i < 2000:
        acc = apply(g, acc)
        i = i + 1
    if acc > 0.99 and acc < 1.01:
        return 1
    0
";

/// A closure created by a factory and stored in a struct field, then called
/// by a third function.
const PASSED_FROM_STRUCT: &str = "struct Holder:
    f: fn(f64) -> f64

fn make(k: f64) -> fn(f64) -> f64:
    \\x: x * 0.5 + k

fn run(h: Holder, n: i64) -> f64:
    val f = h.f
    var acc = 0.0
    var i = 0
    while i < n:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val h = Holder(f: make(0.5))
    val r = run(h, 2000)
    if r > 0.99 and r < 1.01:
        return 1
    0
";

/// A named `f64` function passed as a value: `GlobalLoad` wraps its
/// `half$boxed` thunk in a closure that carries the thunk's facts.
const PASSED_NAMED: &str = "fn half(x: f64) -> f64:
    x * 0.5 + 0.5

fn run(f: fn(f64) -> f64, n: i64) -> f64:
    var acc = 0.0
    var i = 0
    while i < n:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = run(half, 2000)
    if r > 0.99 and r < 1.01:
        return 1
    0
";

#[test]
fn passed_in_named_fn_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(PASSED_NAMED);
    assert!(
        grown < 100,
        "2000 calls of a named fn passed in as fn(f64) -> f64 left {grown} live HeapFloat boxes"
    );
}

#[test]
fn passed_in_typed_closure_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(PASSED_TYPED);
    assert!(
        grown < 100,
        "2000 calls of a closure passed in as fn(f64) -> f64 left {grown} live HeapFloat boxes"
    );
}

#[test]
fn passed_in_untyped_closure_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(PASSED_UNTYPED);
    assert!(
        grown < 100,
        "2000 calls of a closure passed in untyped left {grown} live HeapFloat boxes"
    );
}

#[test]
fn closure_from_struct_field_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(PASSED_FROM_STRUCT);
    assert!(
        grown < 100,
        "2000 calls of a factory closure read from a struct field left {grown} live HeapFloat boxes"
    );
}

/// Passed-in callees that keep, answer or forward the box must keep it alive;
/// each pairs a keeper with a consumer behind one parameter so the runtime
/// facts must free for one closure and not the other. A wrong release
/// recycles the box into a later `rt_value_float`, which changes the sums.
#[test]
fn passed_in_escaping_shapes_keep_their_values() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Identity and consumer through a typed parameter.
    let identity_typed = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn main() -> i64:
    val fs = [\\x: x, \\x: x + 0.5]
    var acc = 0.0
    var i = 0
    while i < 1000:
        acc = apply(fs[i % 2], acc + 0.25)
        i = i + 1
    if acc == 500.0:
        return 1
    0
";
    // Identity and consumer; results kept in an untyped array.
    let identity_untyped = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn main() -> i64:
    val fs = [\\x: x, \\x: x + 0.5]
    var held = []
    var i = 0
    while i < 100:
        held.push(apply(fs[i % 2], 0.25 + i))
        i = i + 1
    var acc = 0.0
    for h in held:
        acc = acc + h
    if acc == 5000.0:
        return 1
    0
";
    // The argument is read out of an untyped array the caller keeps.
    let held_by_caller = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn main() -> i64:
    val fs = [\\x: x, \\x: x + 0.5]
    var hs = []
    var i = 0
    while i < 50:
        hs.push(0.25 + i)
        i = i + 1
    var acc = 0.0
    i = 0
    while i < 50:
        acc = acc + apply(fs[i % 2], hs[i])
        i = i + 1
    var kept = 0.0
    for h in hs:
        kept = kept + h
    if acc == 1250.0 and kept == 1237.5:
        return 1
    0
";
    // The callee keeps what the closure answers (a struct holding the
    // argument's value). A `fn(f64) -> [f64]` parameter would be the closer
    // shape, but the seed refuses it today with a self-contradictory E1003
    // ("declared `fn(f64) -> [f64]` but is passed a function
    // `fn(f64) -> [f64]`"), recorded under todo 1124.
    let stored_by_closure = "struct Cell:
    v: f64

fn collect(f: fn(f64) -> Cell, n: i64) -> f64:
    var held = []
    var i = 0
    while i < n:
        held.push(f(0.5 + i))
        i = i + 1
    var acc = 0.0
    for c in held:
        acc = acc + c.v
    acc

fn main() -> i64:
    val r = collect(\\x: Cell(v: x), 100) + collect(\\x: Cell(v: x * 1.0), 100)
    if r == 10000.0:
        return 1
    0
";
    // A returned closure capturing its factory's f64 argument, called later
    // by another function.
    let returned_closure = "fn make(k: f64) -> fn(f64) -> f64:
    \\x: x + k

fn run(f: fn(f64) -> f64, n: i64) -> f64:
    var acc = 0.0
    var i = 0
    while i < n:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    var gs = []
    var i = 0
    while i < 10:
        gs.push(make(0.25 + i))
        i = i + 1
    var acc = 0.0
    for g in gs:
        acc = acc + run(g, 4)
    if acc == 190.0:
        return 1
    0
";
    // Closures stored in a struct field and in an array, called by a callee.
    let stored_in_struct = "struct Holder:
    f: fn(f64) -> f64

fn call_held(h: Holder, x: f64) -> f64:
    val f = h.f
    f(x)

fn main() -> i64:
    val hs = [Holder(f: \\x: x), Holder(f: \\x: x * 2.0)]
    var acc = 0.0
    var i = 0
    while i < 100:
        acc = acc + call_held(hs[i % 2], 0.5 + i)
        i = i + 1
    if acc == 7525.0:
        return 1
    0
";
    // A named f64 fn and a lambda through one parameter.
    let named_fn = "fn half(x: f64) -> f64:
    x * 0.5

fn twice(f: fn(f64) -> f64, x: f64) -> f64:
    f(f(x))

fn main() -> i64:
    var acc = 0.0
    var i = 0
    while i < 100:
        acc = acc + twice(half, 4.0) + twice(\\x: x + 0.5, 1.0)
        i = i + 1
    if acc == 300.0:
        return 1
    0
";
    // Mixed int/f64 signatures.
    let mixed = "fn mix(f: fn(i64, f64) -> f64, g: fn(f64) -> i64, n: i64) -> f64:
    var acc = 0.0
    var i = 0
    while i < n:
        acc = acc + f(i, 0.5) + g(1.5 + i)
        i = i + 1
    acc

fn main() -> i64:
    val r = mix(\\a, b: a * 1.0 + b, \\x: 2, 100)
    if r == 5200.0:
        return 1
    0
";
    // A callee forwarding its closure parameter to another callee.
    let forwarded = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn fwd(f: fn(f64) -> f64, x: f64) -> f64:
    apply(f, x)

fn main() -> i64:
    val fs = [\\x: x, \\x: x * 1.0]
    var hs = []
    var i = 0
    while i < 100:
        hs.push(fwd(fs[i % 2], 0.5 + i))
        i = i + 1
    var acc = 0.0
    for h in hs:
        acc = acc + h
    if acc == 5000.0:
        return 1
    0
";
    // More parameters than the facts word records (none recorded): still
    // correct.
    let many_params = "fn call12(f: fn(f64, f64, f64, f64, f64, f64, f64, f64, f64, f64, f64, f64) -> f64, x: f64) -> f64:
    f(x, x, x, x, x, x, x, x, x, x, x, x)

fn main() -> i64:
    val r = call12(\\a, b, c, d, e, g, h, j, k, l, m, n: a + b + c + d + e + g + h + j + k + l + m + n, 0.5)
    if r == 6.0:
        return 1
    0
";
    // The runtime calls the closure (`arr.map`), and a callee calls it too.
    let mapped = "fn apply(f: fn(f64) -> f64, x: f64) -> f64:
    f(x)

fn main() -> i64:
    val g = \\x: x * 2.0 - 0.5
    val ys = [0.25, 1.5, 4.0].map(g)
    val r = ys[0] + ys[1] + ys[2] + apply(g, 0.25)
    if r == 10.0:
        return 1
    0
";
    check_both(&[
        ("identity typed", identity_typed, 1),
        ("identity untyped", identity_untyped, 1),
        ("held by caller", held_by_caller, 1),
        ("stored by closure", stored_by_closure, 1),
        ("returned closure", returned_closure, 1),
        ("stored in struct", stored_in_struct, 1),
        ("named fn", named_fn, 1),
        ("mixed signatures", mixed, 1),
        ("forwarded", forwarded, 1),
        ("many params", many_params, 1),
        ("mapped", mapped, 1),
    ]);
}

#[test]
fn passed_in_shapes_match_interpreter() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    check_both(&[
        ("passed typed", PASSED_TYPED, 1),
        ("passed untyped", PASSED_UNTYPED, 1),
        ("passed apply", PASSED_APPLY, 1),
        ("passed from struct", PASSED_FROM_STRUCT, 1),
        ("passed named fn", PASSED_NAMED, 1),
    ]);
}

// ---------------------------------------------------------------------------
// Todo 1124 remainder: closure objects created in a loop, closures the
// RUNTIME calls (`reduce`, `filter`, `map` over a packed `[f64]`), and a
// module-level `val G = F` function value.
// ---------------------------------------------------------------------------

fn live_closures() -> i64 {
    rt_heap_live_count_by_kind(HeapObjectType::Closure as i64)
}

/// Runs `main` (which must answer 1) and returns the growth of live
/// `HeapFloat` boxes and closure objects across the run.
fn float_and_closure_growth(src: &str) -> (i64, i64) {
    let jit = jit_compile(src).expect("compile");
    let (floats, closures) = (live_floats(), live_closures());
    let ok = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(ok, 1, "wrong value:\n{src}");
    (live_floats() - floats, live_closures() - closures)
}

/// A capturing lambda built and called once per iteration: the closure object
/// is dead at the end of the iteration.
const CREATED_IN_LOOP: &str = "fn bench() -> f64:
    var s = 0.0
    var i = 0
    while i < 2000:
        val k = i * 1.0
        val f: fn(f64) -> f64 = \\x: x + k
        s = s + f(1.0)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 2001000.0:
        return 1
    0
";

/// The runtime folds with the closure: every element of a packed `[f64]` is
/// boxed for the call, and every intermediate accumulator is a fresh result.
/// (The few boxes per `reduce` CALL -- `init`, the answer, the `any` sum in
/// the caller -- are outside the closure boundary; 20 folds of 100 elements
/// keep them under the bound.)
const RUNTIME_REDUCE: &str = "fn bench() -> f64:
    var a: [f64] = []
    var j = 1
    while j <= 100:
        a.push(j * 1.0)
        j = j + 1
    var s = 0.0
    var i = 0
    while i < 20:
        s = s + a.reduce(0.0, \\acc, x: acc + x)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 101000.0:
        return 1
    0
";

/// The runtime filters with the closure: the element box dies with the call.
const RUNTIME_FILTER: &str = "fn bench() -> i64:
    val a = [0.25, 0.75, 1.5, 2.5, 0.1, 3.0, 0.9, 1.1, 4.0, 0.3]
    var n = 0
    var i = 0
    while i < 200:
        n = n + a.filter(\\x: x > 1.0).len()
        i = i + 1
    n

fn main() -> i64:
    if bench() == 1000:
        return 1
    0
";

/// A module-level function value called through the global.
const MODULE_VAL_FN: &str = "fn sq(x: f64) -> f64:
    x * x

val G = sq

fn bench() -> f64:
    var s = 0.0
    var i = 0
    while i < 2000:
        s = s + G(1.5)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 4500.0:
        return 1
    0
";

#[test]
fn closure_created_in_a_loop_is_released() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (floats, closures) = float_and_closure_growth(CREATED_IN_LOOP);
    assert!(closures < 100, "2000 loop iterations left {closures} live closure objects");
    assert!(floats < 100, "2000 loop iterations left {floats} live HeapFloat boxes");
}

#[test]
fn runtime_reduce_frees_float_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (floats, _) = float_and_closure_growth(RUNTIME_REDUCE);
    assert!(floats < 100, "2000 runtime reduce calls left {floats} live HeapFloat boxes");
}

#[test]
fn runtime_filter_frees_float_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (floats, _) = float_and_closure_growth(RUNTIME_FILTER);
    // The surviving elements are boxed into the filtered arrays: at most 1000.
    assert!(floats <= 1000 + 100, "2000 runtime filter calls left {floats} live HeapFloat boxes");
}

#[test]
fn module_val_fn_value_frees_boundary_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (floats, _) = float_and_closure_growth(MODULE_VAL_FN);
    assert!(floats < 100, "2000 calls through `val G = sq` left {floats} live HeapFloat boxes");
}

/// The released shapes keep their values, and a closure that escapes its
/// iteration (kept in an array, returned, captured by another closure,
/// handed to a callee that keeps it) stays alive. Runtime callers keep a
/// box the closure answers or keeps (`\acc, x: acc`, `\x: x`).
#[test]
fn created_and_runtime_called_shapes_match_interpreter() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let kept_in_array = "fn main() -> i64:
    var fs = []
    var i = 0
    while i < 4:
        val k = i * 1.0
        val f: fn(f64) -> f64 = \\x: x + k
        fs.push(f)
        f(0.0)
        i = i + 1
    var s = 0.0
    for g in fs:
        s = s + g(1.0)
    if s == 10.0:
        return 1
    0
";
    let returned = "fn make(k: f64) -> fn(f64) -> f64:
    val f: fn(f64) -> f64 = \\x: x * k
    f(1.0)
    f

fn main() -> i64:
    val g = make(3.0)
    if g(2.0) == 6.0:
        return 1
    0
";
    let captured_again = "fn main() -> i64:
    var s = 0.0
    var hs = []
    var i = 0
    while i < 3:
        val k = i * 1.0
        val f: fn(f64) -> f64 = \\x: x + k
        val h = \\y: f(y) * 2.0
        hs.push(h)
        i = i + 1
    for h in hs:
        s = s + h(1.0)
    if s == 12.0:
        return 1
    0
";
    let keeper_reduce = "fn main() -> i64:
    val a = [1.5, 2.5, 3.5]
    val first = a.reduce(0.25, \\acc, x: acc)
    val last = a.reduce(0.25, \\acc, x: x)
    val m = a.map(\\x: x)
    if first == 0.25 and last == 3.5 and m[0] + m[1] + m[2] == 7.5:
        return 1
    0
";
    let read_after_loop = "fn main() -> i64:
    var last: fn(f64) -> f64 = \\x: x
    var i = 0
    while i < 3:
        val k = i * 1.0
        val f: fn(f64) -> f64 = \\x: x + k
        f(0.0)
        last = f
        i = i + 1
    if last(1.0) == 3.0:
        return 1
    0
";
    let slot_read_after_loop = "fn main() -> i64:
    var g: fn(f64) -> f64 = \\x: x
    var i = 0
    while i < 3:
        val k = i * 2.0
        g = \\x: x + k
        g(1.0)
        i = i + 1
    if g(1.0) == 5.0:
        return 1
    0
";
    let handed_to_callee = "fn keep(f: fn(f64) -> f64, into: [fn(f64) -> f64]) -> f64:
    into.push(f)
    f(1.0)

fn main() -> i64:
    var held: [fn(f64) -> f64] = []
    var s = 0.0
    var i = 0
    while i < 3:
        val k = i * 1.0
        val f: fn(f64) -> f64 = \\x: x + k
        s = s + keep(f, held)
        i = i + 1
    for h in held:
        s = s + h(0.0)
    if s == 9.0:
        return 1
    0
";
    // Elements the runtime boxed for the closure and then freed must not be
    // what the results or the receiver answer afterwards.
    let reread = "fn main() -> i64:
    val a = [1.5, 2.5, 4.5, 0.5]
    val big = a.filter(\\x: x > 2.0)
    val doubled = a.map(\\x: x * 2.0)
    val hit = a.find(\\x: x > 4.0)
    val total = a.reduce(0.0, \\acc, x: acc + x)
    if big.len() == 2 and big[0] == 2.5 and big[1] == 4.5 and doubled[1] == 5.0 and hit == 4.5 and total == 9.0 and a[1] == 2.5 and a[3] == 0.5 and a.any(\\x: x < 1.0) and a.all(\\x: x > 0.0):
        return 1
    0
";
    check_both(&[
        ("read after loop", read_after_loop, 1),
        ("slot read after loop", slot_read_after_loop, 1),
        ("handed to callee", handed_to_callee, 1),
        ("re-read after runtime calls", reread, 1),
        ("created in loop", CREATED_IN_LOOP, 1),
        ("runtime reduce", RUNTIME_REDUCE, 1),
        ("runtime filter", RUNTIME_FILTER, 1),
        ("module val fn", MODULE_VAL_FN, 1),
        ("kept in array", kept_in_array, 1),
        ("returned", returned, 1),
        ("captured again", captured_again, 1),
        ("keeper reduce", keeper_reduce, 1),
    ]);
}

/// Fable review of the todo 1124 lane: a closure created and called inside
/// a transient array scope is freed by the SCOPE END, mid-block. Its address
/// is then reused by a closure that escapes (`mk`); the block-end release
/// must not free that occupant. Ownership is decided at creation: a closure
/// a scope or session owns is never released by the compiler.
const SCOPE_ENDS_MID_BLOCK: &str = "extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

fn mk(k: f64) -> fn(f64) -> f64:
    val g: fn(f64) -> f64 = \\x: x + k
    g

fn fill(keep: [fn(f64) -> f64], n: i64):
    var m = 0
    while m < n:
        keep.push(mk(m * 1.0))
        m = m + 1

fn main() -> i64:
    var keep: [fn(f64) -> f64] = []
    var s = 0.0
    var i = 0
    while i < 20:
        val k = 5.0
        val b = rt_transient_array_scope_begin()
        val f: fn(f64) -> f64 = \\x: x + k
        s = s + f(1.0)
        val e = rt_transient_array_scope_end()
        fill(keep, 3000)
        i = i + 1
    var pads: [fn(f64) -> f64] = []
    fill(pads, 20000)
    var j = 0
    var t = 0.0
    while j < 60000:
        val h: fn(f64) -> f64 = keep[j]
        t = t + h(0.0) - (j % 3000) * 1.0
        j = j + 1
    if s == 120.0 and t == 0.0:
        return 1
    0
";

#[test]
fn closure_freed_by_a_scope_end_is_not_released_again() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(jit_run(SCOPE_ENDS_MID_BLOCK), Ok(1));
}

// ---------------------------------------------------------------------------
// Todo 1124 (a): an untyped lambda local created in the calling function is
// devirtualized to a direct `Call L(closure, box)`, which bypasses the
// indirect-call door. Its argument box, its `any` result and the `rt_any_*`
// result the caller unboxes were never freed (~110 B per call; 1e7 calls
// reached 1.1 GB).
// ---------------------------------------------------------------------------

/// `acc + f(1.0)`: argument box, result box, and the caller's `rt_any_add`
/// result (unboxed into `acc`).
const UNTYPED_DIRECT_ADD: &str = "fn bench() -> f64:
    val k = 0.5
    var acc = 0.0
    var i = 0
    while i < 2000:
        val f = \\x: x + k
        acc = acc + f(1.0)
        i = i + 1
    acc

fn main() -> i64:
    if bench() == 3000.0:
        return 1
    0
";

/// `acc = f(acc)`: the result is unboxed straight into the f64 local.
const UNTYPED_DIRECT_UNBOX: &str = "fn bench() -> f64:
    val k = 0.25
    var acc = 0.0
    var i = 0
    while i < 2000:
        val f = \\x: x * 2.0 + k
        acc = f(acc) * 0.5
        i = i + 1
    acc

fn main() -> i64:
    val r = bench()
    if r == 250.0:
        return 1
    0
";

#[test]
fn untyped_lambda_direct_call_frees_its_float_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Base: three HeapFloats per call (argument, result, caller's add) = ~6000.
    let grown = float_growth(UNTYPED_DIRECT_ADD);
    assert!(
        grown < 100,
        "2000 direct calls of an untyped lambda local left {grown} live HeapFloat boxes"
    );
    let grown = float_growth(UNTYPED_DIRECT_UNBOX);
    assert!(
        grown < 100,
        "2000 direct calls whose result is unboxed left {grown} live HeapFloat boxes"
    );
}

/// Every box below outlives the call that made or answered it: an identity
/// lambda answers its argument box, a result bound to a local is read after
/// later calls allocated, a caller's live `any` local is passed as the
/// argument and read again, a result is pushed into an array, and a lambda
/// captures its argument in the closure it returns. A wrong release recycles
/// the box into a later `rt_value_float`, which changes the sums.
#[test]
fn untyped_lambda_direct_call_keeps_escaping_boxes() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let locals = "fn main() -> i64:
    val k = 0.5
    var acc = 0.0
    var i = 0
    while i < 300:
        val f = \\x: x
        val g = \\x: x + k
        val r = g(1.0)
        val y = f(2.0)
        val q = g(y)
        acc = acc + r + y + q + g(4.0) + y
        i = i + 1
    if acc == 3750.0:
        return 1
    0
";
    let pushed = "fn main() -> i64:
    val k = 0.5
    var keep = [0.0]
    var i = 0
    while i < 300:
        val g = \\x: x + k
        keep.push(g(1.0 * i))
        val t = g(7.0)
        i = i + 1
    var s = 0.0
    for v in keep:
        s = s + v
    if s == 44850.0 + 150.0:
        return 1
    0
";
    let captured = "fn main() -> i64:
    var acc = 0.0
    var i = 0
    while i < 300:
        val h = \\x: \\y: x + y
        val inner = h(1.5)
        val t = h(9.0)
        acc = acc + inner(1.0)
        i = i + 1
    if acc == 750.0:
        return 1
    0
";
    check_both(&[
        ("direct add", UNTYPED_DIRECT_ADD, 1),
        ("direct unbox", UNTYPED_DIRECT_UNBOX, 1),
        ("bound, identity, live argument", locals, 1),
        ("pushed result", pushed, 1),
        ("captured argument", captured, 1),
    ]);
}

/// Todo 1124 (c): `s = s + a.reduce(0.0, f)` -- the `init` box, the answer
/// and the caller's `rt_any_add` result, three boxes per reduce. The answer
/// and the add result are freed; `init` is not (on an empty array it IS the
/// answer, see `release_direct_lambda_call_boxes`).
const REDUCE_IN_LOOP: &str = "fn bench() -> f64:
    val a = [1.0, 2.0, 3.0, 4.0]
    var s = 0.0
    var i = 0
    while i < 2000:
        s = s + a.reduce(0.0, \\acc, x: acc + x)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 20000.0:
        return 1
    0
";

/// An empty array answers `init` itself: released once, as the answer.
const REDUCE_EMPTY_IN_LOOP: &str = "fn bench() -> f64:
    val e: [f64] = []
    var s = 0.0
    var i = 0
    while i < 2000:
        s = s + e.reduce(1.5, \\acc, x: acc + x)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 3000.0:
        return 1
    0
";

#[test]
fn reduce_answer_boxes_are_freed() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // Both fresh init and answer boxes die after a nonempty fold.
    let grown = float_growth(REDUCE_IN_LOOP);
    assert!(
        grown < 100,
        "2000 reduce calls left {grown} live HeapFloat boxes"
    );
    let grown = float_growth(REDUCE_EMPTY_IN_LOOP);
    assert!(
        grown < 100,
        "2000 empty-array reduce calls left {grown} live HeapFloat boxes"
    );
}

/// An empty array answers `init` itself; a caller's live value passed as
/// `init` comes back as the answer; an answer bound to a local is read after
/// later reduces allocated. None of them may be released.
#[test]
fn reduce_keeps_init_and_answer_that_escape() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn main() -> i64:
    val a = [1.0, 2.0, 3.0, 4.0]
    val e: [f64] = []
    var s = 0.0
    var i = 0
    while i < 300:
        val z = e.reduce(2.5, \\acc, x: acc + x)
        val r = a.reduce(0.0, \\acc, x: acc + x)
        s = s + e.reduce(z, \\acc, x: acc + x) + a.reduce(1.0, \\acc, x: acc * x) + z + r
        i = i + 1
    if s == 300.0 * (2.5 + 24.0 + 2.5 + 10.0):
        return 1
    0
";
    check_both(&[
        ("reduce in loop", REDUCE_IN_LOOP, 1),
        ("empty reduce in loop", REDUCE_EMPTY_IN_LOOP, 1),
        ("reduce escapes", src, 1),
    ]);
}

/// Fable review of 559e9cb5679: the argument box is made while a transient
/// scope is live; the lambda ends that scope (freeing the box) and pushes
/// floats that reuse its address. A release decided at release time freed a
/// live `keep` element (the seed printed t = 1351642418086.0). Ownership is
/// now taken where the box is made (`rt_float_unscoped_token`): a scoped box
/// gets token 0 and is never released.
const SCOPE_ENDED_BY_CALLEE: &str = "extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

fn fill(keep: [any], n: i64):
    var m = 0
    while m < n:
        keep.push(1000.0 + m * 1.0)
        m = m + 1

fn fin(keep: [any]) -> f64:
    val e = rt_transient_array_scope_end()
    fill(keep, 50)
    0.0

fn main() -> i64:
    var keep: [any] = []
    val k = 0.5
    var i = 0
    var s = 0.0
    while i < 200:
        val b = rt_transient_array_scope_begin()
        val f = \\x: fin(keep) + k
        s = s + f(1.0)
        i = i + 1
    var j = 0
    var t = 0.0
    while j < keep.len():
        t = t + keep[j] - 1000.0 - (j % 50) * 1.0
        j = j + 1
    if s == 100.0 and t == 0.0:
        return 1
    0
";

#[test]
fn box_freed_by_a_scope_the_callee_ends_is_not_released() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(jit_run(SCOPE_ENDED_BY_CALLEE), Ok(1));
}

// ---------------------------------------------------------------------------
// Todo 1124 (b): a lambda created inline as the callback of `Array.reduce` /
// `Array.fold` / `Array.filter` / `Array.find` was never released (~50 B per
// loop iteration), because `dead_closures_by_block` only admitted closures
// whose uses were `IndirectCall` / direct `Call`.
// ---------------------------------------------------------------------------

const REDUCE_CALLBACK_IN_LOOP: &str = "fn bench() -> f64:
    val a: [f64] = [1.0, 2.0, 3.0, 4.0]
    var s = 0.0
    var i = 0
    while i < 2000:
        s = s + a.reduce(0.0, \\acc, x: acc + x)
        i = i + 1
    s

fn main() -> i64:
    if bench() == 20000.0:
        return 1
    0
";

const FILTER_FIND_CALLBACK_IN_LOOP: &str = "fn bench() -> f64:
    val a: [f64] = [1.0, 2.0, 3.0, 4.0]
    var s = 0.0
    var i = 0
    while i < 2000:
        val hit = a.find(\\x: x > 2.5)
        s = s + hit
        i = i + 1
    s

fn main() -> i64:
    if bench() == 6000.0:
        return 1
    0
";

#[test]
fn array_reduce_and_find_callback_closures_are_freed() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let (_, grown) = float_and_closure_growth(REDUCE_CALLBACK_IN_LOOP);
    assert!(
        grown < 100,
        "2000 Array.reduce calls left {grown} live callback closures"
    );
    let (_, grown) = float_and_closure_growth(FILTER_FIND_CALLBACK_IN_LOOP);
    assert!(
        grown < 100,
        "2000 Array.find calls left {grown} live callback closures"
    );
}

/// A user `reduce` method that keeps its callback, and an `Array.reduce`
/// callback bound to a local that outlives the call, must never be released.
#[test]
fn keeping_reduce_method_and_reused_callback_keep_their_closure() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let user_method = "var KEPT: [fn(f64) -> f64] = []

struct Keeper:
    tag: i64

impl Keeper:
    fn reduce(self, init: f64, f: fn(f64) -> f64) -> f64:
        KEPT.push(f)
        init + 1.0

fn main() -> i64:
    val k = Keeper(tag: 1)
    var i = 0
    var s = 0.0
    while i < 50:
        s = s + k.reduce(0.0, \\x: x + 1.0)
        i = i + 1
    val g = KEPT[0]
    if s == 50.0 and g(41.0) == 42.0:
        return 1
    0
";
    let reused = "fn main() -> i64:
    val a: [f64] = [1.0, 2.0, 3.0]
    var i = 0
    var s = 0.0
    while i < 50:
        val f = \\acc, x: acc + x + 1.0
        s = s + a.reduce(0.0, f)
        i = i + 1
    if s == 450.0:
        return 1
    0
";
    check_both(&[
        ("reduce callback", REDUCE_CALLBACK_IN_LOOP, 1),
        ("find callback", FILTER_FIND_CALLBACK_IN_LOOP, 1),
        ("keeping user reduce", user_method, 1),
        ("reused reduce callback", reused, 1),
    ]);
}

/// Todo 1124 (c'): an untyped lambda's fresh `any` answer whose only use is
/// `print(..)` was never freed (500 calls = 500 live HeapFloats).
#[test]
fn printed_untyped_lambda_answer_is_freed() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn main() -> i64:
    val k = 0.5
    var i = 0
    while i < 500:
        val f = \\x: x + k
        print(f(1.0))
        i = i + 1
    return 1
";
    let grown = float_growth(src);
    assert!(
        grown < 100,
        "500 printed untyped-lambda answers left {grown} live HeapFloat boxes"
    );
}

/// Todo 1124 (e): the raw-ABI fast path of `compile_indirect_call` calls the
/// lambda body directly (`direct_blocks`), bypassing the boxed door that
/// releases call-owned `BoxFloat` arguments. Rewrite a typed `fn(f64) -> f64`
/// loop so its `IndirectCall` argument is a same-block `MirInst::BoxFloat`:
/// both the boxed door and the raw direct block must pass the right value and
/// free the box.
#[test]
fn raw_fast_path_direct_block_releases_call_owned_box() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn bench(f: fn(f64) -> f64, n: i64) -> f64:
    var acc = 0.0
    var i = 0
    while i < n:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench(\\x: x * 0.5 + 0.5, 2000)
    if r > 0.99 and r < 1.01:
        return 1
    0
";
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .expect("load");
    let hir_module = hir::lower(&module).expect("hir");
    let mut mir_module = mir::lower_to_mir(&hir_module).expect("mir");

    let mut rewritten = 0;
    for func in &mut mir_module.functions {
        if func.name != "bench" {
            continue;
        }
        func.closure_box_releases = true;
        let mut boxed_pool: Vec<simple_compiler::mir::VReg> =
            (0..func.blocks.len()).map(|_| func.new_vreg()).collect();
        for block in &mut func.blocks {
            let mut extra = Vec::new();
            for inst in &mut block.instructions {
                if let mir::MirInst::IndirectCall {
                    args,
                    param_types,
                    return_type,
                    ..
                } = inst
                {
                    if param_types.as_slice() == [simple_compiler::hir::TypeId::F64]
                        && *return_type == simple_compiler::hir::TypeId::F64
                        && args.len() == 1
                    {
                        let raw = args[0];
                        let boxed = boxed_pool.pop().expect("boxed vreg");
                        extra.push(mir::MirInst::BoxFloat { dest: boxed, value: raw });
                        args[0] = boxed;
                        rewritten += 1;
                    }
                }
            }
            if !extra.is_empty() {
                let pos = block
                    .instructions
                    .iter()
                    .position(|i| matches!(i, mir::MirInst::IndirectCall { .. }))
                    .expect("indirect call");
                for (off, inst) in extra.into_iter().enumerate() {
                    block.instructions.insert(pos + off, inst);
                }
            }
        }
    }
    assert_eq!(rewritten, 1, "expected one typed IndirectCall in bench");

    let mut jit = JitCompiler::new_static().expect("jit");
    jit.compile_module(&mir_module).expect("compile rewritten MIR");
    let before = live_floats();
    let ok = unsafe { jit.call_i64_void("main").expect("run rewritten MIR") };
    assert_eq!(ok, 1, "raw fast path misread the call-owned BoxFloat argument");
    let grown = live_floats() - before;
    assert!(
        grown < 100,
        "2000 raw fast-path calls left {grown} live call-owned HeapFloat boxes"
    );
}

const TYPED_FOLD: &str = r#"fn main() -> i64:
    val items: [f64] = [1.0, 2.0, 3.0]
    val none: [f64] = []
    val start: f64 = 0.25
    val add: fn(f64, f64) -> f64 = \acc, item: acc + item
    val hold: fn(f64, f64) -> f64 = \acc, item: acc
    val nested: fn(f64, f64) -> f64 = \acc, item: acc + items.reduce(item, add)
    val empty = none.reduce(start, add)
    val same = items.reduce(start, hold)
    val answer = items.reduce(start, add)
    val composed = items.reduce(start, nested)
    if empty == start and same == start and answer == 6.25 and composed == 24.25 and start == 0.25:
        return 1
    0
"#;

#[test]
fn typed_float_fold_preserves_values_and_nested_captures() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let jit = jit_compile(TYPED_FOLD).expect("typed fold compiles");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("main") }, 1);
}

/// Todo 1124: a `fn(f64) -> f64` closure passed in and called as a statement
/// (`dest == None`) on the boxed-door fallback must still release its freshly
/// boxed return value when the callee's boundary facts mark `fresh_result`.
const DISCARDED_FLOAT_RESULT: &str = "fn run_discard(f: fn(f64) -> f64, n: i64) -> i64:
    var i = 0
    while i < n:
        f(1.5)
        i = i + 1
    i

fn main() -> i64:
    val n = run_discard(\\x: x * 0.5 + 0.25, 2000)
    if n == 2000:
        return 1
    0
";

#[test]
fn discarded_float_closure_result_is_freed() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let grown = float_growth(DISCARDED_FLOAT_RESULT);
    assert!(
        grown < 100,
        "2000 discarded f64 closure calls left {grown} live HeapFloat boxes"
    );
}

#[cfg(all(target_os = "linux", target_pointer_width = "64"))]
#[test]
fn typed_float_fold_links_the_generated_object_to_the_c_runtime() {
    use simple_compiler::codegen::Codegen;
    use std::process::Command;
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = r#"extern fn fold_probe_values() -> [f64]
extern fn fold_probe_check(answer: any) -> i64
extern fn fold_probe_zero_init() -> i64
extern fn fold_probe_unknown() -> i64
extern fn fold_probe_keep(other: fn(f64, f64) -> f64) -> i64
extern fn fold_probe_observe() -> i64

fn observed_sum(acc: f64, item: f64) -> f64:
    fold_probe_observe()
    acc + item

fn fold_unknown(items: [f64], initial: f64, op: fn(f64, f64) -> f64) -> f64:
    val other: fn(f64, f64) -> f64 = \x, y: x - y
    fold_probe_keep(other)
    items.reduce(initial, op)

fn main() -> i64:
    val items: [f64] = fold_probe_values()
    val add: fn(f64, f64) -> f64 = \acc, item: observed_sum(acc, item)
    val init: f64 = if fold_probe_zero_init() == 1: -0.0 else: 2.0
    if fold_probe_unknown() == 1:
        return fold_probe_check(fold_unknown(items, init, add))
    fold_probe_check(items.reduce(init, add))
"#;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("main.spl");
    fs::write(&path, source).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&path, &mut HashSet::new()).unwrap();
    let hir_module = hir::lower(&module).unwrap();
    let module = mir::lower_to_mir(&hir_module).unwrap();
    let mut codegen = Codegen::new().unwrap();
    codegen.set_entry_module(true);
    let obj = dir.path().join("fold.o");
    fs::write(&obj, codegen.compile_module(&module).unwrap()).unwrap();
    let binary = dir.path().join("fold");
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/typed_float_fold.c");
    let link = Command::new("clang").args(["-std=gnu11", "-O1", "-ffunction-sections", "-fdata-sections", "-no-pie"])
        .arg(fixture).arg(obj).args(["-Wl,--gc-sections", "-Wl,--wrap=rt_typed_f64_at", "-Wl,--wrap=rt_array_reduce", "-Wl,--wrap=rt_value_float", "-lm", "-lpthread", "-o"]).arg(&binary)
        .output().unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let run = Command::new(binary).output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
}
