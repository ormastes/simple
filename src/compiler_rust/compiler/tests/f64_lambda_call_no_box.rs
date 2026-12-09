//! A call through a function-typed local whose signature carries `f64` must
//! not heap-box the float argument and result on every call.
//!
//! The JIT reaches every closure through its `L$boxed` entry (all-`RuntimeValue`
//! ABI, `codegen/closure_boxed_entry.rs`), so `acc = f(acc)` with
//! `f: fn(f64) -> f64` cost one `HeapFloat` for the argument and one for the
//! result per call, none freed during the run (+2 live per call measured):
//! 1e7 calls took ~6 s and ~640 MB max RSS (an `i64` lambda: ~0.1 s, ~30 MB).
//! The call site now compares the closure's entry with the `$boxed` entries of
//! the lambdas this function creates with exactly the call's signature and, on
//! a match, calls the lambda body directly with raw scalars; any other callee
//! keeps the boxed door.
//!
//! The value tests run both engines (interpreter = oracle) over NaN, -0.0,
//! inf and 0.1, and over the shapes that must stay on the boxed door: an
//! unannotated lambda written into a typed slot, `arr.map`, f32, bool results.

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

/// `n` calls through a reassigned `fn(f64) -> f64` local, stepping by 0.1 so
/// the values are not integer-valued doubles.
fn typed_loop_src(n: i64) -> String {
    format!(
        "fn bench(c: bool) -> f64:
    val k = 0.1
    var f: fn(f64) -> f64 = \\x: x - k
    if c:
        f = \\x: x + k
    var acc = 0.0
    var i = 0
    while i < {n}:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench(true)
    if r > 199.9 and r < 200.1:
        return 1
    0
"
    )
}

#[test]
fn typed_f64_lambda_local_call_allocates_no_float_box_per_call() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let jit = jit_compile(&typed_loop_src(2000)).expect("compile");
    let before = live_floats();
    let ok = unsafe { jit.call_i64_void("main").expect("main must execute") };
    let grown = live_floats() - before;
    assert_eq!(ok, 1, "2000 steps of +0.1 must land near 200.0");
    // Base: two HeapFloats per call (argument + result) = ~4000.
    assert!(
        grown < 100,
        "2000 calls through a fn(f64) -> f64 local left {grown} live HeapFloat boxes: the call boxes per call"
    );
}

#[test]
fn mixed_i64_f64_lambda_local_call_allocates_no_float_box_per_call() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn bench(c: bool) -> f64:
    var f: fn(i64, f64) -> f64 = \\i, x: x + 0.5
    if c:
        f = \\i, x: x + 0.25
    var acc = 0.0
    var i = 0
    while i < 2000:
        acc = f(i, acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench(true)
    if r == 500.0:
        return 1
    0
";
    let jit = jit_compile(src).expect("compile");
    let before = live_floats();
    let ok = unsafe { jit.call_i64_void("main").expect("main must execute") };
    let grown = live_floats() - before;
    assert_eq!(ok, 1);
    assert!(grown < 100, "2000 mixed-signature calls left {grown} live HeapFloat boxes");
}

const SPECIALS: &str = "fn run(c: bool) -> i64:
    val z = 0.0
    val inf = 1.0 / z
    val nan = z / z
    val nz = -0.0
    var f: fn(f64) -> f64 = \\x: x * 3.0
    if c:
        f = \\x: x * 2.0
    var acc = 0
    if f(inf) == inf:
        acc = acc + 1
    val n2 = f(nan)
    if n2 != n2:
        acc = acc + 10
    val z2 = f(nz)
    if z2 == 0.0 and 1.0 / z2 < 0.0:
        acc = acc + 100
    if f(0.1) == 0.2:
        acc = acc + 1000
    if f(-inf) == -inf:
        acc = acc + 10000
    acc

fn main() -> i64:
    run(true)
";

#[test]
fn f64_lambda_local_special_values_match_interpreter() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    check_both(&[("nan/-0.0/inf/0.1", SPECIALS, 11111)]);
}

#[test]
fn boxed_door_shapes_keep_values_on_both_engines() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    // An unannotated lambda bound to a typed slot: its body was compiled with
    // open (`any`) parameters, so the call site must not use the raw ABI.
    let open_into_typed = "fn main() -> i64:
    val t = \\x: x * 2.0
    var f: fn(f64) -> f64 = \\x: x + 1.0
    f = t
    val r = f(0.1) + f(1.5)
    if r == 3.2:
        return 1
    0
";
    // The closure crosses into the runtime (`arr.map`).
    let map_closure = "fn main() -> i64:
    val k = 0.5
    val f: fn(f64) -> f64 = \\x: x * k
    val ys = [0.1, 2.0, 4.0].map(f)
    val r = ys[0] + ys[1] + ys[2] + f(0.2)
    if r == 3.15:
        return 1
    0
";
    // A bool-returning lambda through a typed local.
    let bool_ret = "fn main() -> i64:
    var f: fn(f64) -> bool = \\x: x > 0.15
    var n = 0
    for v in [0.1, 0.2, 0.3]:
        if f(v):
            n = n + 1
    n
";
    // The callee chosen at runtime among two typed lambdas and an escaped one.
    let chosen = "fn pick(n: i64) -> fn(f64) -> f64:
    if n > 0:
        return \\x: x - 0.5
    \\x: x + 0.5

fn main() -> i64:
    var f: fn(f64) -> f64 = \\x: x * 4.0
    var acc = f(0.5)
    f = pick(1)
    acc = acc + f(0.5)
    f = pick(0)
    acc = acc + f(0.5)
    if acc == 3.0:
        return 1
    0
";
    check_both(&[
        ("open lambda into typed slot", open_into_typed, 1),
        ("arr.map closure", map_closure, 1),
        ("bool result", bool_ret, 2),
        ("runtime-chosen callee", chosen, 1),
    ]);
}

/// f32 never reaches the raw fast path on the JIT: the closure ABI refuses an
/// f32 boundary at compile time (the runner then defers to the interpreter).
/// Either way no wrong value may come back.
#[test]
fn f32_lambda_local_is_refused_or_correct_never_wrong() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn main() -> i64:
    var f: fn(f32) -> f32 = \\x: x * (2.0 as f32)
    val r = f(1.25 as f32)
    if r == (2.5 as f32):
        return 1
    0
";
    assert_eq!(interp_run(src), Ok(1));
    match jit_run(src) {
        Ok(v) => assert_eq!(v, 1, "JIT f32 lambda call answered a wrong value"),
        Err(e) => assert!(e.contains("not carryable across the closure ABI"), "unexpected JIT error: {e}"),
    }
}

/// A once-bound lambda local is inlined at its call site (`mir_inline`); its
/// captured f64 used to reach the float multiply as the raw i64 word and be
/// converted NUMERICALLY: `f(0.2)` answered 0.2 * bits(0.5) = 9.2e17.
#[test]
fn inlined_lambda_reads_captured_f64_by_value() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let val_local = "fn main() -> i64:
    val k = 0.5
    val f: fn(f64) -> f64 = \\x: x * k
    if f(0.2) == 0.1:
        return 1
    0
";
    let var_local = "fn main() -> i64:
    val k = 0.5
    var f: fn(f64) -> f64 = \\x: x * k + 1.0
    if f(0.5) == 1.25:
        return 1
    0
";
    check_both(&[("val local, f64 capture", val_local, 1), ("var local, f64 capture", var_local, 1)]);
}

/// A once-bound `val` lambda local is devirtualized to a direct call of its
/// body (and, without a float capture, inlined); neither may box per call.
#[test]
fn val_f64_lambda_local_call_allocates_no_float_box_per_call() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn bench() -> f64:
    val k = 0.1
    val f: fn(f64) -> f64 = \\x: x + k
    var acc = 0.0
    var i = 0
    while i < 2000:
        acc = f(acc)
        i = i + 1
    acc

fn main() -> i64:
    val r = bench()
    if r > 199.9 and r < 200.1:
        return 1
    0
";
    let jit = jit_compile(src).expect("compile");
    let before = live_floats();
    let ok = unsafe { jit.call_i64_void("main").expect("main must execute") };
    let grown = live_floats() - before;
    assert_eq!(ok, 1);
    assert!(grown < 100, "2000 calls through a val fn(f64) -> f64 local left {grown} live HeapFloat boxes");
}

/// The i64 positions of a mixed signature cross the raw path unchanged:
/// negative, i64 extremes, and values past the 61-bit inline-int payload.
#[test]
fn mixed_signature_i64_extremes_match_interpreter() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = "fn run(c: bool) -> i64:
    var f: fn(i64, f64) -> i64 = \\n, x: n + 1
    if c:
        f = \\n, x: n - 1
    var acc = 0
    if f(-5, 0.5) == -6:
        acc = acc + 1
    if f(9223372036854775807, 0.5) == 9223372036854775806:
        acc = acc + 10
    if f(-9223372036854775807, 0.5) == -9223372036854775807 - 1:
        acc = acc + 100
    if f(2305843009213693952, -0.0) == 2305843009213693951:
        acc = acc + 1000
    acc

fn main() -> i64:
    run(true)
";
    check_both(&[("i64 extremes through fn(i64, f64) -> i64", src, 1111)]);
}

/// A call with the wrong argument count is refused as before (verifier
/// error, then the interpreter's diagnostic) and never panics the compiler:
/// the raw path indexed the signature by argument position.
#[test]
fn wrong_arity_f64_lambda_call_is_refused_without_a_compiler_panic() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    for call in ["f(1.0, 2.0)", "f()"] {
        let src = format!(
            "fn m(c: bool) -> f64:
    var f: fn(f64) -> f64 = \\x: x * 2.0
    if c:
        f = \\x: x * 3.0
    {call}

fn main() -> i64:
    if m(true) > 0.0:
        return 1
    0
"
        );
        let err = match jit_compile(&src) {
            Ok(_) => panic!("`{call}` on fn(f64) -> f64 must not compile"),
            Err(e) => e,
        };
        assert!(!err.contains("panic"), "`{call}` panicked the compiler: {err}");
    }
}

/// todo 1122: an integer variable passed to an `f64` closure parameter must be
/// numerically converted (`fcvt_from_sint`), not bit-reinterpreted as a subnormal
/// float, on both the raw lambda fast path and the boxed closure door.
#[test]
fn i64_variable_passed_to_f64_closure_param_converts_numerically() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let reassigned = "fn b(c: bool) -> f64:
    var f: fn(f64) -> f64 = \\x: x * 2.0
    if c:
        f = \\x: x * 3.0
    val i = 7
    f(i)

fn main() -> i64:
    if b(true) == 21.0 and b(false) == 14.0:
        return 1
    0
";
    let boxed_param = "fn apply(f: fn(f64) -> f64, i: i64) -> f64:
    f(i)

fn main() -> i64:
    val f: fn(f64) -> f64 = \\x: x * 3.0
    if apply(f, 7) == 21.0:
        return 1
    0
";
    let narrow_int = "fn b(c: bool, n: i32) -> f64:
    var f: fn(f64) -> f64 = \\x: x * 2.0
    if c:
        f = \\x: x * 3.0
    f(n)

fn main() -> i64:
    val n: i32 = -5
    if b(true, n) == -15.0 and b(false, n) == -10.0:
        return 1
    0
";
    check_both(&[
        ("reassigned fn(f64) -> f64 with i64 var", reassigned, 1),
        ("boxed-door fn(f64) -> f64 param with i64 var", boxed_param, 1),
        ("reassigned fn(f64) -> f64 with i32 var", narrow_int, 1),
    ]);
}
