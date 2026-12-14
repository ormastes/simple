//! `[f64].get(i) == Some(x)` and float-optional equality must match the
//! interpreter (the oracle) on the seed JIT.
//!
//! An explicit typed `Some(x)` stores raw IEEE-754 bits in `RuntimeEnum.payload`,
//! while `[f64].get(i)` and `return x` into an `f64?` produce a flat tagged
//! float. Comparing `rt_unwrap_or_self(l) == rt_unwrap_or_self(r)` as `ANY`
//! answered false for equal floats, false for `Some(-0.0) == Some(0.0)` and
//! true for `Some(NaN) == Some(NaN)`. Both HIR optional-equality paths now
//! normalize present float payloads to tagged floats (`rt_option_float_tagged`)
//! so `rt_native_eq` applies IEEE `==`.
//!
//! Bug: doc/08_tracking/bug/jit_f64_list_get_some_compare_false_2026-12-09.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

fn run_interpreter(src: &str) -> String {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("parse (interpreter)");
    rt_capture_stdout_start();
    let r = interpreter::evaluate_module(&module.items);
    let out = rt_capture_stdout_stop();
    r.expect("interpreter run");
    out
}

fn run_jit(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse (JIT)");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR compile");
    rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("main executes") };
    let out = rt_capture_stdout_stop();
    assert_eq!(rc, 0, "JIT main returned failing row {rc}; stdout={out:?}");
    out
}

fn assert_parity(src: &str, expected: &str) {
    let interp = run_interpreter(src);
    assert_eq!(interp.trim(), expected, "interpreter oracle drifted");
    let jit = run_jit(src);
    assert_eq!(jit.trim(), expected, "JIT must match the interpreter oracle");
}

#[test]
fn f64_list_get_eq_some_matches_interpreter() {
    assert_parity(
        r#"
fn main() -> i64:
    val xs: [f64] = [0.0, 2.5, -0.0]
    print "z={xs.get(0) == Some(0.0)} t={xs.get(1) == Some(2.5)} m={xs.get(5) == Some(0.0)} c={(xs.get(0) ?? 1.0) == 0.0}"
    print "neq={xs.get(0) != Some(0.0)} rev={Some(2.5) == xs.get(1)} nz={xs.get(2) == Some(0.0)}"
    val nan = 0.0 / 0.0
    val ns: [f64] = [nan]
    print "nn={ns.get(0) == Some(nan)} nneq={ns.get(0) != Some(nan)}"
    0
"#,
        "z=true t=true m=false c=true\nneq=false rev=true nz=true\nnn=false nneq=true",
    );
}

#[test]
fn f64_option_pairs_and_some_constructors_use_ieee_equality() {
    assert_parity(
        r#"
fn flat(x: f64) -> f64?:
    return x
fn boxed(x: f64) -> f64?:
    return Some(x)
fn none_f() -> f64?:
    return None
fn main() -> i64:
    val nan = 0.0 / 0.0
    print "nn={Some(nan) == Some(nan)} nneq={Some(nan) != Some(nan)}"
    print "nz={Some(-0.0) == Some(0.0)} zn={Some(0.0) == Some(-0.0)} n0={Some(0.0) == Some(nan)}"
    val a: f64? = Some(-0.0)
    val b: f64? = Some(0.0)
    val n1: f64? = Some(nan)
    print "opt_nz={a == b} opt_nn={n1 == Some(nan)} n1n1={n1 == n1}"
    print "fb={flat(2.5) == boxed(2.5)} bf={boxed(2.5) == flat(2.5)}"
    print "fb_nz={flat(-0.0) == boxed(0.0)} fb_nn={flat(nan) == boxed(nan)}"
    print "none={none_f() == None} none_some={none_f() == Some(0.0)} some_none={Some(0.0) == none_f()} none_ne={none_f() != Some(0.0)}"
    0
"#,
        concat!(
            "nn=false nneq=true\n",
            "nz=true zn=true n0=false\n",
            "opt_nz=true opt_nn=false n1n1=false\n",
            "fb=true bf=true\n",
            "fb_nz=true fb_nn=false\n",
            "none=true none_some=false some_none=false none_ne=true",
        ),
    );
}

#[test]
fn f32_and_u64_optional_equality_matches_interpreter() {
    assert_parity(
        r#"
fn f32flat(x: f32) -> f32?:
    return x
fn f32boxed(x: f32) -> f32?:
    return Some(x)
fn uflat(x: u64) -> u64?:
    return x
fn uboxed(x: u64) -> u64?:
    return Some(x)
fn main() -> i64:
    val fs: [f32] = [1.5]
    val us: [u64] = [18446744073709551615]
    print "f32_get={fs.get(0) == Some(1.5)} f32_pair={f32flat(1.5) == f32boxed(1.5)}"
    print "u64_get={us.get(0) == Some(18446744073709551615)} u64_pair={uflat(5) == uboxed(5)} u64_max={uflat(18446744073709551615) == uboxed(18446744073709551615)}"
    0
"#,
        "f32_get=true f32_pair=true\nu64_get=true u64_pair=true u64_max=true",
    );
}

#[test]
fn generic_and_erased_float_option_equality_matches_interpreter() {
    assert_parity(
        r#"
fn w(x):
    return Some(x)
fn pick<T>(xs: [T]) -> T?:
    return Some(xs[0])
fn main() -> i64:
    val nan = 0.0 / 0.0
    val xs: [f64] = [2.5]
    print "w={w(2.5) == Some(2.5)} w_nz={w(-0.0) == Some(0.0)} w_nn={w(nan) == Some(nan)}"
    print "pick={pick(xs) == Some(2.5)}"
    val a: any = pick(xs)
    val b: any = Some(2.5)
    print "erased={a == b}"
    0
"#,
        "w=true w_nz=true w_nn=false\npick=true\nerased=true",
    );
}

#[test]
fn mixed_int_float_some_comparison_promotes_before_comparing() {
    assert_parity(
        r#"
fn main() -> i64:
    print "lit={5 == Some(5.0)} rev={Some(5.0) == 5}"
    val x: i64 = 5
    print "typed={x == Some(5.0)}"
    val a: any = 5
    print "erased={a == Some(5.0)}"
    0
"#,
        "lit=true rev=true\ntyped=true\nerased=true",
    );
}

#[test]
fn rt_option_float_tagged_normalizes_every_present_representation() {
    use simple_runtime::value::{rt_enum_new, rt_option_float_tagged, rt_value_float, rt_value_int, rt_value_u64, RuntimeValue};

    let check = |word: RuntimeValue, expected: f64| {
        let tagged = rt_option_float_tagged(word);
        assert!(tagged.is_float(), "expected tagged float, got {tagged:?}");
        assert_eq!(tagged.as_float().to_bits(), expected.to_bits());
    };

    for x in [0.0, -0.0, 0.1, 2.5, f64::INFINITY] {
        // Explicit typed `Some(x)`: raw IEEE bits in the Option enum payload.
        let raw_some = rt_enum_new(1, 0, RuntimeValue::from_raw(x.to_bits()));
        check(raw_some, x);
        // Generic/untyped `Some(x)`: heap-boxed float in the Option enum payload.
        let boxed_some = rt_enum_new(1, 0, rt_value_float(x));
        check(boxed_some, x);
        // Flat optional (`[f64].get`, `return x` into `f64?`).
        check(rt_value_float(x), x);
    }

    check(rt_value_int(5), 5.0);
    check(rt_value_u64(5), 5.0);
    let user_enum = rt_enum_new(7, 0, rt_value_float(1.5));
    assert_eq!(rt_option_float_tagged(user_enum), user_enum);
}
