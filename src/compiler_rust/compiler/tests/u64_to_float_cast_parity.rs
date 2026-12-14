//! `u64 as f32` / `u64 as f64` converts the unsigned magnitude on both the
//! interpreter and the Cranelift JIT.
//!
//! The interpreter routed `Value::UInt` through `cast_int_to_numeric(value as
//! i64, target)`, so `u64::MAX as f64` and `2^63 as f64` became `-1.0` and
//! `-9223372036854775808.0`. The JIT uses `fcvt_from_uint`.
//! Bug: doc/08_tracking/bug/interp_u64_max_to_float_minus_one_2026-12-10.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn u2f32(u: u64) -> f32:
    u as f32

fn u2f64(u: u64) -> f64:
    u as f64

fn main() -> i64:
    val umax: u64 = 0xFFFFFFFFFFFFFFFFu64
    val high: u64 = 0x8000000000000000u64
    if (umax as f64) != 18446744073709551616.0: return 1
    if (high as f64) != 9223372036854775808.0: return 2
    if u2f64(umax) != 18446744073709551616.0: return 3
    if u2f64(high) != 9223372036854775808.0: return 4
    if (umax as f32) != 18446744073709551616.0 as f32: return 5
    if (high as f32) != 9223372036854775808.0 as f32: return 6
    if u2f32(umax) != 18446744073709551616.0 as f32: return 7
    if u2f32(high) != 9223372036854775808.0 as f32: return 8
    if (umax as i64) != -1: return 9
    if ((42u64) as f64) != 42.0: return 10
    return 0
"#;

fn run_interpreter(source: &str) -> i32 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{source}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter")
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn u64_to_float_cast_uses_unsigned_magnitude_interpreter() {
    let row = run_interpreter(SOURCE);
    assert_eq!(row, 0, "interpreter failed at row {row}");
}

#[test]
fn u64_to_float_cast_uses_unsigned_magnitude_jit() {
    let row = run_jit(SOURCE);
    assert_eq!(row, 0, "JIT failed at row {row}");
}
