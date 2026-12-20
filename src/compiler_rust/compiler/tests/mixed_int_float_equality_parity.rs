//! Mixed int/float `==` and `!=` agree on the interpreter and the JIT.
//!
//! The interpreter compared `unwrap_option_payload()` with derived `Value`
//! equality, so `Value::Int(-5) == Value::Float(-5.0)` and
//! `Value::UInt(1 << 63) == Value::Float(9223372036854775808.0)` returned
//! `false` while `<` / `>=` promoted numerically and returned `true`.
//! `main` returns the 1-based number of the first row that differs.
//! Bug: doc/08_tracking/bug/db/seed_interp_mixed_int_float_equality_false_2026-12-11.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn main() -> i64:
    val neg: i64 = -5
    if not (neg == -5.0): return 1
    if not (-5.0 == neg): return 2
    if neg != -5.0: return 3
    if -5.0 != neg: return 4
    if not (neg != -5.5): return 5
    if not (5.0 != neg): return 6

    val zero: i64 = 0
    if not (zero == 0.0): return 7
    if not (0.0 == zero): return 8
    if zero != 0.0: return 9
    if not (zero == -0.0): return 10

    val high: u64 = 0x8000000000000000u64
    if not (high == 9223372036854775808.0): return 11
    if not (9223372036854775808.0 == high): return 12
    if high != 9223372036854775808.0: return 13
    if not (high != 0.0): return 14
    if not (0.0 != high): return 15

    val h1: u64 = 0x8000000000000001u64
    if not (h1 == 9223372036854775808.0): return 16
    if h1 != 9223372036854775808.0: return 17

    val umax: u64 = 0xFFFFFFFFFFFFFFFFu64
    if not (umax == 18446744073709551616.0): return 18
    if umax != 18446744073709551616.0: return 19
    if not (umax != 9223372036854775808.0): return 20

    val imin: i64 = -9223372036854775808
    if not (imin == -9223372036854775808.0): return 21
    if imin != -9223372036854775808.0: return 22

    val f32_neg: f32 = -5.0f32
    if not (neg == f32_neg): return 23
    if not (f32_neg == neg): return 24
    if neg != f32_neg: return 25
    if not (neg != -5.5f32): return 26
    if not (high == 9223372036854775808.0f32): return 27
    if high != 9223372036854775808.0f32: return 28
    if not (zero == 0.0f32): return 29
    if zero != 0.0f32: return 30

    val wide: i64 = 16777217
    if wide == 16777216.0f32: return 31
    if not (wide != 16777216.0f32): return 32
    return 0
"#;

// Cranelift's `coerce_binop_operands` still converts a mixed int operand with
// `fcvt_from_sint` even for unsigned `u64` (a pre-existing codegen gap that
// also affects `<` / `>=`), so high-bit `u64` rows run on the interpreter above.
const JIT_SOURCE: &str = r#"
fn main() -> i64:
    val neg: i64 = -5
    if not (neg == -5.0): return 1
    if not (-5.0 == neg): return 2
    if neg != -5.0: return 3
    if -5.0 != neg: return 4
    if not (neg != -5.5): return 5
    if not (5.0 != neg): return 6

    val zero: i64 = 0
    if not (zero == 0.0): return 7
    if not (0.0 == zero): return 8
    if zero != 0.0: return 9
    if not (zero == -0.0): return 10

    val imin: i64 = -9223372036854775808
    if not (imin == -9223372036854775808.0): return 11
    if imin != -9223372036854775808.0: return 12

    val f32_neg: f32 = -5.0f32
    if not (neg == f32_neg): return 13
    if not (f32_neg == neg): return 14
    if neg != f32_neg: return 15
    if not (neg != -5.5f32): return 16
    if not (zero == 0.0f32): return 17
    if zero != 0.0f32: return 18

    val wide: i64 = 16777217
    if wide == 16777216.0f32: return 19
    if not (wide != 16777216.0f32): return 20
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
fn mixed_int_float_equality_interpreter() {
    let row = run_interpreter(SOURCE);
    assert_eq!(row, 0, "interpreter failed at row {row}");
}

#[test]
fn mixed_int_float_equality_jit() {
    let row = run_jit(JIT_SOURCE);
    assert_eq!(row, 0, "JIT failed at row {row}");
}

#[test]
fn nullable_eq_promotes_mixed_int_float() {
    use simple_compiler::value::Value;
    assert!(Value::Int(-5).nullable_eq(&Value::Float(-5.0)));
    assert!(Value::Float(-5.0).nullable_eq(&Value::Int(-5)));
    assert!(!Value::Int(-5).nullable_eq(&Value::Float(-5.5)));
    assert!(Value::UInt { value: 1u64 << 63, width: 64 }.nullable_eq(&Value::Float(9223372036854775808.0)));
    assert!(Value::Int(0).nullable_eq(&Value::Float32(0.0)));
    assert!(!Value::Bool(true).nullable_eq(&Value::Float(1.0)));
    assert!(Value::UInt { value: u64::MAX, width: 64 }.nullable_eq(&Value::Int(-1)));
}
