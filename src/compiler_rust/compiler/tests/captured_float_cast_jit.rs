//! Captured `f64`/`f32` values keep their float representation inside an
//! outlined Cranelift lambda body, so `.to_int()` and `as i64` convert the
//! value rather than returning the IEEE-754 bits.
//!
//! Bug: doc/08_tracking/bug/captured_f64_lambda_to_int_jit_bits_cranelift_value_2026-12-09.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn main() -> i64:
    val cap = -8.7
    val cl = \z: cap.to_int() + z
    if cl(1) != -7: return 1
    val cl2 = \z: (cap as i64) + z
    if cl2(1) != -7: return 2
    val cap32: f32 = 2.75
    val cl3 = \z: cap32.to_int() + z
    if cl3(4) != 6: return 3
    val cl4 = \z: (cap32 as i64) + z
    if cl4(4) != 6: return 4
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
fn captured_float_cast_interpreter() {
    let row = run_interpreter(SOURCE);
    assert_eq!(row, 0, "interpreter failed at row {row}");
}

#[test]
fn captured_float_cast_jit() {
    let row = run_jit(SOURCE);
    assert_eq!(row, 0, "JIT failed at row {row}");
}
