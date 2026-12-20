//! A tail `match` whose arms mix an `f32` payload binding and an unsuffixed
//! float literal (`F64`) returns the right value on the interpreter and JIT.
//!
//! Bug: doc/08_tracking/bug/cranelift_f32_enum_payload_zero_2026-12-10.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
enum E:
    A(f32)
    B

fn pay(e: E) -> f32:
    match e:
        E.A(v): v
        E.B: 0.5

fn main() -> i64:
    val g: f32 = 1.25
    if (pay(E.A(g)) as f64) != 1.25: return 1
    if (pay(E.B) as f64) != 0.5: return 2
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
fn f32_tail_match_merge_interpreter() {
    let row = run_interpreter(SOURCE);
    assert_eq!(row, 0, "interpreter failed at row {row}");
}

#[test]
fn f32_tail_match_merge_jit() {
    let row = run_jit(SOURCE);
    assert_eq!(row, 0, "JIT failed at row {row}");
}
