//! Trait-dispatched calls with `f32` arguments and return values use the
//! uniform I64 ABI on the Cranelift JIT, matching the interpreter.
//!
//! Bug: doc/08_tracking/bug/cranelift_trait_f32_arg_wrong_2026-12-09.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
trait Shape:
    fn area(s: f32) -> f32
struct Sqr:
    w: f32
impl Shape for Sqr:
    fn area(s: f32) -> f32:
        self.w * self.w * s
fn use_shape(s: Shape, k: f32) -> f32:
    s.area(k)
fn main() -> i64:
    val g: f32 = 1.25
    val sq = Sqr(w: 1.5)
    if (sq.area(2.0) as f64) != 4.5: return 1
    if (use_shape(sq, g) as f64) != 2.8125: return 2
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
fn trait_f32_dispatch_interpreter() {
    let row = run_interpreter(SOURCE);
    assert_eq!(row, 0, "interpreter failed at row {row}");
}

#[test]
fn trait_f32_dispatch_jit() {
    let row = run_jit(SOURCE);
    assert_eq!(row, 0, "JIT failed at row {row}");
}
