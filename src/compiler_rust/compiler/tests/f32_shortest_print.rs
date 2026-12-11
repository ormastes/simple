//! BUG-NATIVE-F32-INTERP-WIDENED-DIGITS-20261209: the Rust seed's print,
//! interpolation and `.to_string()` paths boxed an `f32` via `BoxFloat`
//! (widening it to `f64`) and printed the widened double's digits
//! (`0.20000000298023224` instead of `0.2`). They now call
//! `rt_raw_f32_to_string`, which renders the shortest round-trip `f32` text.
//! The tree-walking interpreter also narrows `f32` slots, parameters, returns
//! and assignments to `Value::Float32` and narrows `f32` math results.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn lower_mir(source: &str) -> mir::MirModule {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    mir::lower_to_mir(&hir_module).expect("source must lower to MIR")
}

fn jit_run(source: &str) -> i64 {
    let mir_module = lower_mir(source);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn interp_run(source: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let ast = Parser::new(&format!("{source}\nmain = main()\n"))
        .parse()
        .expect("source must parse");
    interpreter::evaluate_module(&ast.items)
        .map(i64::from)
        .expect("interpreter main must execute")
}

#[test]
fn f32_print_interpolation_and_to_string_bypass_box_float() {
    let mir_module = lower_mir(
        "fn main() -> i64:\n    val x: f32 = 0.1\n    print x\n    print \"{x}\"\n    val s = x.to_string()\n    if s == \"0.1\": return 1\n    0\n",
    );
    let main_fn = mir_module
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main lowered");
    let mut raw_f32_calls = 0;
    for block in &main_fn.blocks {
        for inst in &block.instructions {
            assert!(
                !matches!(inst, mir::MirInst::BoxFloat { .. }),
                "f32 stringification must not BoxFloat (widen to f64): {inst:?}"
            );
            if let mir::MirInst::Call { target, .. } = inst {
                if target.name() == "rt_raw_f32_to_string" {
                    raw_f32_calls += 1;
                }
            }
        }
    }
    assert_eq!(
        raw_f32_calls, 3,
        "print, interpolation and to_string each render via rt_raw_f32_to_string"
    );
}

#[test]
fn jit_f32_prints_shortest_roundtrip_digits_and_keeps_f64_digits() {
    let src = r#"
fn twice(x: f32) -> f32:
    x + x

fn twice64(x: f64) -> f64:
    x + x

fn main() -> i64:
    val a: f32 = 0.1
    if "{twice(a)}" != "0.2": return 1
    if "{a}" != "0.1": return 2
    if a.to_string() != "0.1": return 3
    if "{1.25f32.sqrt()}" != "1.118034": return 4
    if "{sqrt(1.25f32)}" != "1.118034": return 5
    var neg: f32 = 0.0
    for i in 0..13:
        neg = neg - 0.05
    if "{neg}" != "-0.6500001": return 6
    if "{1.5f32}" != "1.5": return 7
    if "{7.0f32}" != "7.0": return 8
    if "{-0.0f32}" != "-0.0": return 9
    if "{a as f64}" != "0.10000000149011612": return 10
    if "{0.1f64 + 0.2f64}" != "0.30000000000000004": return 11
    if "{twice64(0.1f64)}" != "0.2": return 12
    1
"#;
    assert_eq!(jit_run(src), 1);
}

#[test]
fn interpreter_f32_arithmetic_and_math_round_to_f32() {
    let src = r#"
fn root(x: f32) -> f32:
    x.sqrt()

fn main() -> i64:
    val cancel: f32 = 0.1f32 + 0.2f32 - 0.3f32
    if cancel != 0.0f32: return 1
    if (root(1.25) as f64) != 1.1180340051651: return 2
    if ((1.25.sqrt() as f32) as f64) != 1.1180340051651: return 3
    if ((1.25f32.sin()) as f64) != (((1.25f32 as f64).sin()) as f32) as f64: return 4
    if ((0.1f32.sin()) as f64) != (((0.1f32 as f64).sin()) as f32) as f64: return 5
    var acc_untyped: f32 = 0.0
    var acc_typed: f32 = 0.0
    for i in 0..13:
        acc_untyped = acc_untyped + 0.05
        acc_typed = acc_typed + 0.05f32
    if acc_untyped != acc_typed: return 6
    if (acc_untyped as f64) != 0.6500000953674316: return 7
    val narrowed: f32 = 1.23456789 + 0.0
    if (narrowed as f64) != 1.2345678806304932: return 8
    1
"#;
    assert_eq!(jit_run(src), 1, "JIT f32 arithmetic");
    assert_eq!(interp_run(src), 1, "interpreter f32 arithmetic must match JIT");
}
