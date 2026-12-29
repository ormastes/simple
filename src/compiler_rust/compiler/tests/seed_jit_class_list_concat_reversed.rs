//! Regression and defense-in-depth tests for
//! `seed_jit_concat_of_reversed_class_list_crashes_2026-12-30`.
//!
//! 1. `HirType::Array` `.reverse()` and `.rev()` preserve the receiver array type
//!    in HIR (so `flat + ring(3).reverse()` lowers to `rt_array_concat`, never
//!    raw integer `BinOp::Add` on two heap pointers).
//! 2. `Array + any`, `any + Array`, and `any + any` route to `rt_any_add`, which
//!    dispatches `HeapObjectType::Array + HeapObjectType::Array` to
//!    `rt_array_concat`.
//! 3. `reverse()` keeps mutating `rt_reverse_mut` semantics while `rev()` and
//!    `reversed()` keep non-mutating copy semantics.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir::HirType;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn lower_hir(source: &str) -> hir::HirModule {
    let ast = Parser::new(source).parse().expect("source must parse");
    hir::lower(&ast).expect("source must lower to HIR")
}

fn lower_mir(source: &str) -> mir::MirModule {
    let hir_module = lower_hir(source);
    mir::lower_to_mir(&hir_module).expect("source must lower to MIR")
}

fn run_jit(source: &str) -> i64 {
    let mir_module = lower_mir(source);
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn call_count(function: &mir::MirFunction, callee: &str) -> usize {
    function
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == callee))
        .count()
}

#[test]
fn array_reverse_and_rev_preserve_array_type_and_lower_concat_to_rt_array_concat() {
    let source = r#"
class P:
    x: f64

fn ring(n: i64) -> [P]:
    var out: [P] = []
    for i in 0..n:
        out.push(P(x: i as f64))
    out

fn concat_reverse() -> [P]:
    var flat: [P] = []
    flat = flat + ring(3).reverse()
    flat

fn concat_rev() -> [P]:
    var flat: [P] = []
    flat = flat + ring(3).rev()
    flat

fn text_reverse(s: text) -> text:
    s.reverse()
"#;
    let hir_module = lower_hir(source);
    for name in ["concat_reverse", "concat_rev"] {
        let func = hir_module.functions.iter().find(|f| f.name == name).unwrap();
        assert!(
            matches!(hir_module.types.get(func.return_type), Some(HirType::Array { .. })),
            "{name} should return HirType::Array"
        );
    }

    let mir_module = lower_mir(source);
    for name in ["concat_reverse", "concat_rev"] {
        let func = mir_module.functions.iter().find(|f| f.name == name).unwrap();
        assert_eq!(
            call_count(func, "rt_array_concat"),
            1,
            "{name}: expected rt_array_concat call in MIR, got:\n{func:?}"
        );
    }
}

#[test]
fn mixed_array_and_any_add_routes_to_rt_any_add() {
    let source = r#"
fn add_arr_any(a: [i64], b: any) -> any:
    a + b

fn add_any_arr(a: any, b: [i64]) -> any:
    a + b
"#;
    let mir_module = lower_mir(source);
    for name in ["add_arr_any", "add_any_arr"] {
        let func = mir_module.functions.iter().find(|f| f.name == name).unwrap();
        assert_eq!(
            call_count(func, "rt_any_add"),
            1,
            "{name}: expected rt_any_add call in MIR, got:\n{func:?}"
        );
    }
}

#[test]
fn jit_executes_reversed_class_list_concat_and_any_array_add() {
    let source = r#"
class P:
    x: f64

fn ring(n: i64) -> [P]:
    var out: [P] = []
    for i in 0..n:
        out.push(P(x: i as f64))
    out

fn erase(v: any) -> any:
    v

fn main() -> i64:
    var flat: [P] = []
    flat = flat + ring(3).reverse()
    if flat.len() != 3: return 1
    if flat[0].x != 2.0: return 2
    if flat[1].x != 1.0: return 3
    if flat[2].x != 0.0: return 4

    var orig: [P] = ring(3)
    val c1 = orig.reversed()
    if orig[0].x != 0.0 or c1[0].x != 2.0: return 5
    val c2 = orig.rev()
    if orig[0].x != 0.0 or c2[0].x != 2.0: return 6
    val m = orig.reverse()
    if orig[0].x != 2.0 or m[0].x != 2.0: return 7

    val mixed_r: [P] = ring(2) + erase(ring(2).reverse())
    if mixed_r.len() != 4 or mixed_r[2].x != 1.0: return 8
    val mixed_l: [P] = erase(ring(2).reverse()) + ring(2)
    if mixed_l.len() != 4 or mixed_l[0].x != 1.0: return 9
    val both_any: any = erase(ring(2)) + erase(ring(2).reversed())
    val both: [P] = both_any
    if both.len() != 4 or both[2].x != 1.0: return 10

    val n = "123".reverse().to_i64()
    if n != 321: return 11
    0
"#;
    assert_eq!(run_jit(source), 0);
}
