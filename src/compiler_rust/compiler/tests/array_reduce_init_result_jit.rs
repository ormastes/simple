//! `arr.reduce(init, f)` / `arr.fold(init, f)` on a boxed array: the scalar
//! `init` must reach `rt_array_reduce` as a tagged RuntimeValue and the result
//! must be typed and unboxed as the init's scalar type, like the interpreter.
//! The init used to cross raw (5.0 read as the int 577164439745200128; an int
//! 10 read as a different word) and the result was typed `any`, so
//! `val s: f64 = [0.0, 0.5, 11.0].reduce(0.0, ...)` bound the float box's
//! pointer bits (0.0). Ints and floats alike.
//! doc/08_tracking/bug/array_reduce_f64_returns_box_bits_native_2026-12-01.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

// `main` returns the i32 exit-code slot: each check contributes one bit.

#[test]
fn f64_reduce_sum_product_and_init() {
    let src = r#"
fn main() -> i64:
    val e: [f64] = [0.0, 0.5, 11.0]
    val s: f64 = e.reduce(0.0, \acc, x: acc + x)
    val p: f64 = e.reduce(1.0, \acc, x: acc * (x + 1.0))
    val i: f64 = e.reduce(5.0, \acc, x: acc)
    var r = 0
    if s == 11.5:
        r = r + 1
    if p == 18.0:
        r = r + 2
    if i == 5.0:
        r = r + 4
    r
"#;
    assert_eq!(run(src), 7);
}

#[test]
fn f64_reduce_empty_keeps_init_and_negative_zero() {
    let src = r#"
fn main() -> i64:
    val none: [f64] = []
    val a: f64 = none.reduce(2.5, \acc, x: acc + x)
    val nz: f64 = none.reduce(-0.0, \acc, x: acc + x)
    var r = 0
    if a == 2.5:
        r = r + 1
    if 1.0 / nz < 0.0:
        r = r + 2
    r
"#;
    assert_eq!(run(src), 3);
}

#[test]
fn f64_reduce_nan_inf_nested_and_capture() {
    let src = r#"
fn main() -> i64:
    val inf = 1.0 / 0.0
    val nan = 0.0 / 0.0
    val wi: [f64] = [1.0, inf]
    val wn: [f64] = [1.0, nan]
    val si: f64 = wi.reduce(0.0, \acc, x: acc + x)
    val sn: f64 = wn.reduce(0.0, \acc, x: acc + x)
    val m: [[f64]] = [[1.0, 2.0], [0.25]]
    val t: f64 = m.reduce(0.0, \acc, row: acc + row.reduce(0.0, \a, x: a + x))
    val y = 2.0
    val c: f64 = wi.reduce(0.0, \acc, x: acc + y)
    var r = 0
    if si == inf:
        r = r + 1
    if sn != sn:
        r = r + 2
    if t == 3.25:
        r = r + 4
    if c == 4.0:
        r = r + 8
    r
"#;
    assert_eq!(run(src), 15);
}

#[test]
fn f32_reduce_keeps_f32_result() {
    let src = r#"
fn main() -> i64:
    val g: [f32] = [1.5, 2.5]
    val z: f32 = 0.0
    val s: f32 = g.reduce(z, \acc, x: acc + x)
    val want: f32 = 4.0
    if s == want:
        return 1
    0
"#;
    assert_eq!(run(src), 1);
}

#[test]
fn i64_reduce_and_fold_from_nonzero_init() {
    let src = r#"
fn main() -> i64:
    val n: [i64] = [1, 2, 3]
    val a: i64 = n.reduce(10, \acc, x: acc + x)
    val b: i64 = n.fold(100, \acc, x: acc - x)
    a + b
"#;
    assert_eq!(run(src), 110);
}

// Second item: an `any` holding NaN compared through ONE handle. The runtime
// identity fast path (`a.to_raw() == b.to_raw()`) answered equal before the
// float rule ran, so `a == a` was true and `[a].contains(a)` found it, while
// the interpreter and `nan == nan` say false.
#[test]
fn any_held_nan_never_equals_its_own_handle() {
    let src = r#"
fn hold(v: any) -> any:
    v

fn main() -> i64:
    val a = hold(0.0 / 0.0)
    val one = hold(1.0)
    val xs = [a, 1.0]
    var r = 0
    if not xs.contains(a):
        r = r + 1
    if a != a:
        r = r + 2
    if xs.index_of(a) == -1:
        r = r + 4
    if one == one:
        r = r + 8
    r
"#;
    assert_eq!(run(src), 15);
}

// A lambda's param locals are dropped after its body, so their indices can lie
// past the enclosing function's local table; the backends then inferred an
// "implicit param slot" and shifted every local onto its neighbour's variable.
// Each program below ends with the lambda's indices above the last real local.
#[test]
fn f64_local_after_reduce_lambda_keeps_its_slot() {
    let src = r#"
fn main() -> i64:
    val e: [f64] = [0.0, 0.5, 11.0]
    val s: f64 = e.reduce(0.0, \acc, x: x)
    if s + 1.0 == 12.0:
        return 1
    0
"#;
    assert_eq!(run(src), 1);
}

#[test]
fn array_local_after_f32_reduce_lambda_keeps_its_slot() {
    let src = r#"
fn main() -> i64:
    val z: f32 = 0.0
    val g: [f32] = [1.5, 2.5]
    val gs: f32 = g.reduce(z, \acc, x: acc + x)
    var n: [i64] = [1, 2, 3]
    val r: i64 = n.reduce(10, \a, b: a + b)
    r
"#;
    assert_eq!(run(src), 16);
}
