//! Regression tests for W2 Rust-seed JIT P2 fixes:
//! 1. `seed_jit_prints_optional_number_element_with_wrapper_2026-12-26`
//! 2. `seed_jit_read_of_boxed_integer_gives_address_bits_2026-12-25`
//! 3. `seed_jit_u64_tuple_slot_shifts_signed_2026-12-25`

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

fn run_interpreter(src: &str) -> String {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("parse (interpreter)");
    rt_capture_stdout_start();
    let res = interpreter::evaluate_module(&module.items);
    let out = rt_capture_stdout_stop();
    res.expect("interpreter run");
    out
}

fn run_jit_stdout(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse (JIT)");
    let hir_module = hir::lower(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR compile");
    rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("main executes") };
    let out = rt_capture_stdout_stop();
    assert_eq!(rc, 0, "JIT main returned non-zero {rc}; stdout={out:?}");
    out
}

#[test]
fn optional_element_print_seed_jit_repro() {
    let src = r#"
fn main() -> i64:
    val o: [i64?] = [1, nil]
    val held = o[0]
    val t: [text?] = ["a", nil]
    print "{o[0]} {o[1]} {held} {t[0]} {t[1]}"
    0
"#;
    let interp = run_interpreter(src);
    assert_eq!(interp.trim(), "1 nil 1 a nil");
    let jit = run_jit_stdout(src);
    assert_eq!(jit.trim(), "1 nil 1 a nil");
}

#[test]
fn optional_number_elements_index_loop_local_param_and_some_wrapper() {
    let src = r#"
fn show_param(xs: [i64?]):
    print "param:{xs[0]}:{xs[1]}"
    for x in xs:
        print "pfor:{x}"

fn show_any(x: any) -> text:
    "{x}"

fn main() -> i64:
    val oi: [i64?] = [1, nil]
    val held = oi[0]
    val held_nil = oi[1]
    val held2 = held
    print "idx:{oi[0]}:{oi[1]}:{held}:{held_nil}:{held2}"
    for x in oi:
        val y = x
        print "for:{x}:{y}"
    show_param(oi)
    print "any:{show_any(oi[0])}:{show_any(oi[1])}"

    val of: [f64?] = [1.5, nil]
    val ob: [bool?] = [false, nil]
    val ou: [u64?] = [18446744073709551615u64, nil]
    print "other:{of[0]}:{of[1]}:{ob[0]}:{ob[1]}:{ou[0]}:{ou[1]}"
    for f in of:
        print "ffor:{f}"

    val ws: [i64?] = [Some(1), nil]
    val wsf: [f64?] = [Some(1.5), nil]
    print "wrapped:{ws[0]}:{ws[1]}:{wsf[0]}:{wsf[1]}"
    0
"#;
    let expected = "\
idx:1:nil:1:nil:1
for:1:1
for:nil:nil
param:1:nil
pfor:1
pfor:nil
any:1:nil
other:1.5:nil:false:nil:18446744073709551615:nil
ffor:1.5
ffor:nil
wrapped:Option::Some(1):nil:Option::Some(1.5):nil";
    let interp = run_interpreter(src);
    assert_eq!(interp.trim(), expected, "interpreter oracle mismatch");
    let jit = run_jit_stdout(src);
    assert_eq!(jit.trim(), expected, "JIT mismatch");
}

#[test]
fn boxed_integer_read_repro_and_struct_u8_field() {
    let src = r#"
struct H:
    items: [u8]

fn put(xs: list, v: any):
    xs.push(v)

fn at(xs: [u32], i: i64) -> i64:
    xs[i] as i64

fn atb(xs: [u8], i: i64) -> i64:
    xs[i] as i64

fn sum_u32_loop(xs: [u32]) -> i64:
    var i = 0
    var acc = 0
    while i < xs.len():
        acc = acc + (xs[i] as i64)
        i = i + 1
    acc

fn sum_u8_loop(xs: [u8]) -> i64:
    var i = 0
    var acc = 0
    while i < xs.len():
        acc = acc + (xs[i] as i64)
        i = i + 1
    acc

fn main() -> i64:
    val x: any = 18446744073709551615u64
    val w: any = 2305843009213693951
    var a: [u32] = []
    put(a, x)
    put(a, w)
    print "u32 {at(a, 0)} {at(a, 1)}"
    var b: [u8] = [9u8]
    put(b, x)
    put(b, w)
    b[0] = x
    b.insert(0, x)
    print "u8 {atb(b, 0)} {atb(b, 1)} {atb(b, 2)} {atb(b, 3)}"
    var g: [u8] = []
    put(g, x)
    put(g, w)
    print "u8 empty {atb(g, 0)} {atb(g, 1)}"
    var h = H(items: [])
    put(h.items, x)
    put(h.items, w)
    print "struct u8 {atb(h.items, 0)} {atb(h.items, 1)}"
    print "loops {sum_u32_loop(a)} {sum_u8_loop(h.items)}"
    0
"#;
    let expected = "\
u32 4294967295 4294967295
u8 255 255 255 255
u8 empty 255 255
struct u8 255 255
loops 8589934590 510";
    let jit = run_jit_stdout(src);
    assert_eq!(jit.trim(), expected);
}

#[test]
fn u64_tuple_slot_shift_right_and_unsigned_ops() {
    let src = r#"
fn bound(a: u64) -> i64:
    val t = (a, 1u64)
    (t.0 >> 60u64) as i64

fn direct(a: u64) -> i64:
    ((a, 1u64).0 >> 60u64) as i64

fn declared(a: u64) -> i64:
    val t: (u64, u64) = (a, 1u64)
    (t.0 >> 60u64) as i64

fn mixed(a: u64) -> i64:
    val t = ("tag", a)
    (t.1 >> 60u64) as i64

fn nested(a: u64) -> i64:
    val t = ((a, 1u64), 2u64)
    (t.0.0 >> 63u64) as i64

fn div_mod_cmp(a: u64) -> i64:
    val t = (a, 2u64)
    val q = t.0 / t.1
    val r = t.0 % 16u64
    val gt = if t.0 > 1u64: 1 else: 0
    if q == 9223372036854775807u64 and r == 15u64 and gt == 1: 1 else: 0

fn narrow_params(a: i32, b: i32) -> i64:
    val t = (a, b)
    (t.0 + t.1) as i64

fn narrow_literals() -> i64:
    val t = (2147483647i32, 1i32)
    (t.0 + t.1) as i64

fn main() -> i64:
    val top = 18446744073709551615u64
    print "{bound(top)} {direct(top)} {declared(top)} {narrow_params(2147483647i32, 1i32)} {narrow_literals()}"
    print "{mixed(top)} {nested(top)} {div_mod_cmp(top)}"
    0
"#;
    let jit = run_jit_stdout(src);
    assert_eq!(jit.trim(), "15 15 15 -2147483648 -2147483648\n15 1 1");
}
