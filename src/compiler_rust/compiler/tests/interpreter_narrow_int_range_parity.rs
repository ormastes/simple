//! Seed AST interpreter E1003 narrow-integer literal range parity (TODO 1147 Wave 2).

use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

fn eval_ast(src: &str) -> Result<i32, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let ast = simple_parser::Parser::new(src).parse().expect("parse");
    interpreter::evaluate_module(&ast.items).map_err(|e| e.to_string())
}

fn eval_module(src: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| e.to_string())
}

fn assert_e1003(src: &str, expected_type: &str) {
    for (label, res) in [("ast", eval_ast(src)), ("module", eval_module(src))] {
        let err = res.unwrap_err_or_else(|| panic!("[{label}] expected E1003 for {expected_type}, got Ok:\n{src}"));
        assert!(
            err.contains("E1003") && err.contains(&format!("is out of range for {expected_type}")),
            "[{label}] expected E1003 for {expected_type}, got: {err}\nsource:\n{src}"
        );
    }
}

trait ResultExt<T, E> {
    fn unwrap_err_or_else(self, f: impl FnOnce() -> E) -> E;
}

impl<T, E> ResultExt<T, E> for Result<T, E> {
    fn unwrap_err_or_else(self, f: impl FnOnce() -> E) -> E {
        match self {
            Ok(_) => f(),
            Err(e) => e,
        }
    }
}

#[test]
fn seed_interpreter_accepts_valid_narrow_int_boundaries_and_exemptions() {
    let src = r#"
val MIN32: i32 = -2147483648
val MAX32: i32 = 2147483647

struct Meter:
    value: i64

impl Meter:
    static fn make(narrow: u8) -> Meter:
        Meter(value: narrow as i64)
    fn add_pair(wide: u16, narrow: u8) -> i64:
        (wide as i64) + (narrow as i64)

struct OverrideDefault:
    n: u8 = 256

fn take_u8(x: u8) -> i64:
    x as i64

fn ret_i8() -> i8:
    -128

fn wide_i64() -> i64:
    3000000000

fn main() -> i64:
    val u_lo: u8 = 0
    val u_hi: u8 = 255
    val i_lo: i8 = -128
    val i_hi: i8 = 127
    val s16_lo: i16 = -32768
    val s16_hi: i16 = 32767
    val u16_hi: u16 = 65535
    val u32_hi: u32 = 4294967295
    val cast_ok: i32 = 0xFFFF0000 as i32
    val sfx_u8: u8 = 10u8
    val sfx_i32: i32 = 10i32
    val opt_ok: u8? = 255
    val opt_some: u8? = Some(0)
    var arr: [u8] = [0, 255]
    arr[0] = 255
    var x: i8 = 127
    x -= 200
    var xs = [0 as u8]
    xs[0] = 256
    var computed_i32: i32 = wide_i64()
    val ov = OverrideDefault(n: 7)
    val m = Meter.make(255)
    val r1 = take_u8(255)
    val r2 = m.add_pair(1024, 0)
    val r3 = (ret_i8() as i64) + (MIN32 as i64) + (MAX32 as i64)
    val sum = (u_lo as i64) + (u_hi as i64) + (i_lo as i64) + (i_hi as i64)
        + (s16_lo as i64) + (s16_hi as i64) + (u16_hi as i64) + (u32_hi as i64)
        + (cast_ok as i64) + (sfx_u8 as i64) + (sfx_i32 as i64)
        + (opt_ok.unwrap() as i64) + (opt_some.unwrap() as i64)
        + (arr[0] as i64) + (x as i64) + (xs[0] as i64)
        + (computed_i32 as i64) + (ov.n as i64) + m.value + r1 + r2 + r3
    if sum != 0:
        return 42
    42
"#;
    assert_eq!(eval_ast(src), Ok(42));
    assert_eq!(eval_module(src), Ok(42));
}

#[test]
fn seed_interpreter_rejects_out_of_range_let_and_const_literals() {
    assert_e1003("fn main() -> i64:\n    val y: i32 = 5000000000\n    0\n", "i32");
    assert_e1003("val BIG: i32 = 5000000000\nfn main() -> i64:\n    0\n", "i32");
    assert_e1003("fn main() -> i64:\n    val b: u8 = 300\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val n: u8 = -1\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val s: i8 = 128\n    0\n", "i8");
    assert_e1003("fn main() -> i64:\n    val u: i8 = -129\n    0\n", "i8");
    assert_e1003("fn main() -> i64:\n    val s16: i16 = 32768\n    0\n", "i16");
    assert_e1003("fn main() -> i64:\n    val u16v: u16 = 65536\n    0\n", "u16");
    assert_e1003("fn main() -> i64:\n    val u32v: u32 = -1\n    0\n", "u32");
    assert_e1003("fn main() -> i64:\n    val cb: fn(i64) -> u8 = \\x: 256\n    0\n", "u8");
}

#[test]
fn seed_interpreter_rejects_out_of_range_optional_and_array_literals() {
    assert_e1003("fn main() -> i64:\n    val o: u8? = 300\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val o2: u8? = Some(-1)\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val o3: Option<u8> = Some(300)\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val a: [u8] = [300]\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    val a2: [u8] = [300; 2]\n    0\n", "u8");
}

#[test]
fn seed_interpreter_rejects_out_of_range_call_args_and_returns() {
    assert_e1003("fn f(x: u8) -> i64:\n    0\nfn main() -> i64:\n    f(300)\n", "u8");
    assert_e1003("fn f(x: u8) -> i64:\n    0\nfn main() -> i64:\n    f(x: -1)\n", "u8");
    assert_e1003("fn f(x: u8?) -> i64:\n    0\nfn main() -> i64:\n    f(Some(300))\n", "u8");
    assert_e1003("fn f(x: u8 = 256) -> i64:\n    0\nfn main() -> i64:\n    f()\n", "u8");
    assert_e1003(
        "struct Meter:\n    v: i64\nimpl Meter:\n    static fn make(n: u8) -> Meter:\n        Meter(v: 0)\n    fn sample(wide: u16, narrow: u8) -> i64:\n        0\nfn main() -> i64:\n    val m = Meter.make(255)\n    m.sample(narrow: 256, wide: 1024)\n",
        "u8",
    );
    assert_e1003(
        "struct Meter:\n    v: i64\nimpl Meter:\n    static fn make(n: u8) -> Meter:\n        Meter(v: 0)\nfn main() -> i64:\n    val m = Meter.make(256)\n    0\n",
        "u8",
    );
    assert_e1003("fn bad_tail() -> i8:\n    128\nfn main() -> i64:\n    bad_tail() as i64\n", "i8");
    assert_e1003("fn bad_ret() -> i8:\n    return -129\nfn main() -> i64:\n    bad_ret() as i64\n", "i8");
    assert_e1003(
        "fn bad_if(c: bool) -> u8:\n    if c:\n        300\n    else:\n        0\nfn main() -> i64:\n    bad_if(false) as i64\n",
        "u8",
    );
}

#[test]
fn seed_interpreter_rejects_out_of_range_assign_and_struct_init() {
    assert_e1003("fn main() -> i64:\n    var x: i8 = 0\n    x = 128\n    0\n", "i8");
    assert_e1003("var G_BYTE: u8 = 0\nfn main() -> i64:\n    G_BYTE = 256\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    var arr: [u8] = [0]\n    arr[0] = -1\n    0\n", "u8");
    assert_e1003("fn main() -> i64:\n    var arr: [u8] = [0]\n    arr = [257]\n    0\n", "u8");
    assert_e1003("struct Box:\n    n: u8\nfn main() -> i64:\n    var b = Box(n: 0)\n    b.n = 256\n    0\n", "u8");
    assert_e1003("struct Bucket:\n    bytes: [u8]\nfn main() -> i64:\n    var b = Bucket(bytes: [0])\n    b.bytes[0] = 258\n    0\n", "u8");
    assert_e1003("struct Box:\n    n: u8\nfn main() -> i64:\n    val b = Box(n: 256)\n    0\n", "u8");
    assert_e1003("struct Box:\n    n: u8\nfn main() -> i64:\n    val b = Box(256)\n    0\n", "u8");
    assert_e1003("struct BadDefault:\n    n: u8 = 256\nfn main() -> i64:\n    val b = BadDefault()\n    0\n", "u8");
}
