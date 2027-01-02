//! Parity test for `native_float_into_declared_integer_keeps_fraction_2026_12_31`
//! on the Rust seed's HIR->MIR->Cranelift JIT and tree-walking interpreter.
//!
//! Previously `val direct: i64 = f` wrapped the initializer in an explicit cast
//! in `stmt_lowering.rs`, while `later = f` (assignment to an integer-typed
//! local, global, field, or i64/u64 array element) omitted the cast so the JIT
//! stored `f` with `ty = F64` into `later`'s `I64` slot and read back `0`.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
var G_LATER: i64 = 0

class BoxedInt:
    n: i64

fn min2(a: f64, b: f64) -> f64:
    var m = a
    if b < m:
        m = b
    m

fn min2_f32(a: f32, b: f32) -> f32:
    var m: f32 = a
    if b < m:
        m = b
    m

fn check_repro_direct() -> i64:
    val f = min2(41.7, 35.87)
    val direct: i64 = f
    direct

fn check_repro_later() -> i64:
    val f = min2(41.7, 35.87)
    var later: i64 = 0
    later = f
    later

fn check_repro_scaled() -> i64:
    val f = min2(41.7, 35.87)
    val scaled: i64 = f * 255.0
    scaled

fn check_assign_negative_i64() -> i64:
    val neg = min2(-10.2, -35.87)
    var later: i64 = 0
    later = neg
    later

fn check_assign_f32_into_i64() -> i64:
    val f32_v: f32 = min2_f32(41.5 as f32, -35.75 as f32)
    var later: i64 = 0
    later = f32_v
    later

fn check_assign_u64_saturates_negative() -> i64:
    val neg = min2(-10.2, -35.87)
    var u: u64 = 99
    u = neg
    u as i64

fn check_assign_i8_saturates_high() -> i64:
    val f = min2(400.0, 300.7)
    var b: i8 = 0
    b = f
    b as i64

fn check_assign_u8_saturates_high() -> i64:
    val f = min2(400.0, 300.7)
    var b: u8 = 0
    b = f
    b as i64

fn check_assign_i32() -> i64:
    val neg = min2(-10.2, -35.87)
    var v: i32 = 0
    v = neg
    v as i64

fn check_assign_global_field_and_array() -> i64:
    val f = min2(41.7, 35.87)
    G_LATER = f
    var holder = BoxedInt(n: 0)
    holder.n = f * 2.0
    var xs: [i64] = [0]
    xs[0] = f + 1.0
    G_LATER * 1000 + holder.n * 10 + xs[0]

fn main() -> i64:
    if check_repro_direct() != 35: return 1
    if check_repro_later() != 35: return 2
    if check_repro_scaled() != 9146: return 3
    if check_assign_negative_i64() != -35: return 4
    if check_assign_f32_into_i64() != -35: return 5
    if check_assign_u64_saturates_negative() != 0: return 6
    if check_assign_i8_saturates_high() != 127: return 7
    if check_assign_u8_saturates_high() != 255: return 8
    if check_assign_i32() != -35: return 9
    if check_assign_global_field_and_array() != (35 * 1000 + 71 * 10 + 36): return 10
    return 0
"#;

const ROWS: &[(&str, i64)] = &[
    ("check_repro_direct", 35),
    ("check_repro_later", 35),
    ("check_repro_scaled", 9146),
    ("check_assign_negative_i64", -35),
    ("check_assign_f32_into_i64", -35),
    ("check_assign_u64_saturates_negative", 0),
    ("check_assign_i8_saturates_high", 127),
    ("check_assign_u8_saturates_high", 255),
    ("check_assign_i32", -35),
    ("check_assign_global_field_and_array", 35 * 1000 + 71 * 10 + 36),
];

#[test]
fn jit_float_into_declared_integer_binding_and_assign_truncates() {
    let ast = Parser::new(SOURCE).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("module must JIT-compile");
    for (name, want) in ROWS {
        let got = unsafe { jit.call_i64_void(name).expect("function must execute") };
        assert_eq!(got, *want, "{name}: JIT produced {got}, expected {want}");
    }
}

#[test]
fn interpreter_float_into_declared_integer_binding_and_assign_truncates() {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let full = format!("{SOURCE}\nmain = main()\n");
    let module = Parser::new(&full).parse().expect("source must parse for interpreter");
    let status = interpreter::evaluate_module(&module.items).expect("source must run in interpreter");
    assert_eq!(status, 0, "interpreter failed at check index {status}");
}
