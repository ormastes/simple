//! `x.? == true` / `x.? == false` are nil-safe and match pure Simple on the
//! seed's JIT lane (the default `simple run` engine), not only the
//! interpreter. Owner decision 2026-11-09; bug
//! doc/08_tracking/bug/seed_optional_query_comparison_divergence_2026-08-16.md.
//!
//! Expected bits come from the native stage2 (pure Simple) probe of the same
//! program on 2026-11-09: nil -> neither literal, present text -> neither,
//! `bool?` false -> `== false`, `bool?` true -> `== true`.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn main() -> i64:
    val a: text? = nil
    val b: text? = "x"
    val c: bool? = false
    val d: bool? = true
    val e: bool? = nil
    var bits = 0
    if a.? == false: bits = bits + 1
    if a.? == true: bits = bits + 2
    if b.? == false: bits = bits + 4
    if b.? == true: bits = bits + 8
    if c.? == false: bits = bits + 16
    if c.? == true: bits = bits + 32
    if d.? == false: bits = bits + 64
    if d.? == true: bits = bits + 128
    if e.? == false: bits = bits + 256
    if e.? == true: bits = bits + 512
    if c.? != false: bits = bits + 1024
    if e.? != true: bits = bits + 2048
    if false == c.?: bits = bits + 4096
    return bits
"#;

const PURE_SIMPLE_BITS: i64 = 16 + 128 + 2048 + 4096;

fn run_interpreter(program: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{program}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit(program: &str) -> i64 {
    let ast = Parser::new(program).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn exists_check_bool_compare_matches_pure_simple_on_jit() {
    assert_eq!(run_jit(SOURCE), PURE_SIMPLE_BITS);
}

#[test]
fn exists_check_bool_compare_matches_pure_simple_on_interpreter() {
    assert_eq!(run_interpreter(SOURCE), PURE_SIMPLE_BITS);
}

/// `.?` written into a `bool` field is the presence test on both lanes. The
/// JIT stored the `T?` value, so an absent operand read back as `true`.
/// doc/08_tracking/bug/db/stage2_dotq_presence_value_is_nil_sentinel_2026-11-03.sdn
const FIELD_SOURCE: &str = r#"
class Holder:
    flag: bool = false
    on: bool = true

struct Pair:
    a: bool
    b: bool?

fn main() -> i64:
    val n: text? = nil
    val y: text? = "x"
    var c = Holder(flag: n.?, on: y.?)
    var bits = 0
    if c.flag: bits = bits + 1
    if c.on: bits = bits + 2
    c.flag = y.?
    c.on = n.?
    if c.flag: bits = bits + 4
    if c.on: bits = bits + 8
    val p = Pair(n.?, nil)
    if p.a: bits = bits + 16
    return bits
"#;

#[test]
fn exists_check_into_bool_field_is_presence_on_both_lanes() {
    assert_eq!(run_interpreter(FIELD_SOURCE), 2 + 4);
    assert_eq!(run_jit(FIELD_SOURCE), 2 + 4);
}
