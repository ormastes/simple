//! `char as <int>` in the seed Cranelift JIT must return the Unicode scalar
//! value for BOTH heap-string `char` literals (`val ch: char = 'A'`) and raw
//! integer-cast `char` values (`65 as char`), never a heap address and never
//! dereferencing a raw code point like `65` (`0x41`, low bits `TAG_HEAP`).
//! Bug: doc/08_tracking/bug/db/seed_jit_char_as_int_gives_address_2026-12-25.sdn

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

#[test]
fn char_literal_as_int_widths_return_code_point() {
    let src = r#"
fn main() -> i64:
    val ch: char = 'A'
    var ok = 0
    if (ch as i64) == 65:
        ok = ok + 1
    if (ch as u64) == 65u64:
        ok = ok + 2
    if (ch as i32) == 65i32:
        ok = ok + 4
    if (ch as u32) == 65u32:
        ok = ok + 8
    if (ch as i16) == 65i16:
        ok = ok + 16
    if (ch as u16) == 65u16:
        ok = ok + 32
    if (ch as i8) == 65i8:
        ok = ok + 64
    if (ch as u8) == 65u8:
        ok = ok + 128
    ok
"#;
    assert_eq!(run(src), 255);
}

#[test]
fn char_multibyte_and_nul_literals_as_int_return_code_point() {
    let src = r#"
fn main() -> i64:
    val accent: char = 'é'
    val hangul: char = '한'
    val emoji: char = '😀'
    val nul: char = "\0"
    var ok = 0
    if (accent as i64) == 233:
        ok = ok + 1
    if (accent as u8) == 233u8:
        ok = ok + 2
    if (hangul as i64) == 54620:
        ok = ok + 4
    if (emoji as i64) == 128512:
        ok = ok + 8
    if (nul as i64) == 0:
        ok = ok + 16
    ok
"#;
    assert_eq!(run(src), 31);
}

#[test]
fn raw_int_as_char_as_int_round_trips_without_deref() {
    let src = r#"
fn main() -> i64:
    val a: char = 65 as char
    val e: char = 233 as char
    val z: char = 0 as char
    val max_cp: char = 0x10FFFF as char
    val neg: char = (-7) as char
    var ok = 0
    if ((65 as char) as i64) == 65:
        ok = ok + 1
    if (a as i64) == 65:
        ok = ok + 2
    if (a as u8) == 65u8:
        ok = ok + 4
    if (a as i32) == 65i32:
        ok = ok + 8
    if (a as u32) == 65u32:
        ok = ok + 16
    if (e as i64) == 233:
        ok = ok + 32
    if (z as i64) == 0:
        ok = ok + 64
    if (max_cp as i64) == 0x10FFFF:
        ok = ok + 128
    if (neg as i64) == -7:
        ok = ok + 256
    ok
"#;
    assert_eq!(run(src), 511);
}

#[test]
fn char_param_accepts_both_literal_and_raw_scalar() {
    let src = r#"
fn code_of(c: char) -> i64:
    c as i64

fn main() -> i64:
    val lit: char = 'A'
    val lit_e: char = 'é'
    val raw: char = 65 as char
    val raw_e: char = 233 as char
    var ok = 0
    if code_of(lit) == 65:
        ok = ok + 1
    if code_of(raw) == 65:
        ok = ok + 2
    if code_of(lit_e) == 233:
        ok = ok + 4
    if code_of(raw_e) == 233:
        ok = ok + 8
    if code_of('A' as char) == 65:
        ok = ok + 16
    ok
"#;
    assert_eq!(run(src), 31);
}
