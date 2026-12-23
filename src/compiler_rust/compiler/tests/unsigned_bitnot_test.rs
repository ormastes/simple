use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::mir;
use simple_parser::Parser;

fn run_interp(source: &str) -> i32 {
    let mut parser = Parser::new(source);
    let module = parser.parse().expect("parse");
    evaluate_module(&module.items).expect("interp")
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let mir = mir::lower_to_mir(&hir).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift");
    jit.compile_module(&mir).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute main") }
}

const PROBE_FNS: &str = r#"
fn wide(a: u32) -> i64:
    (~a) as i64

fn stored(a: u32) -> i64:
    val b: u32 = ~a
    b as i64

fn masked(a: u32) -> i64:
    ((~a) & 255u32) as i64

fn same(a: u32) -> bool:
    ~a == 4294967295u32

fn shifted(a: u32) -> i64:
    ((~a) >> 4u32) as i64

fn ret(a: u32) -> u32:
    ~a

fn wide8(a: u8) -> i64:
    (~a) as i64

fn wide16(a: u16) -> i64:
    (~a) as i64

fn wide64(a: u64) -> i64:
    ((~a) >> 60u64) as i64

fn signed32(a: i32) -> i64:
    (~a) as i64

fn check_all() -> i64:
    if wide(0u32) != 4294967295:
        return 1
    if stored(0u32) != 4294967295:
        return 2
    if masked(0u32) != 255:
        return 3
    if not same(0u32):
        return 4
    if shifted(0u32) != 268435455:
        return 5
    if (ret(0u32) as i64) != 4294967295:
        return 6
    if wide8(0u8) != 255:
        return 7
    if wide16(0u16) != 65535:
        return 8
    if wide64(0u64) != 15:
        return 9
    if wide(252645135u32) != 4042322160:
        return 10
    if signed32(0i32) != -1:
        return 11
    if (~0u32) as i64 != 4294967295:
        return 12
    if (~0u8) as i64 != 255:
        return 13
    if (~0u16) as i64 != 65535:
        return 14
    if ((~0u64) >> 60u64) as i64 != 15:
        return 15
    if (~(1u32 + 2u32)) as i64 != 4294967292:
        return 16
    0
"#;

#[test]
fn unsigned_bitnot_matches_type_width_in_interpreter() {
    let src = format!("{PROBE_FNS}\nfn main() -> i64:\n    check_all()\n");
    assert_eq!(run_interp(&src), 0);
}

#[test]
fn unsigned_bitnot_display_format_in_interpreter() {
    let src = format!(
        "{PROBE_FNS}\nfn main() -> i64:\n    if \"{{ret(0u32)}}\" == \"4294967295\": 0 else: 1\n"
    );
    assert_eq!(run_interp(&src), 0);
}

#[test]
fn unsigned_bitnot_matches_type_width_in_cranelift_jit() {
    let src = format!("{PROBE_FNS}\nfn main() -> i64:\n    check_all()\n");
    assert_eq!(run_jit(&src), 0);
}
