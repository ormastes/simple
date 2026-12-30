//! Integer `**` must agree across the interpreter, `semantics::int_pow`, and
//! Cranelift native/JIT:
//! - narrow operands (`u8`/`u16`/`u32`/`i32`) wrap the result to their declared
//!   width (`ipu8(2, 8)` and `ipu8(16, 2)` are `0`), like `+ - *`;
//! - a negative exponent is a runtime error (`negative exponent not supported
//!   for integers`), never `1` (empty loop) or `0`.
//!
//! Bugs: doc/08_tracking/bug/int_pow_narrow_width_no_wrap_2026-12-09.md
//!       doc/08_tracking/bug/int_pow_negative_exponent_lanes_differ_2026-12-09.md

use simple_compiler::codegen::JitCompiler;
use simple_compiler::semantics::{BinaryOpResult, BinaryOpSemantics};
use simple_compiler::{hir, interpreter, mir};
use simple_parser::{BinOp, Parser};
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

const NARROW_WRAP_SRC: &str = r#"
fn ipu8(b: u8, e: u8) -> u8:
    b ** e
fn ipi32(b: i32, e: i32) -> i32:
    b ** e
fn ipu16(b: u16, e: u16) -> u16:
    b ** e
fn ipu32(b: u32, e: u32) -> u32:
    b ** e
fn main() -> i64:
    print "u8={ipu8(2, 8)} {ipu8(16, 2)} {ipu8(3, 4)} {ipu8(7, 0)}"
    print "i32={ipi32(65536, 2)} {ipi32(-3, 3)} {ipi32(46341, 2)} {ipi32(7, 0)}"
    print "u16={ipu16(256, 2)} {ipu16(3, 4)}"
    print "u32={ipu32(65536, 2)} {ipu32(3, 4)}"
    val a: u8 = 2
    val b: u8 = 8
    val c = a ** b
    print "local_u8={c} {a ** 8} {2 ** b}"
    val x: i32 = 65536
    val y: i32 = 2
    val z = x ** y
    print "local_i32={z} {x ** 2}"
    val u: u32 = 65536
    print "local_u32={u ** 2}"
    print "wide={2i64 ** 62} {3i64 ** 41}"
    print "float={2.0 ** 3.0} {2.0 ** -1.0}"
    0
"#;

const NARROW_WRAP_EXPECTED: &str = concat!(
    "u8=0 0 81 1\n",
    "i32=0 -27 -2147479015 1\n",
    "u16=0 81\n",
    "u32=0 81\n",
    "local_u8=0 0 0\n",
    "local_i32=0 0\n",
    "local_u32=0\n",
    "wide=4611686018427387904 -420491770248316829\n",
    "float=8.0 0.5",
);

const NEG_ENV: &str = "SIMPLE_TEST_INT_POW_NEG_EXP";

fn run_interpreter(src: &str) -> String {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("parse (interpreter)");
    rt_capture_stdout_start();
    let r = interpreter::evaluate_module(&module.items);
    let out = rt_capture_stdout_stop();
    r.expect("interpreter run");
    out
}

fn run_jit(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse (JIT)");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir_module = lowerer.lower_module(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR compile");
    rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("main executes") };
    let out = rt_capture_stdout_stop();
    assert_eq!(rc, 0, "JIT main returned failing row {rc}; stdout={out:?}");
    out
}

#[test]
fn narrow_int_pow_wraps_to_declared_width_on_both_lanes() {
    let interp = run_interpreter(NARROW_WRAP_SRC);
    assert_eq!(interp.trim(), NARROW_WRAP_EXPECTED, "interpreter oracle drifted");
    let jit = run_jit(NARROW_WRAP_SRC);
    assert_eq!(jit.trim(), NARROW_WRAP_EXPECTED, "JIT must narrow ** like the interpreter");
}

/// The JIT used one `imul` for each step of the exponent and read a u64
/// exponent of 2^63 or more as negative.
#[test]
fn large_exponents_agree_on_both_lanes() {
    let src = r#"
fn p(b: i64, e: i64) -> i64:
    b ** e
fn q(b: u64, e: u64) -> u64:
    b ** e
fn main() -> i64:
    print "{p(2, 4294967296)} {p(3, 4294967297)} {p(-1, 9223372036854775807)}"
    val one: u64 = 1
    val three: u64 = 3
    val top: u64 = one << 63
    print "{q(one, top) == one} {q(three, top + one) == three}"
    0
"#;
    let expected = "0 7473929035676909571 -1\ntrue true";
    assert_eq!(run_interpreter(src).trim(), expected);
    assert_eq!(run_jit(src).trim(), expected);
}

#[test]
fn semantics_and_interpreter_reject_negative_integer_exponents() {
    for exp in [-1, -3, i64::MIN] {
        assert_eq!(
            BinaryOpSemantics::eval_int_int(&BinOp::Pow, 2, exp),
            BinaryOpResult::error("invalid operation: negative exponent not supported for integers")
        );
        assert_eq!(
            BinaryOpSemantics::eval_int_int(&BinOp::Pow, 2, 10),
            BinaryOpResult::int(1024)
        );
    }

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new("fn main() -> i64:\n    print \"{2 ** -1}\"\n    0\n")
        .parse()
        .expect("parse");
    let err = interpreter::evaluate_module(&module.items).expect_err("interpreter must reject 2 ** -1");
    assert!(
        err.to_string().contains("negative exponent not supported for integers"),
        "unexpected interpreter error: {err}"
    );
}

#[test]
fn jit_negative_exponent_child() {
    let Ok(mode) = std::env::var(NEG_ENV) else {
        return;
    };
    let body = match mode.as_str() {
        "vars" => "fn ip(b: i64, e: i64) -> i64:\n    b ** e\nfn main() -> i64:\n    print \"{ip(2, -1)}\"\n    0\n",
        "literal" => "fn main() -> i64:\n    print \"{2 ** -1}\"\n    0\n",
        "u8" => "fn main() -> i64:\n    val e: i64 = -1\n    print \"{2 ** e}\"\n    0\n",
        other => panic!("unknown mode {other}"),
    };
    let out = run_jit(body);
    println!("NO-TRAP {mode}: {out}");
}

#[test]
fn jit_negative_exponent_traps_with_interpreter_error() {
    let exe = std::env::current_exe().expect("test binary");
    for mode in ["vars", "literal", "u8"] {
        let out = std::process::Command::new(&exe)
            .args([
                "--exact",
                "jit_negative_exponent_child",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(NEG_ENV, mode)
            .output()
            .expect("spawn child");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!stdout.contains("NO-TRAP"), "{mode}: pow returned: {stdout}");
        assert_eq!(out.status.code(), Some(1), "{mode}: status {:?}: {stderr}", out.status);
        assert!(
            stderr
                .lines()
                .any(|line| line == "error: semantic: invalid operation: negative exponent not supported for integers"),
            "{mode}: {stderr}"
        );
    }
}
