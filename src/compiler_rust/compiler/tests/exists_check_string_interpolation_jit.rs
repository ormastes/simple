//! Seed JIT tests for `{x.?}` payload-or-nil rendering in string interpolation.
//!
//! Bug: presence_value_in_string_wrong_on_stage2_interpreter_and_seed_2026-12-23
//! Fixture: test/fixtures/compiler/presence_value/report_text.spl
//! Expected: PRESENT 5 / ABSENT nil / TEXT nil (matching native ecd299cff3f,
//! Stage-2 interpreter 43b18da33fc, and seed interpreter).

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    unsafe { jit.call_i64_void("main").expect("execute") }
}

#[test]
fn report_text_fixture_shapes_render_payload_or_nil() {
    let source = r#"
fn pick(have: bool) -> i64?:
    if have: 5 else: nil

fn word(have: bool) -> text?:
    if have: "abc" else: nil

fn main() -> i64:
    val a = pick(true)
    val b = pick(false)
    val c = word(false)
    val d = word(true)
    val got = "PRESENT {a.?}|ABSENT {b.?}|TEXT {c.?}|SOME {d.?}"
    if got == "PRESENT 5|ABSENT nil|TEXT nil|SOME abc": 0 else: 1
"#;
    assert_eq!(run_jit(source), 0);
}

#[test]
fn exists_check_interpolation_covers_some_option_float_bool_text_result_and_bound() {
    let source = r#"
fn pick_i64(have: bool) -> i64?:
    if have: 5 else: nil

fn pick_some_i64(have: bool) -> i64?:
    if have: Some(5) else: None

fn pick_opt_i64(have: bool) -> Option<i64>:
    if have: Some(5) else: None

fn pick_f64(have: bool) -> f64?:
    if have: 1.5 else: nil

fn pick_some_f64(have: bool) -> f64?:
    if have: Some(1.5) else: None

fn pick_opt_f64(have: bool) -> Option<f64>:
    if have: Some(1.5) else: None

fn pick_bool(have: bool) -> bool?:
    if have: false else: nil

fn pick_some_bool(have: bool) -> bool?:
    if have: Some(false) else: None

fn pick_opt_bool(have: bool) -> Option<bool>:
    if have: Some(false) else: None

fn pick_opt_text(have: bool) -> Option<text>:
    if have: Some("abc") else: None

fn pick_res_i64(ok: bool) -> Result<i64, text>:
    if ok: Ok(9) else: Err("e")

fn pick_res_text(ok: bool) -> Result<text, text>:
    if ok: Ok("hi") else: Err("e")

fn has_bool(x: bool?) -> bool:
    x.?

fn main() -> i64:
    var bad = 0
    val a = pick_i64(true)
    val b = pick_i64(false)
    if "{a.?}/{b.?}" != "5/nil": bad = bad + 1

    val sa = pick_some_i64(true)
    val sb = pick_some_i64(false)
    if "{sa.?}/{sb.?}" != "5/nil": bad = bad + 2

    val oa = pick_opt_i64(true)
    val ob = pick_opt_i64(false)
    if "{oa.?}/{ob.?}" != "5/nil": bad = bad + 4

    val fa = pick_f64(true)
    val fb = pick_f64(false)
    if "{fa.?}/{fb.?}" != "1.5/nil": bad = bad + 8

    val sfa = pick_some_f64(true)
    val sfb = pick_some_f64(false)
    if "{sfa.?}/{sfb.?}" != "1.5/nil": bad = bad + 16

    val ofa = pick_opt_f64(true)
    val ofb = pick_opt_f64(false)
    if "{ofa.?}/{ofb.?}" != "1.5/nil": bad = bad + 32

    val ba = pick_bool(true)
    val bb = pick_bool(false)
    if "{ba.?}/{bb.?}" != "false/nil": bad = bad + 64

    val sba = pick_some_bool(true)
    val sbb = pick_some_bool(false)
    if "{sba.?}/{sbb.?}" != "false/nil": bad = bad + 128

    val oba = pick_opt_bool(true)
    val obb = pick_opt_bool(false)
    if "{oba.?}/{obb.?}" != "false/nil": bad = bad + 256

    val ota = pick_opt_text(true)
    val otb = pick_opt_text(false)
    if "{ota.?}/{otb.?}" != "abc/nil": bad = bad + 512

    val ra = pick_res_i64(true)
    val rb = pick_res_i64(false)
    if "{ra.?}/{rb.?}" != "9/nil": bad = bad + 1024

    val rta = pick_res_text(true)
    val rtb = pick_res_text(false)
    if "{rta.?}/{rtb.?}" != "hi/nil": bad = bad + 2048

    val va = a.?
    val vb = b.?
    if "{va}/{vb}" != "5/nil": bad = bad + 4096

    val sf_direct: f64? = Some(0.1)
    if "{sf_direct.?}" != "0.1": bad = bad + 8192

    # Condition and bool-return keep presence boolean semantics; `== true/false`
    # matches owner decision 2026-11-09 (`bool?` false -> `== false`, nil -> neither).
    val cond_ok = if ba.? and not bb.?: "ok" else: "no"
    val ret_present = has_bool(ba)
    val ret_absent = has_bool(bb)
    if cond_ok != "ok": bad = bad + 16384
    if not ret_present: bad = bad + 65536
    if ret_absent: bad = bad + 131072
    if not (ba.? == false): bad = bad + 262144
    if bb.? == true or bb.? == false: bad = bad + 524288

    # Owner decision 2026-12-05: `{x}` renders `T?` bare, `{x:?}` renders Option::Some/Option::None.
    if "{sa}/{sb}" != "5/nil": bad = bad + 32768
    if "{sa:?}/{sb:?}" != "Option::Some(5)/Option::None": bad = bad + 1048576

    bad
"#;
    assert_eq!(run_jit(source), 0);
}
