//! Regression and prevention tests for:
//! 1. `seed_lambda_declared_result_refused_2026-12-31` (HIR/JIT lambda declared result conversion & refusal)
//! 2. `seed_interpreter_lambda_result_not_converted_2026-12-31` (interpreter lambda declared result conversion)

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

fn lower_seed_hir(source: &str) -> hir::LowerResult<hir::HirModule> {
    let ast = Parser::new(source).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    lowerer.lower_module(&ast)
}

fn run_jit_stdout(source: &str) -> String {
    let hir_module = lower_seed_hir(source).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("JIT execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn run_interp_stdout(source: &str) -> String {
    let ast = Parser::new(source).parse().expect("parse");
    rt_capture_stdout_start();
    let res = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop().trim_end().to_string();
    res.expect("interpreter evaluate_module");
    out
}

fn assert_interp_jit_parity(source: &str, expected: &str) {
    let interp = run_interp_stdout(source);
    let jit = run_jit_stdout(source);
    assert_eq!(interp, expected, "interpreter output mismatch");
    assert_eq!(jit, expected, "JIT output mismatch");
    assert_eq!(jit, interp, "JIT/interpreter parity mismatch");
}

fn assert_hir_e1003(label: &str, source: &str) {
    let err = lower_seed_hir(source)
        .expect_err(&format!("{label}: expected HIR E1003 refusal, got Ok"));
    let msg = format!("{err}");
    assert!(
        msg.contains(hir::LOWERING_TYPE_ERROR_TAG),
        "{label}: expected `{}` in diagnostic, got: {msg}",
        hir::LOWERING_TYPE_ERROR_TAG
    );
}

#[test]
fn bug2_opt_and_float_display_full_parity_interp_jit_and_named_fn() {
    let src = r#"
fn named_opt(x: i64) -> i64?: x
fn named_f64(x: i64) -> f64: 7

fn main():
    val f_opt = fn(x: i64) -> i64?: x
    val f_f64 = fn(x: i64) -> f64: 7
    val fv = f_opt(5)
    val nv = named_opt(5)
    print "f64:{f_f64(1)}|{named_f64(1)}"
    print "bare_call:{f_opt(5)}|{named_opt(5)}"
    print "bare_val:{fv}|{nv}"
    print "dbg_call:{f_opt(5):?}|{named_opt(5):?}"
    print "dbg_val:{fv:?}|{nv:?}"
    print f_opt(5)
    print named_opt(5)
"#;
    assert_interp_jit_parity(
        src,
        "f64:7.0|7.0\nbare_call:5|5\nbare_val:5|5\ndbg_call:Option::Some(5)|Option::Some(5)\ndbg_val:Option::Some(5)|Option::Some(5)\n5\n5",
    );
}

#[test]
fn bug2_interpreter_lambda_declared_result_conversion_core() {
    let src = r#"
fn named_f64(x: i64) -> f64: 7
fn named_u8(x: i64) -> u8: x
fn named_opt(x: i64) -> i64?: x

fn main():
    val f_f64 = fn(x: i64) -> f64: 7
    val f_u8 = fn(x: i64) -> u8: x
    val f_u16 = fn(x: i64) -> u16: x
    val f_i8 = fn(x: i64) -> i8: x
    val f_i32 = fn(x: i64) -> i32: x
    val f_f32 = fn(x: i64) -> f32: x
    val f_opt = fn(x: i64) -> i64?: x
    val f_nil = fn(x: i64) -> i64?: nil
    val f_f64_opt = fn(x: i64) -> f64?: x
    val f_u8_opt = fn(x: i64) -> u8?: x
    val f_opt_gen = fn(x: i64) -> Option<i64>: x
    val f_pair = fn(x: i64) -> (i64, f64): (x, 2)
    print "f64:{f_f64(1)}|{named_f64(1)}"
    print "u8:{f_u8(259)}|{named_u8(259)}"
    print "u16:{f_u16(65537)}"
    print "i8:{f_i8(128)}"
    print "i32:{f_i32(4294967297)}"
    print "f32:{f_f32(7)}"
    print "opt_dbg:{f_opt(5):?}|{named_opt(5):?}|{f_opt(5).is_some()}"
    print "nil_dbg:{f_nil(5):?}|{f_nil(5).is_none()}"
    print "f64opt_dbg:{f_f64_opt(3):?}"
    print "u8opt_dbg:{f_u8_opt(259):?}"
    print "opt_gen:{f_opt_gen(5):?}"
    print "pair:{f_pair(5).0}|{f_pair(5).1}"
"#;
    let out = run_interp_stdout(src);
    assert_eq!(
        out,
        "f64:7.0|7.0\nu8:3|3\nu16:1\ni8:-128\ni32:1\nf32:7.0\nopt_dbg:Option::Some(5)|Option::Some(5)|true\nnil_dbg:Option::None|true\nf64opt_dbg:Option::Some(3.0)\nu8opt_dbg:Option::Some(3)\nopt_gen:Option::Some(5)\npair:5|2.0"
    );
}

#[test]
fn bug2_interpreter_lambda_declared_result_hof_and_early_return() {
    let src = r#"
struct Ops:
    to_f: fn(i64) -> f64
    to_u8: fn(i64) -> u8

fn main():
    val mapped_f = [1, 2].map(fn(x: i64) -> f64: x)
    val mapped_u = [259, 513].map(fn(x: i64) -> u8: x)
    val mapped_o = [5, 6].map(fn(x: i64) -> i64?: x)
    val reduced = [1, 2, 3].reduce(0.0, fn(acc: f64, x: i64) -> f64: acc + x)
    val opt_mapped = Some(7).map(fn(x: i64) -> f64: x)
    val opt_else = None.unwrap_or_else(fn() -> f64: 9)
    val res_mapped = Ok(7).map(fn(x: i64) -> f64: x)
    val piped = 9 |> fn(x: i64) -> f64: x
    val ops = Ops(to_f: fn(x: i64) -> f64: x, to_u8: fn(x: i64) -> u8: x)
    val times_f = 3.times(fn(i: i64) -> f64: i)
    val then_f = true.then_else(fn() -> f64: 4, fn() -> f64: 0)
    val tup_f = (1, 2).map(fn(x: i64) -> f64: x)
    val dict_f = {"a": 3}.map_values(fn(v: i64) -> f64: v)
    val early = fn(x: i64) -> f64:
        if x > 1:
            return x
        0
    val early_u8 = fn(x: i64) -> u8:
        if x > 1:
            return x
        0
    val early_opt = fn(x: i64) -> f64?:
        if x > 1:
            return x
        nil
    val with_default = fn(x: i64 = 2) -> f64: x
    print "map_f:{mapped_f[0]}|{mapped_f[1]}"
    print "map_u:{mapped_u[0]}|{mapped_u[1]}"
    print "map_o:{mapped_o[0]:?}|{mapped_o[1]:?}"
    print "red:{reduced}"
    print "opt:{opt_mapped}|{opt_else}"
    print "res:{res_mapped}"
    print "pipe:{piped}"
    print "ops:{ops.to_f(4)}|{ops.to_u8(260)}"
    print "times:{times_f[0]}|{times_f[2]}"
    print "then:{then_f}"
    print "tup:{tup_f.0}|{tup_f.1}"
    print "dict:{dict_f["a"]}"
    print "early:{early(3)}|{early(0)}"
    print "early_u8:{early_u8(259)}|{early_u8(0)}"
    print "early_opt:{early_opt(3):?}|{early_opt(0):?}"
    print "default:{with_default()}"
"#;
    let out = run_interp_stdout(src);
    assert_eq!(
        out,
        "map_f:1.0|2.0\nmap_u:3|1\nmap_o:Option::Some(5)|Option::Some(6)\nred:6.0\nopt:Option::Some(7.0)|9.0\nres:Result::Ok(7.0)\npipe:9.0\nops:4.0|4\ntimes:0.0|2.0\nthen:4.0\ntup:1.0|2.0\ndict:3.0\nearly:3.0|0.0\nearly_u8:3|0\nearly_opt:Option::Some(3.0)|Option::None\ndefault:2.0"
    );
}

#[test]
fn bug1_lambda_optional_float_control_flow_and_some_parity() {
    let src = r#"
fn main():
    val f_if = fn(x: i64) -> f64?:
        if x > 1:
            x
        else:
            nil
    val f_match = fn(x: i64) -> f64?:
        match x:
            1: x
            _: nil
    val f_some = fn(x: i64) -> f64?: Some(x)
    val f_some_f = fn(x: f64) -> f64?: Some(x)
    val f_if_some = fn(x: i64) -> f64?:
        if x > 1:
            Some(x)
        else:
            nil
    val f_ret = fn(x: i64) -> f64?:
        if x > 1:
            return x
        nil
    val f_u64_if = fn(x: i64) -> u64?:
        if x > 1:
            x
        else:
            nil
    print "if:{f_if(3) ?? -1.0}|{f_if(0) ?? -1.0}"
    print "match:{f_match(1) ?? -1.0}|{f_match(2) ?? -1.0}"
    print "some:{f_some(3) ?? -1.0}|{f_some_f(2.5) ?? -1.0}"
    print "ifsome:{f_if_some(3) ?? -1.0}|{f_if_some(0) ?? -1.0}"
    print "ret:{f_ret(3) ?? -1.0}|{f_ret(0) ?? -1.0}"
    print "u64if:{f_u64_if(3) ?? 0}|{f_u64_if(0) ?? 9}"
"#;
    assert_interp_jit_parity(
        src,
        "if:3.0|-1.0\nmatch:1.0|-1.0\nsome:3.0|2.5\nifsome:3.0|-1.0\nret:3.0|-1.0\nu64if:3|9",
    );
}

#[test]
fn bug1_lambda_declared_result_edge_refusals_e1003() {
    for (label, src) in [
        ("some_wrong_payload", "fn main():\n    val f = fn(x: i64) -> i64?: Some(\"bad\")\n    print \"ran\"\n"),
        ("some_nested_some", "fn main():\n    val f = fn(x: i64) -> i64?: Some(Some(x))\n    print \"ran\"\n"),
        ("some_nil", "fn main():\n    val f = fn(x: i64) -> i64?: Some(nil)\n    print \"ran\"\n"),
        ("some_none", "fn main():\n    val f = fn(x: i64) -> i64?: Some(None)\n    print \"ran\"\n"),
        ("none_for_i64", "fn main():\n    val f = fn(x: i64) -> i64: None\n    print \"ran\"\n"),
        ("option_none_for_i64", "fn main():\n    val f = fn(x: i64) -> i64: Option.None\n    print \"ran\"\n"),
        ("if_nil_for_i64", "fn main():\n    val f = fn(x: i64) -> i64:\n        if x > 1:\n            x\n        else:\n            nil\n    print \"ran\"\n"),
        ("number_for_bool", "fn main():\n    val f = fn(x: i64) -> bool: x\n    print \"ran\"\n"),
        ("if_number_for_bool", "fn main():\n    val f = fn(x: i64) -> bool:\n        if x > 1:\n            1\n        else:\n            0\n    print \"ran\"\n"),
        ("early_return_none_for_i64", "fn main():\n    val f = fn(x: i64) -> i64:\n        if x > 1:\n            return None\n        x\n    print \"ran\"\n"),
        ("early_return_some_bad_for_i64_opt", "fn main():\n    val f = fn(x: i64) -> i64?:\n        if x > 1:\n            return Some(\"bad\")\n        x\n    print \"ran\"\n"),
        ("float_for_int_opt_if", "fn main():\n    val f = fn(x: f64) -> i64?:\n        if x > 1.0:\n            x\n        else:\n            nil\n    print \"ran\"\n"),
    ] {
        assert_hir_e1003(label, src);
    }
}
