//! Regression and prevention tests for
//! `seed_named_function_result_not_converted_or_refused_2026-12-31`.
//!
//! Named functions whose tail value or explicit `return` does not match the
//! declared return type:
//! 1. Integer -> `f64`/`f32` (and `f64?`/`f32?`) converts to float (owner decision).
//! 2. `nil` / `None` for a non-optional declared result is refused with E1003.
//! 3. A number for a `bool` declared result is refused with E1003.
//! 4. A wrong payload type for `T?` / `Option<T>` is refused with E1003.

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
    let ast = Parser::new(source).parse().unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let err = lowerer
        .lower_module(&ast)
        .expect_err(&format!("{label}: expected HIR E1003 refusal, got Ok"));
    let msg = format!("{err}");
    assert!(
        msg.contains(hir::LOWERING_TYPE_ERROR_TAG),
        "{label}: expected `{}` in diagnostic, got: {msg}",
        hir::LOWERING_TYPE_ERROR_TAG
    );
}

#[test]
fn case1_integer_to_float_converts_in_tail_return_methods_and_optionals() {
    let src = r#"
struct Boxed:
    v: i64

    fn as_f64() -> f64:
        self.v

    fn as_f64_ret() -> f64:
        return self.v

    static fn from_int(n: i64) -> f64:
        n

fn tail_i64(x: i64) -> f64:
    x

fn ret_i64(x: i64) -> f64:
    return x

fn tail_i32(x: i32) -> f64:
    x

fn tail_u8(x: u8) -> f64:
    x

fn tail_u64(x: u64) -> f64:
    x

fn tail_f32(x: i64) -> f32:
    x

fn f32_to_f64(x: f32) -> f64:
    x

fn f64_to_f32(x: f64) -> f32:
    x

fn tail_if_stmt(c: bool, x: i64) -> f64:
    if c:
        x
    else:
        2.5

fn ret_in_match_expr(n: i64, x: i64) -> f64:
    val r = match n:
        1: return x
        _: 4.5
    r

fn tail_opt_f64(x: i64) -> f64?:
    x

fn ret_opt_f64(x: i64) -> f64?:
    return x

fn some_opt_f64(x: i64) -> f64?:
    Some(x)

fn cond_opt_f64(c: bool, x: i64) -> f64?:
    if c:
        x
    else:
        None

fn generic_fixed_f64<T>(unused: T, x: i64) -> f64:
    x

fn main():
    val b = Boxed(v: 6)
    print "tail={tail_i64(3) == 3.0}"
    print "ret={ret_i64(3) == 3.0}"
    print "widths={tail_i32(4) == 4.0} {tail_u8(5) == 5.0} {tail_u64(7) == 7.0}"
    print "f32={f32_to_f64(tail_f32(3)) == 3.0} {f32_to_f64(f64_to_f32(2.5)) == 2.5}"
    print "if={tail_if_stmt(true, 3) == 3.0} {tail_if_stmt(false, 3) == 2.5}"
    print "match_ret={ret_in_match_expr(1, 9) == 9.0} {ret_in_match_expr(0, 9) == 4.5}"
    print "method={b.as_f64() == 6.0} {b.as_f64_ret() == 6.0} {Boxed.from_int(8) == 8.0}"
    print "opt={(tail_opt_f64(3) ?? 0.0) == 3.0} {(ret_opt_f64(4) ?? 0.0) == 4.0} {(some_opt_f64(5) ?? 0.0) == 5.0}"
    print "cond_opt={(cond_opt_f64(true, 3) ?? 0.0) == 3.0} {(cond_opt_f64(false, 3) ?? 9.5) == 9.5}"
    print "generic={generic_fixed_f64("ok", 11) == 11.0}"

main()
"#;
    let expected = [
        "tail=true",
        "ret=true",
        "widths=true true true",
        "f32=true true",
        "if=true true",
        "match_ret=true true",
        "method=true true true",
        "opt=true true true",
        "cond_opt=true true",
        "generic=true",
    ]
    .join("\n");
    assert_interp_jit_parity(src, &expected);
}

#[test]
fn case2_nil_for_non_optional_refused_with_e1003() {
    let cases = [
        ("tail_i64_nil", "fn f() -> i64:\n    nil\n"),
        ("ret_i64_nil", "fn f() -> i64:\n    return nil\n"),
        ("tail_i64_none", "fn f() -> i64:\n    None\n"),
        ("ret_i64_none", "fn f() -> i64:\n    return None\n"),
        ("tail_f64_nil", "fn f() -> f64:\n    nil\n"),
        ("ret_f64_nil", "fn f() -> f64:\n    return nil\n"),
        ("tail_bool_nil", "fn f() -> bool:\n    nil\n"),
        ("ret_bool_nil", "fn f() -> bool:\n    return nil\n"),
        ("tail_text_nil", "fn f() -> text:\n    nil\n"),
        ("ret_text_nil", "fn f() -> text:\n    return nil\n"),
        ("tail_struct_nil", "struct Pt:\n    x: i64\nfn f() -> Pt:\n    nil\n"),
        ("ret_struct_nil", "struct Pt:\n    x: i64\nfn f() -> Pt:\n    return nil\n"),
        ("local_nil_i64", "fn f() -> i64:\n    val z = nil\n    z\n"),
        ("if_stmt_nil_branch", "fn f(c: bool) -> i64:\n    if c:\n        1\n    else:\n        nil\n"),
        (
            "match_expr_ret_nil",
            "fn f(n: i64) -> i64:\n    val r = match n:\n        1: return nil\n        _: 2\n    r\n",
        ),
    ];
    for (label, src) in cases {
        assert_hir_e1003(label, src);
    }
}

#[test]
fn case3_number_for_bool_refused_with_e1003() {
    let cases = [
        ("tail_i64_var", "fn f(x: i64) -> bool:\n    x\n"),
        ("tail_i64_lit", "fn f() -> bool:\n    2\n"),
        ("ret_i64_var", "fn f(x: i64) -> bool:\n    return x\n"),
        ("ret_i64_lit", "fn f() -> bool:\n    return 2\n"),
        ("tail_f64_var", "fn f(x: f64) -> bool:\n    x\n"),
        ("ret_f64_var", "fn f(x: f64) -> bool:\n    return x\n"),
        ("tail_u8_var", "fn f(x: u8) -> bool:\n    x\n"),
        (
            "if_stmt_num_branch",
            "fn f(c: bool, x: i64) -> bool:\n    if c:\n        x\n    else:\n        true\n",
        ),
        (
            "match_expr_ret_num",
            "fn f(n: i64, x: i64) -> bool:\n    val r = match n:\n        1: return x\n        _: false\n    r\n",
        ),
    ];
    for (label, src) in cases {
        assert_hir_e1003(label, src);
    }
}

#[test]
fn case4_wrong_optional_payload_refused_with_e1003() {
    let cases = [
        ("tail_i64_opt_text", "fn f() -> i64?:\n    \"bad\"\n"),
        ("ret_i64_opt_text", "fn f() -> i64?:\n    return \"bad\"\n"),
        ("tail_f64_opt_text", "fn f() -> f64?:\n    \"bad\"\n"),
        ("tail_text_opt_i64", "fn f() -> text?:\n    42\n"),
        ("ret_text_opt_i64", "fn f() -> text?:\n    return 42\n"),
        ("tail_bool_opt_i64", "fn f() -> bool?:\n    2\n"),
        ("ret_bool_opt_i64", "fn f() -> bool?:\n    return 2\n"),
        ("tail_i64_opt_f64", "fn f() -> i64?:\n    1.5\n"),
        ("tail_i64_opt_bool", "fn f() -> i64?:\n    true\n"),
        ("tail_i64_opt_some_text", "fn f() -> i64?:\n    Some(\"bad\")\n"),
        ("ret_i64_opt_some_text", "fn f() -> i64?:\n    return Some(\"bad\")\n"),
        ("tail_option_enum_some_text", "fn f() -> Option<i64>:\n    Some(\"bad\")\n"),
        ("tail_option_enum_text", "fn f() -> Option<i64>:\n    \"bad\"\n"),
        ("tail_text_opt_some_i64", "fn f() -> text?:\n    Some(42)\n"),
        ("tail_bool_opt_some_i64", "fn f() -> bool?:\n    Some(2)\n"),
        ("if_expr_wrong_opt_payload", "fn f(c: bool) -> i64?:\n    if c: \"bad\" else: None\n"),
        ("opt_var_wrong_payload", "fn f(s: text?) -> i64?:\n    s\n"),
        ("struct_opt_scalar", "struct Pt:\n    x: i64\nfn f() -> Pt?:\n    42\n"),
        (
            "match_expr_ret_wrong_opt",
            "fn f(n: i64) -> i64?:\n    val r = match n:\n        1: return \"bad\"\n        _: None\n    r\n",
        ),
    ];
    for (label, src) in cases {
        assert_hir_e1003(label, src);
    }
}

#[test]
fn valid_controls_continue_to_compile_and_match_interpreter() {
    let src = r#"
struct Pt:
    x: i64

fn opt_i64_val(x: i64) -> i64?:
    x

fn opt_i64_some(x: i64) -> i64?:
    Some(x)

fn opt_i64_none() -> i64?:
    None

fn opt_i64_nil() -> i64?:
    nil

fn opt_enum_nil() -> Option<i64>:
    nil

fn any_nil() -> Any:
    nil

fn unit_nil() -> ():
    nil

fn cond_opt(c: bool, x: i64) -> i64?:
    if c: x else: None

fn opt_struct(x: i64) -> Pt?:
    Pt(x: x)

fn dyn_to_opt(x: Any) -> i64?:
    x

fn generic_opt<T>(x: T) -> T?:
    x

fn bool_id(b: bool) -> bool:
    b

fn bool_cmp(x: i64) -> bool:
    x != 0

fn bool_exists_tail(x: i64?) -> bool:
    x.?

fn bool_exists_ret(x: i64?) -> bool:
    return x.?

fn bool_exists_if(c: bool, x: i64?) -> bool:
    if c: x.? else: false

fn diverging_i64(c: bool) -> i64:
    if c:
        return 7
    panic("unreachable")

fn diverging_bool(c: bool) -> bool:
    if c:
        return true
    panic("unreachable")

fn narrow_u8() -> u8:
    7

fn narrow_i32(x: i64) -> i32:
    x

fn main():
    val p = opt_struct(9)
    val px = if val v = p: v.x else: 0
    val g = generic_opt(12)
    val gx = g ?? 0
    unit_nil()
    print "opt={opt_i64_val(3) ?? 0} {opt_i64_some(4) ?? 0} {opt_i64_none() ?? -1} {opt_i64_nil() ?? -2} {opt_enum_nil() ?? -3}"
    print "cond={cond_opt(true, 5) ?? 0} {cond_opt(false, 5) ?? -4}"
    print "struct={px} dyn={dyn_to_opt(6) ?? 0} gen={gx}"
    print "bool={bool_id(true)} {bool_cmp(2)} {bool_cmp(0)} {bool_exists_tail(Some(1))} {bool_exists_tail(nil)} {bool_exists_ret(Some(1))} {bool_exists_if(true, nil)}"
    print "div={diverging_i64(true)} {diverging_bool(true)} narrow={narrow_u8()} {narrow_i32(15)}"

main()
"#;
    let expected = [
        "opt=3 4 -1 -2 -3",
        "cond=5 -4",
        "struct=9 dyn=6 gen=12",
        "bool=true true false true false true false",
        "div=7 true narrow=7 15",
    ]
    .join("\n");
    assert_interp_jit_parity(src, &expected);
}

#[test]
fn p1_1_option_dot_and_colon_none_refused_for_non_optional() {
    let cases = [
        ("tail_option_dot_none", "fn f() -> i64:\n    Option.None\n"),
        ("ret_option_dot_none", "fn f() -> i64:\n    return Option.None\n"),
        ("tail_option_colon_none", "fn f() -> i64:\n    Option::None\n"),
        ("ret_option_colon_none", "fn f() -> i64:\n    return Option::None\n"),
        (
            "if_else_option_dot_none",
            "fn f(c: bool) -> i64:\n    if c: 1 else: Option.None\n",
        ),
        (
            "if_stmt_option_colon_none",
            "fn f(c: bool) -> i64:\n    if c:\n        1\n    else:\n        Option::None\n",
        ),
    ];
    for (label, src) in cases {
        assert_hir_e1003(label, src);
    }
    // Valid control: Option.None / Option::None still accepted for i64?
    let ok_src = r#"
fn opt_dot() -> i64?:
    Option.None

fn opt_colon() -> i64?:
    return Option::None

fn main():
    print "{opt_dot() ?? -1} {opt_colon() ?? -2}"

main()
"#;
    assert_interp_jit_parity(ok_src, "-1 -2");
}

#[test]
fn p1_2_nested_some_and_some_none_refused_for_single_optional() {
    let cases = [
        ("some_some_i64", "fn f() -> i64?:\n    Some(Some(1))\n"),
        ("ret_some_some_i64", "fn f() -> i64?:\n    return Some(Some(1))\n"),
        ("some_opt_var_i64", "fn f(x: i64?) -> i64?:\n    Some(x)\n"),
        ("ret_some_opt_var_i64", "fn f(x: i64?) -> i64?:\n    return Some(x)\n"),
        ("some_some_f64", "fn f() -> f64?:\n    Some(Some(3))\n"),
        ("some_some_bad_text", "fn f() -> i64?:\n    Some(Some(\"bad\"))\n"),
        ("some_none_i64", "fn f() -> i64?:\n    Some(None)\n"),
        ("some_nil_i64", "fn f() -> i64?:\n    Some(nil)\n"),
        ("some_option_dot_none_i64", "fn f() -> i64?:\n    Some(Option.None)\n"),
        ("option_some_nested", "fn f() -> i64?:\n    Option.Some(Some(1))\n"),
        ("nested_double_opt_bad_inner", "fn f() -> Option<i64?>:\n    Some(Some(\"bad\"))\n"),
    ];
    for (label, src) in cases {
        assert_hir_e1003(label, src);
    }
    // Valid control: nested -> Option<i64?> accepts Some(Some(1)) and Some(None)
    let ok_src = r#"
fn nested_some() -> Option<i64?>:
    Some(Some(1))

fn nested_none() -> Option<i64?>:
    Some(None)

fn main():
    val a = nested_some()
    val b = nested_none()
    print "{a.is_some()} {b.is_some()}"

main()
"#;
    assert_interp_jit_parity(ok_src, "true true");
}

#[test]
fn p1_3_block_and_unsafe_block_ending_in_if_stmt_covered_for_all_cases() {
    // Case 1: integer -> f64 inside `return match` arm and `unsafe:` ending in `if/else` statement
    let pos_src = r#"
fn match_block_if_f64(k: i64, c: bool, x: i64) -> f64:
    return match k:
        1:
            if c:
                x
            else:
                2.5
        _: 4.5

fn unsafe_if_f64(c: bool, x: i64) -> f64:
    unsafe:
        if c:
            x
        else:
            2.5

fn match_tail_if_f64(k: i64, c: bool, x: i64) -> f64:
    match k:
        1:
            if c:
                x
            else:
                1
        _: 4.5

fn main():
    print "{match_block_if_f64(1, true, 3) == 3.0} {match_block_if_f64(1, false, 3) == 2.5} {match_block_if_f64(0, true, 3) == 4.5}"
    print "{unsafe_if_f64(true, 3) == 3.0} {unsafe_if_f64(false, 3) == 2.5} {match_tail_if_f64(1, true, 3) == 3.0} {match_tail_if_f64(1, false, 3) == 1.0}"

main()
"#;
    assert_interp_jit_parity(pos_src, "true true true\ntrue true true true");

    // Cases 3 & 4: numeric-for-bool and wrong-optional-payload inside `return match` arm / `unsafe:` ending in `if/else` stmt
    let neg_cases = [
        (
            "match_block_if_bool",
            "fn f(k: i64, c: bool, x: i64) -> bool:\n    return match k:\n        1:\n            if c:\n                x\n            else:\n                false\n        _: true\n",
        ),
        (
            "unsafe_if_bool",
            "fn f(c: bool, x: i64) -> bool:\n    unsafe:\n        if c:\n            x\n        else:\n            false\n",
        ),
        (
            "match_block_if_opt",
            "fn f(k: i64, c: bool) -> i64?:\n    return match k:\n        1:\n            if c:\n                \"bad\"\n            else:\n                None\n        _: None\n",
        ),
        (
            "unsafe_if_opt",
            "fn f(c: bool) -> i64?:\n    unsafe:\n        if c:\n            \"bad\"\n        else:\n            None\n",
        ),
    ];
    for (label, src) in neg_cases {
        assert_hir_e1003(label, src);
    }
}

#[test]
fn p1_new_1_optional_float_return_updates_enclosing_control_types() {
    let src = r#"
fn ret_if_f64_opt(c: bool, x: i64) -> f64?:
    return if c: x else: None

fn ret_match_f64_opt(k: i64, x: i64) -> f64?:
    return match k:
        1: x
        _: nil

fn ret_nested_match_if_f64_opt(k: i64, c: bool, x: i64) -> f64?:
    return match k:
        1:
            if c:
                x
            else:
                None
        _: None

fn ret_if_f32_opt(c: bool, x: i64) -> f32?:
    return if c: x else: None

fn ret_match_f32_opt(k: i64, x: i64) -> f32?:
    return match k:
        1: x
        _: nil

fn ret_nested_match_if_f32_opt(k: i64, c: bool, x: i64) -> f32?:
    return match k:
        1:
            if c:
                x
            else:
                None
        _: None

fn main():
    print "f64_if={(ret_if_f64_opt(true, 3) ?? 0.0) == 3.0} {(ret_if_f64_opt(false, 3) ?? 9.5) == 9.5}"
    print "f64_match={(ret_match_f64_opt(1, 3) ?? 0.0) == 3.0} {(ret_match_f64_opt(0, 3) ?? 9.5) == 9.5}"
    print "f64_nested={(ret_nested_match_if_f64_opt(1, true, 3) ?? 0.0) == 3.0} {(ret_nested_match_if_f64_opt(1, false, 3) ?? 9.5) == 9.5} {(ret_nested_match_if_f64_opt(0, true, 3) ?? 9.5) == 9.5}"
    print "f32_if={(ret_if_f32_opt(true, 3) ?? 0.0) == 3.0} {(ret_if_f32_opt(false, 3) ?? 9.5) == 9.5}"
    print "f32_match={(ret_match_f32_opt(1, 3) ?? 0.0) == 3.0} {(ret_match_f32_opt(0, 3) ?? 9.5) == 9.5}"
    print "f32_nested={(ret_nested_match_if_f32_opt(1, true, 3) ?? 0.0) == 3.0} {(ret_nested_match_if_f32_opt(1, false, 3) ?? 9.5) == 9.5} {(ret_nested_match_if_f32_opt(0, true, 3) ?? 9.5) == 9.5}"

main()
"#;
    let expected = [
        "f64_if=true true",
        "f64_match=true true",
        "f64_nested=true true true",
        "f32_if=true true",
        "f32_match=true true",
        "f32_nested=true true true",
    ]
    .join("\n");
    assert_interp_jit_parity(src, &expected);
}


