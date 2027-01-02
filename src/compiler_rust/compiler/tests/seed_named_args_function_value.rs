//! Regression tests for Decision 35: refusing named arguments on function
//! values across HIR lowering, JIT compilation, and interpreter evaluation.
//!
//! Bug: doc/08_tracking/bug/db/seed_named_args_of_function_value_bound_by_position_2026-12-31.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::hir::NAMED_ARG_FUNCTION_VALUE_MARKER;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;

fn lower_hir(source: &str) -> Result<hir::HirModule, String> {
    let ast = Parser::new(source).parse().expect("source must parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.lower_module(&ast).map_err(|e| e.to_string())
}

fn compile_and_run_jit(source: &str) -> i64 {
    let hir_module = lower_hir(source).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("JIT MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn eval_interp(source: &str) -> Result<i64, String> {
    let ast = Parser::new(source).parse().expect("source must parse");
    evaluate_module(&ast.items)
        .map(|v| v as i64)
        .map_err(|e| e.to_string())
}

fn assert_refused_in_hir_and_interp(label: &str, source: &str) {
    let hir_err = lower_hir(source).expect_err(&format!("{label}: HIR must refuse named args"));
    assert!(
        hir_err.contains(NAMED_ARG_FUNCTION_VALUE_MARKER),
        "{label}: HIR error missing {NAMED_ARG_FUNCTION_VALUE_MARKER}: {hir_err}"
    );
    assert!(
        hir_err.contains(hir::LOWERING_TYPE_ERROR_TAG),
        "{label}: HIR error missing {}: {hir_err}",
        hir::LOWERING_TYPE_ERROR_TAG
    );

    let interp_err = eval_interp(source).expect_err(&format!("{label}: interpreter must refuse named args"));
    assert!(
        interp_err.contains(NAMED_ARG_FUNCTION_VALUE_MARKER),
        "{label}: interpreter error missing {NAMED_ARG_FUNCTION_VALUE_MARKER}: {interp_err}"
    );
}

const TOTAL_FN: &str = r#"
fn total(x: i64, y: i64) -> i64:
    x * 10 + y
"#;

#[test]
fn refuses_named_args_on_local_lambda_and_unknown_name() {
    assert_refused_in_hir_and_interp(
        "local lambda reordered",
        r#"
fn main() -> i64:
    val f = \x, y: x * 10 + y
    f(y: 5, x: 1)
"#,
    );
    assert_refused_in_hir_and_interp(
        "local lambda unknown name",
        r#"
fn main() -> i64:
    val f = \x, y: x * 10 + y
    f(q: 5, x: 1)
"#,
    );
}

#[test]
fn refuses_named_args_on_fn_literal_and_immediate_lambda() {
    assert_refused_in_hir_and_interp(
        "fn literal local",
        r#"
fn main() -> i64:
    val f = fn(x: i64, y: i64) -> i64:
        x * 10 + y
    f(y: 5, x: 1)
"#,
    );
    assert_refused_in_hir_and_interp(
        "immediately invoked lambda",
        r#"
fn main() -> i64:
    (\x, y: x * 10 + y)(y: 5, x: 1)
"#,
    );
}

#[test]
fn refuses_named_args_on_alias_param_field_element_and_call_result() {
    assert_refused_in_hir_and_interp(
        "alias of declared fn",
        &format!(
            "{TOTAL_FN}\nfn main() -> i64:\n    val g = total\n    g(y: 5, x: 1)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "alias of nested fn",
        r#"
fn main() -> i64:
    fn inner(x: i64, y: i64) -> i64:
        x * 10 + y
    val g = inner
    g(y: 5, x: 1)
"#,
    );
    assert_refused_in_hir_and_interp(
        "callback parameter",
        &format!(
            "{TOTAL_FN}\nfn apply(cb: fn(i64, i64) -> i64) -> i64:\n    cb(y: 5, x: 1)\nfn main() -> i64:\n    apply(total)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "struct field call",
        &format!(
            "{TOTAL_FN}\nstruct H:\n    f: fn(i64, i64) -> i64\nfn main() -> i64:\n    val h = H(f: total)\n    h.f(y: 5, x: 1)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "parenthesized field call",
        &format!(
            "{TOTAL_FN}\nstruct H:\n    f: fn(i64, i64) -> i64\nfn main() -> i64:\n    val h = H(f: total)\n    (h.f)(y: 5, x: 1)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "list element call",
        &format!(
            "{TOTAL_FN}\nfn main() -> i64:\n    val fs = [total]\n    fs[0](y: 5, x: 1)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "call result",
        &format!(
            "{TOTAL_FN}\nfn pick() -> fn(i64, i64) -> i64:\n    total\nfn main() -> i64:\n    pick()(y: 5, x: 1)\n"
        ),
    );
    assert_refused_in_hir_and_interp(
        "module-level lambda global",
        r#"
val gf = \x, y: x * 10 + y
fn main() -> i64:
    gf(y: 5, x: 1)
"#,
    );
}

#[test]
fn refuses_named_args_on_module_level_fn_alias_in_hir_and_interp() {
    let source = format!("{TOTAL_FN}\nval gf = total\nfn main() -> i64:\n    gf(y: 5, x: 1)\n");
    assert_refused_in_hir_and_interp("module-level fn alias", &source);

    // Module-level `val send` shadows the actor `send` builtin and must still
    // refuse named arguments with `[E-NAMED-ARG-FUNCTION-VALUE]` while allowing
    // positional calls.
    let shadowed_named = r#"
val send = \x, y: x * 10 + y
fn main() -> i64:
    send(y: 5, x: 1)
"#;
    assert_refused_in_hir_and_interp("module-level val send shadow", shadowed_named);

    let shadowed_pos = r#"
val send = \x, y: x * 10 + y
fn main() -> i64:
    send(1, 5)
"#;
    assert_eq!(eval_interp(shadowed_pos).expect("interp shadowed send"), 15);
    let hir_mod = lower_hir(shadowed_pos).expect("HIR lowers module-level val send shadow");
    let main_fn = hir_mod.functions.iter().find(|f| f.name == "main").expect("main fn");
    assert!(
        !format!("{:?}", main_fn.body).contains("BuiltinCall { name: \"send\""),
        "module-level val send must not lower to actor BuiltinCall(send)"
    );

    let shadowed_fn_pos = format!("{TOTAL_FN}\nval send = total\nfn main() -> i64:\n    send(1, 5)\n");
    assert_eq!(eval_interp(&shadowed_fn_pos).expect("interp shadowed fn send"), 15);
    assert_eq!(compile_and_run_jit(&shadowed_fn_pos), 15);
}

#[test]
fn allows_nested_fn_declared_fn_method_ctor_and_positional_fn_values() {
    let source = r#"
fn total(x: i64, y: i64) -> i64:
    x * 10 + y
struct S:
    k: i64
impl S:
    fn m(a: i64, b: i64) -> i64:
        self.k * 100 + a * 10 + b
struct H:
    f: fn(i64, i64) -> i64
fn apply(cb: fn(i64, i64) -> i64) -> i64:
    cb(1, 5)
fn main() -> i64:
    val base = 100
    fn typed_inner(x: i64, y: i64) -> i64:
        x * 10 + y
    fn untyped_inner(x, y):
        x * 10 + y
    fn cap_inner(x: i64, y: i64) -> i64:
        base + x * 10 + y
    val s = S(k: 2)
    val lam = \x, y: x * 10 + y
    val g = total
    val h = H(f: total)
    val fs = [total]
    val named_sum = total(y: 5, x: 1) + s.m(b: 3, a: 4) + typed_inner(y: 5, x: 1) + untyped_inner(y: 5, x: 1) + cap_inner(y: 5, x: 1)
    val pos_sum = lam(1, 5) + g(1, 5) + apply(total) + h.f(1, 5) + fs[0](1, 5)
    named_sum * 1000 + pos_sum
"#;
    // named_sum = 15 + 243 + 15 + 15 + 115 = 403
    // pos_sum   = 15 + 15 + 15 + 15 + 15 = 75
    let expected = 403_075;
    assert_eq!(eval_interp(source).expect("interpreter must succeed"), expected);
    assert_eq!(compile_and_run_jit(source), expected);
}
