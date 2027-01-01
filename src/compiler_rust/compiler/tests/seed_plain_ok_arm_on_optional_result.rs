//! Regression tests for `seed_plain_ok_arm_on_optional_result_takes_err_2026-12-31`:
//!
//! 1. By default (`SIMPLE_DIAG_OPTION_PATTERN_SHAPE` unset), plain `Ok(v)` / `Err(e)`
//!    arms on `Result<T, E>?` / `Option<Result<T, E>>` remain refused with `SPL-PAT-001`
//!    in BOTH HIR lowering (JIT) and the interpreter AST shape pre-check.
//! 2. With `SIMPLE_DIAG_OPTION_PATTERN_SHAPE=off`, BOTH the interpreter and Cranelift
//!    JIT (strict, zero fallback) peel one `Option` layer and check the inner `Result`
//!    or user enum's discriminant and payload cleanly — never routing `Some(Err("bad"))`
//!    into `case Ok(v):` and never falling through to `_` in the interpreter.
//! 3. Explicit `Some(Ok(v))` / `Some(Err(e))` / `None`, non-optional `Result`,
//!    `Result<i64?, text>`, `Option<Option<i64>>`, custom `E?`, `if val Ok(v) = r`,
//!    and `test/fixtures/native/optional_enum_join/forms.spl` agree identically across
//!    interpreter and JIT.

use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::evaluate_module;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};

static ENV_LOCK: Mutex<()> = Mutex::new(());

struct EnvGuard {
    key: &'static str,
    prev: Option<String>,
}

impl EnvGuard {
    fn set(key: &'static str, val: Option<&str>) -> Self {
        let prev = std::env::var(key).ok();
        match val {
            Some(v) => std::env::set_var(key, v),
            None => std::env::remove_var(key),
        }
        Self { key, prev }
    }
}

impl Drop for EnvGuard {
    fn drop(&mut self) {
        match &self.prev {
            Some(v) => std::env::set_var(self.key, v),
            None => std::env::remove_var(self.key),
        }
    }
}

fn run_jit_with_strict(src: &str, strict_memory: bool) -> String {
    let ast = Parser::new(src).parse().expect("parse");
    let mut lowerer = hir::Lowerer::new();
    lowerer.set_strict_mode(strict_memory);
    let hir_module = lowerer.lower_module(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("JIT compile");
    rt_capture_stdout_start();
    unsafe { jit.call_i64_void("main").expect("JIT execute main") };
    rt_capture_stdout_stop().trim_end().to_string()
}

fn run_jit(src: &str) -> String {
    run_jit_with_strict(src, true)
}

fn run_interp(src: &str) -> String {
    let ast = Parser::new(src).parse().expect("parse");
    rt_capture_stdout_start();
    let res = evaluate_module(&ast.items);
    let out = rt_capture_stdout_stop();
    res.expect("interpreter execute");
    out.trim_end().to_string()
}

const PLAIN_OPT_RESULT_SRC: &str = r#"
fn mk(n: i64) -> Result<i64, text>?:
    if n == 1: return Some(Ok(11))
    if n == 2: return Some(Err("bad"))
    None

fn plain(n: i64) -> text:
    val r = mk(n)
    match r:
        case Ok(v): "ok {v}"
        case Err(e): "err {e}"
        case _: "none"

fn main():
    print "plain: {plain(1)}, {plain(2)}, {plain(3)}"
"#;

#[test]
fn default_pattern_shape_check_still_refuses_plain_ok_on_optional_result() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", None);

    let ast = Parser::new(PLAIN_OPT_RESULT_SRC).parse().expect("parse");
    let hir_err = hir::lower(&ast)
        .expect_err("default HIR lowering must refuse plain Ok on Result<i64, text>?")
        .to_string();
    assert!(
        hir_err.contains("SPL-PAT-001") && hir_err.contains("found Option"),
        "expected HIR SPL-PAT-001 `found Option`, got: {hir_err}"
    );

    let interp_err = evaluate_module(&ast.items)
        .expect_err("default interpreter must refuse plain Ok on Result<i64, text>?")
        .to_string();
    assert!(
        interp_err.contains("SPL-PAT-001") && interp_err.contains("found Option"),
        "expected interpreter SPL-PAT-001 `found Option`, got: {interp_err}"
    );
}

#[test]
fn pattern_shape_off_matches_optional_result_in_both_jit_and_interpreter() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", Some("off"));

    let expected = "plain: ok 11, err bad, none";
    assert_eq!(run_interp(PLAIN_OPT_RESULT_SRC), expected, "interpreter");
    assert_eq!(run_jit(PLAIN_OPT_RESULT_SRC), expected, "JIT");
}

#[test]
fn optional_enum_join_forms_fixture_matches_expected_in_jit_and_interpreter() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", Some("off"));

    let forms_path = format!(
        "{}/../../../test/fixtures/native/optional_enum_join/forms.spl",
        env!("CARGO_MANIFEST_DIR")
    );
    let expected_path = format!(
        "{}/../../../test/fixtures/native/optional_enum_join/forms_expected.txt",
        env!("CARGO_MANIFEST_DIR")
    );
    let mut src = std::fs::read_to_string(&forms_path).expect("read forms.spl");
    src.push_str("\nfn main():\n    print forms()\n");
    let expected = std::fs::read_to_string(&expected_path)
        .expect("read forms_expected.txt")
        .trim_end()
        .to_string();

    assert_eq!(run_interp(&src), expected, "interpreter forms.spl");
    assert_eq!(run_jit_with_strict(&src, false), expected, "JIT forms.spl");
}

#[test]
fn edge_cases_optional_result_custom_enum_if_val_and_nested_options_agree() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", Some("off"));

    let src = r#"
enum E:
    A(i64)
    B(text)

fn mk_res(n: i64) -> Result<i64, text>?:
    if n == 1: return Some(Ok(11))
    if n == 2: return Some(Err("bad"))
    None

fn mk_opt_res(n: i64) -> Option<Result<i64, text>>:
    mk_res(n)

fn mk_e(n: i64) -> E?:
    if n == 1: return Some(E.A(11))
    if n == 2: return Some(E.B("bad"))
    None

fn mk_opt_opt(n: i64) -> Option<Option<i64>>:
    if n == 1: return Some(Some(7))
    if n == 2: return Some(None)
    None

fn mk_res_opt(n: i64) -> Result<i64?, text>:
    if n == 1: return Ok(Some(9))
    if n == 2: return Ok(None)
    Err("nope")

fn mk_opt_res_opt(n: i64) -> Result<i64?, text>?:
    if n == 1: return Some(Ok(Some(9)))
    if n == 2: return Some(Ok(None))
    if n == 3: return Some(Err("nope"))
    None

fn mk_plain_res(n: i64) -> Result<i64, text>:
    if n == 1: return Ok(42)
    Err("err42")

fn check_explicit(n: i64) -> text:
    match mk_res(n):
        case Some(Ok(v)): "ok {v}"
        case Some(Err(e)): "err {e}"
        case None: "none"

fn check_none_arm(n: i64) -> text:
    match mk_res(n):
        case Ok(v): "ok {v}"
        case Err(e): "err {e}"
        case None: "none"

fn check_nil_arm(n: i64) -> text:
    match mk_res(n):
        case Ok(v): "ok {v}"
        case Err(e): "err {e}"
        case nil: "none"

fn check_opt_res_expr(n: i64) -> text:
    val s = match mk_opt_res(n):
        case Ok(v): "ok {v}"
        case Err(e): "err {e}"
        case _: "none"
    s

fn check_stmt_match(n: i64) -> text:
    var out = ""
    match mk_res(n):
        case Ok(v):
            out = "ok {v}"
        case Err(e):
            out = "err {e}"
        case _:
            out = "none"
    out

fn check_if_val_expr(n: i64) -> text:
    val r = mk_res(n)
    val a = if val Ok(v) = r: "ok {v}" else: "not_ok"
    val b = if val Err(e) = r: "err {e}" else: "not_err"
    "{a}/{b}"

fn check_custom_e(n: i64) -> text:
    match mk_e(n):
        case E.A(v): "a {v}"
        case E.B(s): "b {s}"
        case None: "none"

fn check_opt_opt_none(n: i64) -> text:
    match mk_opt_opt(n):
        case None: "outer_none"
        case Some(inner):
            match inner:
                case Some(v): "ss {v}"
                case None: "sn"

fn check_ok_err_on_opt_opt(n: i64) -> text:
    match mk_opt_opt(n):
        case Ok(v): "bad_ok {v}"
        case Err(e): "bad_err {e}"
        case None: "outer_none"
        case _: "other_some"

fn check_res_opt(n: i64) -> text:
    match mk_res_opt(n):
        case Ok(Some(v)): "os {v}"
        case Ok(None): "on"
        case Err(e): "err {e}"

fn check_opt_res_opt(n: i64) -> text:
    match mk_opt_res_opt(n):
        case Ok(Some(v)): "os {v}"
        case Ok(None): "on"
        case Err(e): "err {e}"
        case _: "none"

fn check_plain_res(n: i64) -> text:
    match mk_plain_res(n):
        case Ok(v): "ok {v}"
        case Err(e): "err {e}"

fn check_nested_lit(n: i64) -> text:
    match mk_res(n):
        case Ok(11): "eleven"
        case Ok(v): "other {v}"
        case Err("bad"): "is_bad"
        case Err(e): "err {e}"
        case _: "none"

fn main():
    print "explicit: {check_explicit(1)} | {check_explicit(2)} | {check_explicit(3)}"
    print "none_arm: {check_none_arm(1)} | {check_none_arm(2)} | {check_none_arm(3)}"
    print "nil_arm: {check_nil_arm(1)} | {check_nil_arm(2)} | {check_nil_arm(3)}"
    print "opt_res_expr: {check_opt_res_expr(1)} | {check_opt_res_expr(2)} | {check_opt_res_expr(3)}"
    print "stmt_match: {check_stmt_match(1)} | {check_stmt_match(2)} | {check_stmt_match(3)}"
    print "if_val_expr: {check_if_val_expr(1)} | {check_if_val_expr(2)} | {check_if_val_expr(3)}"
    print "custom_e: {check_custom_e(1)} | {check_custom_e(2)} | {check_custom_e(3)}"
    print "opt_opt_none: {check_opt_opt_none(1)} | {check_opt_opt_none(2)} | {check_opt_opt_none(3)}"
    print "ok_err_opt_opt: {check_ok_err_on_opt_opt(1)} | {check_ok_err_on_opt_opt(2)} | {check_ok_err_on_opt_opt(3)}"
    print "res_opt: {check_res_opt(1)} | {check_res_opt(2)} | {check_res_opt(3)}"
    print "opt_res_opt: {check_opt_res_opt(1)} | {check_opt_res_opt(2)} | {check_opt_res_opt(3)} | {check_opt_res_opt(4)}"
    print "plain_res: {check_plain_res(1)} | {check_plain_res(2)}"
    print "nested_lit: {check_nested_lit(1)} | {check_nested_lit(2)} | {check_nested_lit(3)}"
"#;

    let expected = "\
explicit: ok 11 | err bad | none
none_arm: ok 11 | err bad | none
nil_arm: ok 11 | err bad | none
opt_res_expr: ok 11 | err bad | none
stmt_match: ok 11 | err bad | none
if_val_expr: ok 11/not_err | not_ok/err bad | not_ok/not_err
custom_e: a 11 | b bad | none
opt_opt_none: ss 7 | sn | outer_none
ok_err_opt_opt: other_some | other_some | outer_none
res_opt: os 9 | on | err nope
opt_res_opt: os 9 | on | err nope | none
plain_res: ok 42 | err err42
nested_lit: eleven | is_bad | none";

    assert_eq!(run_interp(src), expected, "interpreter edge cases");
    assert_eq!(run_jit(src), expected, "JIT edge cases");
}

#[test]
fn explicit_some_ok_err_and_custom_optional_enum_work_with_default_check_on() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", None);

    let src = r#"
enum E:
    A(i64)
    B(text)

fn mk_res(n: i64) -> Result<i64, text>?:
    if n == 1: return Some(Ok(11))
    if n == 2: return Some(Err("bad"))
    None

fn mk_e(n: i64) -> E?:
    if n == 1: return Some(E.A(11))
    if n == 2: return Some(E.B("bad"))
    None

fn check_explicit(n: i64) -> text:
    match mk_res(n):
        case Some(Ok(v)): "ok {v}"
        case Some(Err(e)): "err {e}"
        case None: "none"

fn check_e(n: i64) -> text:
    match mk_e(n):
        case A(v): "a {v}"
        case B(s): "b {s}"
        case _: "none"

fn main():
    print "{check_explicit(1)} | {check_explicit(2)} | {check_explicit(3)}"
    print "{check_e(1)} | {check_e(2)} | {check_e(3)}"
"#;

    let expected = "ok 11 | err bad | none\na 11 | b bad | none";
    assert_eq!(run_interp(src), expected, "interpreter default");
    assert_eq!(run_jit(src), expected, "JIT default");
}

#[test]
fn nested_struct_and_or_patterns_over_optional_enum_and_result_agree() {
    let _lock = ENV_LOCK.lock().unwrap_or_else(|e| e.into_inner());

    // Default mode (SPL-PAT-001 ON): optional custom enum with nested positional
    // struct payload (`case E.Wrap(Point(x, y)):`) and top-level Or pattern
    // (`case E.A(v) | E.B(v):`).
    {
        let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", None);
        let default_src = r#"
struct Point:
    x: i64
    y: i64

enum E:
    Wrap(Point)
    A(i64)
    B(i64)

fn mk_wrap(present: bool) -> E?:
    if present:
        return Some(E.Wrap(Point(x: 3, y: 7)))
    None

fn mk_ab(n: i64) -> E?:
    if n == 1: return Some(E.A(11))
    if n == 2: return Some(E.B(22))
    None

fn check_wrap(present: bool) -> text:
    match mk_wrap(present):
        case E.Wrap(Point(x, y)): "pt {x},{y}"
        case _: "none"

fn check_ab(n: i64) -> text:
    match mk_ab(n):
        case E.A(v) | E.B(v): "ab {v}"
        case _: "none"

fn main():
    print "{check_wrap(true)} | {check_wrap(false)}"
    print "{check_ab(1)} | {check_ab(2)} | {check_ab(3)}"
"#;
        let expected = "pt 3,7 | none\nab 11 | ab 22 | none";
        assert_eq!(run_interp(default_src), expected, "interpreter default nested struct/or");
        assert_eq!(run_jit(default_src), expected, "JIT default nested struct/or");
    }

    // Switch-off mode: Result<Point, text>? with `case Ok(Point(x, y)):` and
    // Result<i64, i64>? with `case Ok(v) | Err(v):`.
    {
        let _env = EnvGuard::set("SIMPLE_DIAG_OPTION_PATTERN_SHAPE", Some("off"));
        let off_src = r#"
struct Point:
    x: i64
    y: i64

fn mk_res_pt(n: i64) -> Result<Point, text>?:
    if n == 1: return Some(Ok(Point(x: 3, y: 7)))
    if n == 2: return Some(Err("bad"))
    None

fn mk_res_int(n: i64) -> Result<i64, i64>?:
    if n == 1: return Some(Ok(11))
    if n == 2: return Some(Err(22))
    None

fn check_res_pt(n: i64) -> text:
    match mk_res_pt(n):
        case Ok(Point(x, y)): "pt {x},{y}"
        case Err(e): "err {e}"
        case _: "none"

fn check_res_or(n: i64) -> text:
    match mk_res_int(n):
        case Ok(v) | Err(v): "both {v}"
        case _: "none"

fn main():
    print "{check_res_pt(1)} | {check_res_pt(2)} | {check_res_pt(3)}"
    print "{check_res_or(1)} | {check_res_or(2)} | {check_res_or(3)}"
"#;
        let expected = "pt 3,7 | err bad | none\nboth 11 | both 22 | none";
        assert_eq!(run_interp(off_src), expected, "interpreter off nested struct/or");
        assert_eq!(run_jit(off_src), expected, "JIT off nested struct/or");
    }
}
