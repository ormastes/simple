use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

fn run_interpreter(source: &str) -> Result<i64, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let wrapped = format!("{source}\nmain = main()\n");
    let module = Parser::new(&wrapped).parse().map_err(|e| format!("{e}"))?;
    interpreter::evaluate_module(&module.items)
        .map(|v| v as i64)
        .map_err(|e| format!("{e}"))
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn assert_child_exits_one(test_name: &str, case: &str, expected_stderr: &str) {
    let exe = std::env::current_exe().expect("current_exe");
    let out = std::process::Command::new(&exe)
        .arg("--exact")
        .arg(test_name)
        .arg("--nocapture")
        .env("SIMPLE_TEST_CHILD_CASE", case)
        .output()
        .expect("spawn child test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{case}: stdout={stdout} stderr={stderr}");
    assert!(stderr.contains(expected_stderr), "{case}: stderr={stderr}");
}

#[test]
fn nil_as_int_stops_in_interpreter_and_jit() {
    if let Ok(case) = std::env::var("SIMPLE_TEST_CHILD_CASE") {
        let src = match case.as_str() {
            "nil_as_i64" => "fn f(x: any) -> i64:\n    x as i64\nfn main() -> i64:\n    f(nil)\n",
            "nil_as_u8" => "fn f(x: any) -> u8:\n    x as u8\nfn main() -> i64:\n    f(nil) as i64\n",
            _ => return,
        };
        let _ = run_jit(src);
        panic!("child case {case} should have exited with status 1");
    }

    let neg_interp = "fn f(x: any) -> i64:\n    x as i64\nfn main() -> i64:\n    f(nil)\n";
    let err = run_interpreter(neg_interp).expect_err("interpreter must reject nil as i64");
    assert!(err.contains("cannot cast nil to i64"), "unexpected error: {err}");

    let pos = r#"
fn f(x: any) -> i64:
    x as i64

fn main() -> i64:
    if f(7) != 7:
        return 1
    if f(true) != 1:
        return 2
    if f("A") != 65:
        return 3
    return 0
"#;
    assert_eq!(run_interpreter(pos).expect("interpreter positive must pass"), 0);
    assert_eq!(run_jit(pos), 0);

    assert_child_exits_one("nil_as_int_stops_in_interpreter_and_jit", "nil_as_i64", "cannot cast nil to i64");
    assert_child_exits_one("nil_as_int_stops_in_interpreter_and_jit", "nil_as_u8", "cannot cast nil to u8");
}

#[test]
fn any_into_f64_scalar_converts_int_and_float_and_stops_on_bool_text_nil_in_jit() {
    if let Ok(case) = std::env::var("SIMPLE_TEST_CHILD_CASE") {
        let src = match case.as_str() {
            "any_f64_bool" => "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val f: f64 = box_any(true)\n    return 0\n",
            "any_f64_str" => "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val f: f64 = box_any(\"q\")\n    return 0\n",
            "any_f64_nil" => "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val f: f64 = box_any(nil)\n    return 0\n",
            _ => return,
        };
        let _ = run_jit(src);
        panic!("child case {case} should have exited with status 1");
    }

    let pos = r#"
struct Holder:
    x: f64

fn box_any(v: any) -> any:
    v

fn take(x: f64) -> f64:
    x + 0.5

fn take32(x: f32) -> f64:
    (x as f64) + 0.5

fn ret_f64(v: any) -> f64:
    v

fn main() -> i64:
    val vi = box_any(7)
    val vf = box_any(2.25)

    val li: f64 = vi
    if li + 0.5 != 7.5:
        return 1
    val lf: f64 = vf
    if lf + 0.5 != 2.75:
        return 2
    if take(vi) != 7.5:
        return 3
    if take32(vi) != 7.5:
        return 4
    if ret_f64(vi) + 0.5 != 7.5:
        return 5
    var assigned: f64 = 0.0
    assigned = vi
    if assigned + 0.5 != 7.5:
        return 6
    val h = Holder(x: vi)
    if h.x + 0.5 != 7.5:
        return 7
    var d: Dict<text, f64> = {"k": 0.0}
    d["k"] = vi
    val got = d["k"]
    if got + 0.5 != 7.5:
        return 8
    return 0
"#;
    assert_eq!(run_jit(pos), 0);

    assert_child_exits_one(
        "any_into_f64_scalar_converts_int_and_float_and_stops_on_bool_text_nil_in_jit",
        "any_f64_bool",
        "cannot convert bool to f64",
    );
    assert_child_exits_one(
        "any_into_f64_scalar_converts_int_and_float_and_stops_on_bool_text_nil_in_jit",
        "any_f64_str",
        "cannot convert str to f64",
    );
    assert_child_exits_one(
        "any_into_f64_scalar_converts_int_and_float_and_stops_on_bool_text_nil_in_jit",
        "any_f64_nil",
        "cannot convert nil to f64",
    );
}
