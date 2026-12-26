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

fn compile_mir_names(source: &str) -> Vec<String> {
    let ast = Parser::new(source).parse().expect("source must parse");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut names = Vec::new();
    for f in &mir_module.functions {
        for b in &f.blocks {
            for inst in &b.instructions {
                if let mir::MirInst::Call { target, .. } = inst {
                    names.push(target.name().to_string());
                }
            }
        }
    }
    names
}

fn run_jit(source: &str) -> i64 {
    let ast = Parser::new(source).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn any_as_f64_allows_numeric_and_bool_in_interpreter_and_jit() {
    let source = r#"
fn box_any(v: any) -> any:
    v

fn main() -> i64:
    val i = box_any(7)
    if (i as f64) + 0.5 != 7.5:
        return 1
    val f = box_any(2.25)
    if (f as f64) + 0.5 != 2.75:
        return 2
    val t = box_any(true)
    if (t as f64) + 0.5 != 1.5:
        return 3
    val fa = box_any(false)
    if (fa as f64) + 0.5 != 0.5:
        return 4
    val i32v = box_any(3)
    if ((i32v as f32) as f64) != 3.0:
        return 5
    return 0
"#;
    assert_eq!(run_interpreter(source).expect("interpreter must succeed"), 0);
    assert_eq!(run_jit(source), 0);
}

#[test]
fn any_as_f64_rejects_text_and_nil_in_interpreter() {
    for (label, val_expr) in [
        ("str_f64", "val v: any = \"q\"\n    val x = v as f64"),
        ("str_f32", "val v: any = \"q\"\n    val x = v as f32"),
        ("nil_f64", "val v: any = nil\n    val x = v as f64"),
        ("nil_f32", "val v: any = nil\n    val x = v as f32"),
    ] {
        let src = format!("fn main() -> i64:\n    {val_expr}\n    return 0\n");
        let err = run_interpreter(&src).expect_err(&format!("{label} must error in interpreter"));
        assert!(err.contains("cannot cast"), "{label}: {err}");
    }
}

#[test]
fn any_as_f64_emits_checked_helper_and_stops_on_text_and_nil_in_jit() {
    if let Ok(case) = std::env::var("SIMPLE_TEST_CHILD_CASE") {
        let src = match case.as_str() {
            "str_f64" => "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val v = box_any(\"q\")\n    val f = v as f64\n    return 0\n",
            "nil_f64" => "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val v = box_any(nil)\n    val f = v as f64\n    return 0\n",
            "direct_ab_f64" => "fn main() -> i64:\n    val f = \"ab\" as f64\n    return 0\n",
            "direct_ab_f32" => "fn main() -> i64:\n    val f = \"ab\" as f32\n    return 0\n",
            "direct_q_f64" => "fn main() -> i64:\n    val f = \"q\" as f64\n    return 0\n",
            other => panic!("unexpected child case: {other}"),
        };
        let _ = run_jit(src);
        panic!("child case {case} should have exited with status 1");
    }

    let check_src = "fn box_any(v: any) -> any:\n    v\nfn main() -> i64:\n    val v = box_any(\"q\")\n    val f = v as f64\n    return 0\n";
    let calls = compile_mir_names(check_src);
    assert!(
        calls.iter().any(|c| c == "rt_any_cast_float_checked"),
        "expected rt_any_cast_float_checked in MIR calls, got: {calls:?}"
    );

    let exe = std::env::current_exe().expect("current_exe");
    for (case, expected_msg) in [
        ("str_f64", "cannot cast str to f64"),
        ("nil_f64", "cannot cast nil to f64"),
        ("direct_ab_f64", "cannot cast str to f64"),
        ("direct_ab_f32", "cannot cast str to f32"),
        ("direct_q_f64", "cannot cast str to f64"),
    ] {
        let out = std::process::Command::new(&exe)
            .arg("--exact")
            .arg("any_as_f64_emits_checked_helper_and_stops_on_text_and_nil_in_jit")
            .arg("--nocapture")
            .env("SIMPLE_TEST_CHILD_CASE", case)
            .output()
            .expect("spawn child test");
        assert_eq!(out.status.code(), Some(1), "{case}: stdout={} stderr={}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(expected_msg), "{case}: stderr={stderr}");
    }
}

#[test]
fn enum_as_int_handles_ordinal_explicit_and_payload_variants_in_interpreter_and_jit() {
    let source = r#"
enum SimpleE:
    A
    B
    C

enum ExplicitE:
    A = 5
    B
    C = 9

enum NegE:
    X = -2
    Y

enum PayloadE:
    Empty
    Num(i64)
    Pair(i64, i64)

fn simple_code(e: SimpleE) -> i64:
    e as i64

fn main() -> i64:
    if (SimpleE.A as i64) != 0:
        return 1
    if (SimpleE.B as i64) != 1:
        return 2
    if (SimpleE.C as i64) != 2:
        return 3
    if simple_code(SimpleE.B) != 1:
        return 4
    if (SimpleE.C as u8) != 2:
        return 5
    if (ExplicitE.A as i64) != 5:
        return 6
    if (ExplicitE.B as i64) != 6:
        return 7
    if (ExplicitE.C as i64) != 9:
        return 8
    if (NegE.X as i64) != -2:
        return 9
    if (NegE.Y as i64) != -1:
        return 10
    if (PayloadE.Empty as i64) != 0:
        return 11
    if (PayloadE.Num(42) as i64) != 1:
        return 12
    if (PayloadE.Pair(1, 2) as i64) != 2:
        return 13
    return 0
"#;
    assert_eq!(run_interpreter(source).expect("interpreter must succeed"), 0);
    assert_eq!(run_jit(source), 0);
}
