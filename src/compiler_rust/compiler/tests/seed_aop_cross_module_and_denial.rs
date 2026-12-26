use simple_compiler::codegen::JitCompiler;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::{rt_capture_stdout_start, rt_capture_stdout_stop};
use std::collections::HashSet;
use std::sync::{Mutex, MutexGuard};

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn lock_interp() -> MutexGuard<'static, ()> {
    INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn fixture_main_path() -> std::path::PathBuf {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("test/fixtures/interp_program_advice/main.spl")
}

fn run_interpreter_fixture(flattened: bool) -> Result<String, String> {
    let path = fixture_main_path();
    let _guard = lock_interp();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(path.clone()));
    let items = if flattened {
        load_module_with_imports(&path, &mut HashSet::new())
            .map_err(|e| format!("load {}: {e}", path.display()))?
            .items
    } else {
        let source = std::fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        Parser::new(&source)
            .parse()
            .map_err(|e| format!("parse {}: {e}", path.display()))?
            .items
    };
    rt_capture_stdout_start();
    let res = interpreter::evaluate_module(&items);
    let out = rt_capture_stdout_stop();
    interpreter::set_current_file(None);
    res.map_err(|e| format!("{e}"))?;
    Ok(out)
}

fn run_jit_source_capture(source: &str) -> (i64, String) {
    let ast = Parser::new(source).parse().expect("parse");
    let hir_module = hir::lower_lenient(&ast).expect("HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("MIR");
    let mut jit = JitCompiler::new_static().expect("Cranelift JIT");
    jit.compile_module(&mir_module).expect("compile");
    rt_capture_stdout_start();
    let rc = unsafe { jit.call_i64_void("main").expect("execute main") };
    let out = rt_capture_stdout_stop();
    (rc, out)
}

#[test]
fn cross_module_before_advice_and_denial_work_in_interpreter() {
    for flattened in [false, true] {
        let out = run_interpreter_fixture(flattened)
            .unwrap_or_else(|e| panic!("interpreter fixture (flattened={flattened}) failed: {e}"));
        let lines: Vec<&str> = out.lines().map(|l| l.trim()).filter(|l| !l.is_empty()).collect();
        assert_eq!(
            lines,
            vec!["7 1", "err no entry", "3 1"],
            "flattened={flattened} stdout={out:?}"
        );
    }
}

#[test]
fn before_advice_denial_rejects_non_result_target_in_interpreter() {
    let src = r#"
fn deny() -> Result<(), text>:
    Err("blocked")

fn secret() -> i64:
    42

on pc{ execution(* secret(..)) } use deny before priority 10

fn main() -> i64:
    secret()
"#;
    let _guard = lock_interp();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(src).parse().expect("parse");
    let err = interpreter::evaluate_module(&module.items)
        .expect_err("non-Result target denied by before advice must error");
    let msg = format!("{err}");
    assert!(msg.contains("denied") && msg.contains("blocked"), "err={msg}");
}

#[test]
fn before_advice_and_result_denial_work_in_jit() {
    let src = r#"
var calls: i64 = 0

fn seen() -> i64:
    calls

fn note():
    calls = calls + 1

fn deny() -> Result<(), text>:
    Err("no entry")

fn read_secret() -> i64:
    7

fn open_door() -> Result<i64, text>:
    Ok(1)

fn plain() -> i64:
    3

on pc{ execution(* read_secret(..)) } use note before priority 10
on pc{ execution(* open_door(..)) } use deny before priority 10

fn main() -> i64:
    val s = read_secret()
    if s != 7:
        return 1
    if seen() != 1:
        return 2
    match open_door():
        case Ok(n):
            return 3
        case Err(e):
            if e != "no entry":
                return 4
    if plain() != 3:
        return 5
    if seen() != 1:
        return 6
    0
"#;
    let (rc, _out) = run_jit_source_capture(src);
    assert_eq!(rc, 0);
}

#[test]
fn before_advice_denial_panics_on_non_result_target_in_jit() {
    if std::env::var("SIMPLE_TEST_AOP_DENY_CHILD").is_ok() {
        let src = r#"
fn deny() -> Result<(), text>:
    Err("blocked")

fn secret() -> i64:
    42

on pc{ execution(* secret(..)) } use deny before priority 10

fn main() -> i64:
    secret()
"#;
        let _ = run_jit_source_capture(src);
        panic!("expected non-Result before-advice denial to panic in JIT");
    }

    let exe = std::env::current_exe().expect("current_exe");
    let out = std::process::Command::new(&exe)
        .arg("--exact")
        .arg("before_advice_denial_panics_on_non_result_target_in_jit")
        .arg("--nocapture")
        .env("SIMPLE_TEST_AOP_DENY_CHILD", "1")
        .output()
        .expect("spawn child");
    assert_ne!(
        out.status.code(),
        Some(0),
        "stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("denied"), "stderr={stderr}");
}
