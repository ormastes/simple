//! `module.f(...)` resolves through the named module namespace, never a
//! bare-name lookup that picks another module's or the program's own function.
//! Bug: interp_module_call_takes_same_named_function_of_another_module_2026-12-25

use std::collections::HashSet;
use std::fs;
use std::sync::{Mutex, MutexGuard};

use simple_compiler::interpreter;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use tempfile::tempdir;

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn eval_main(main_path: &std::path::Path) -> i32 {
    let _guard: MutexGuard<'_, ()> = INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = load_module_with_imports(main_path, &mut HashSet::new()).expect("load module");
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let rc = interpreter::evaluate_module(&module.items).expect("evaluate module");
    interpreter::set_current_file(None);
    rc
}

#[test]
fn module_alias_calls_and_values_stay_isolated() {
    let dir = tempdir().unwrap();
    fs::write(
        dir.path().join("a.spl"),
        "pub fn bump(n: i64) -> i64: n + 37\npub fn halve(n: i64) -> i64: n / 2\n",
    )
    .unwrap();
    fs::write(dir.path().join("b.spl"), "pub fn bump(n: i64) -> i64: n + 100\n").unwrap();
    let main_path = dir.path().join("main.spl");
    fs::write(
        &main_path,
        "use a as helper\nuse b as other\nfn halve(n: i64) -> i64: n + 999\nfn main() -> i64:\n    val f = helper.bump\n    val g = other.bump\n    if helper.bump(3) != 40: return 1\n    if other.bump(3) != 103: return 2\n    if helper.halve(10) != 5: return 3\n    if halve(10) != 1009: return 4\n    if f(3) != 40: return 5\n    if g(3) != 103: return 6\n    0\n",
    )
    .unwrap();
    assert_eq!(eval_main(&main_path), 0);
}
