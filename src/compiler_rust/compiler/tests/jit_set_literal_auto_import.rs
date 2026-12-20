//! Regression tests for `jit_set_literal_global_load_unresolved_2026-12-06`.
//!
//! `s{...}` (desugared at parse time to `Set.from([...])`) and `Set.from(...)`
//! without an explicit `use ...Set` import must resolve `Set` in both the
//! Cranelift JIT lane (no `GlobalLoad: unresolved identifier 'Set'` demotion)
//! and the interpreter lane.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::{
    clear_interpreter_state, clear_module_cache, evaluate_module_owned, set_current_file,
};
use simple_compiler::pipeline::module_loader::{
    flatten_auto_set_import_if_needed, load_module_with_imports, load_module_with_imports_deferring_lazy,
};
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

fn run_file_jit(source: &str) -> i64 {
    simple_runtime::register_static_runtime_symbols();
    let dir = tempdir().expect("tempdir");
    let main_path = dir.path().join("repro.spl");
    fs::write(&main_path, source).expect("write repro.spl");

    let ast = load_module_with_imports(&main_path, &mut HashSet::new()).expect("load_module_with_imports");
    let hir_module = hir::lower(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir_jit_with_coverage(&hir_module, false, None).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module)
        .expect("JIT must compile Set literal without unresolved GlobalLoad('Set')");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn run_file_interpreted(source: &str) -> i32 {
    clear_module_cache();
    clear_interpreter_state();
    let dir = tempdir().expect("tempdir");
    let main_path = dir.path().join("repro.spl");
    fs::write(&main_path, source).expect("write repro.spl");

    set_current_file(Some(main_path.clone()));
    let module = load_module_with_imports_deferring_lazy(&main_path, &mut HashSet::new()).expect("load module");
    let res = evaluate_module_owned(module.items).expect("interpreter eval");
    set_current_file(None);
    res
}

#[test]
fn set_literal_without_explicit_import_compiles_and_runs_in_jit() {
    let source = r#"
fn main() -> i64:
    val s = s{1, 2, 3, 2}
    val t = Set.from([3, 4])
    val u = s.union(t)
    u.len()
"#;
    assert_eq!(run_file_jit(source), 4);
}

#[test]
fn set_literal_without_explicit_import_runs_in_interpreter() {
    let source = r#"
fn main() -> i64:
    val s = s{1, 2, 3, 2}
    val t = Set.from([3, 4])
    val u = s.union(t)
    u.len()
"#;
    assert_eq!(run_file_interpreted(source), 4);
}

#[test]
fn in_memory_set_literal_without_import_flattens_and_runs_in_jit() {
    simple_runtime::register_static_runtime_symbols();
    let source = r#"
fn main() -> i64:
    val s = s{10, 20, 30, 20}
    s.len()
"#;
    let mut ast = Parser::new(source).parse().expect("parse");
    let cwd = std::env::current_dir().expect("cwd");
    flatten_auto_set_import_if_needed(&mut ast, &cwd, simple_common::target::TargetArch::host())
        .expect("flatten_auto_set_import_if_needed");
    let hir_module = hir::lower(&ast).expect("HIR lower");
    let mir_module = mir::lower_to_mir_jit_with_coverage(&hir_module, false, None).expect("MIR lower");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module)
        .expect("JIT must compile in-memory Set literal without GlobalLoad('Set')");
    let rc = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(rc, 3);
}

#[test]
fn local_user_set_type_is_not_overridden_by_auto_import() {
    let source = r#"
struct Set:
    v: i64

    static fn from(items: [i64]) -> Set:
        Set(v: items.len() + 100)

fn main() -> i64:
    val s = s{1, 2, 3}
    s.v
"#;
    assert_eq!(run_file_jit(source), 103);
    assert_eq!(run_file_interpreted(source), 103);
}
