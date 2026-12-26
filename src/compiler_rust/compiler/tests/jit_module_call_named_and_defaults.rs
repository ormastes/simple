//! Calls through a module name (`five.pair(b: 2, a: 1)`, `five.opt(1)`) must
//! bind named arguments to the resolved function's parameters, fill omitted
//! defaults in callee scope, preserve source evaluation order, and report
//! missing/unknown/excess arguments — matching direct named imports.
//!
//! Regression: `seed_jit_module_call_ignores_argument_names_and_defaults_2026-12-25`

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, mir};
use std::collections::{HashMap, HashSet};
use std::fs;
use tempfile::tempdir;

fn lower_pkg(modules: &[(&str, &str)], main: &str) -> Result<hir::HirModule, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    for (name, source) in modules {
        let path = pkg.join(format!("{name}.spl"));
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&path, source).unwrap();
    }
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main).unwrap();

    simple_compiler::interpreter::set_current_file(Some(main_path.clone()));
    let mut ast =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
            .map_err(|e| format!("load: {e}"))?;
    simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut ast);
    let project_hint = simple_compiler::pipeline::native_single_file_project_hint(&main_path);
    let res = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &ast,
        &main_path,
        project_hint.as_deref(),
        HashMap::new(),
    )
    .map_err(|e| format!("{e}"));
    simple_compiler::interpreter::set_current_file(None);
    res
}

fn jit_run_pkg(modules: &[(&str, &str)], main: &str) -> i64 {
    let hir_module = lower_pkg(modules, main).unwrap_or_else(|e| panic!("HIR lowering failed: {e}"));
    let mir_module = mir::lower_to_mir(&hir_module).unwrap_or_else(|e| panic!("MIR lowering failed: {e}"));
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module)
        .unwrap_or_else(|e| panic!("JIT compile failed: {e}"));
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

const FIVE: &str = r#"
const DEFAULT_B: i64 = 7

pub fn pair(a: i64, b: i64) -> i64:
    a * 10 + b

pub fn opt(a: i64, b: i64 = 7) -> i64:
    a * 10 + b

pub fn opt_const(a: i64, b: i64 = DEFAULT_B) -> i64:
    a * 10 + b

pub fn triple(a: i64, b: i64 = 2, c: i64 = 3) -> i64:
    a * 100 + b * 10 + c
"#;

#[test]
fn module_call_binds_named_args_and_defaults_in_jit() {
    let code = jit_run_pkg(
        &[("five", FIVE)],
        r#"use pkg.five

fn main() -> i64:
    if five.pair(b: 2, a: 1) != 12:
        return 1
    if five.opt(1) != 17:
        return 2
    if five.opt(1, b: 9) != 19:
        return 3
    if five.opt(b: 9, a: 1) != 19:
        return 4
    if five.opt_const(1) != 17:
        return 5
    if five.triple(1) != 123:
        return 6
    if five.triple(1, c: 9) != 129:
        return 7
    if five.triple(c: 8, a: 4) != 428:
        return 8
    0
"#,
    );
    assert_eq!(code, 0, "module call named/default check failed at case {code}");
}

#[test]
fn module_alias_and_reexport_bind_named_args_and_defaults_in_jit() {
    let aliased = jit_run_pkg(
        &[("five", FIVE)],
        r#"use pkg.five as f

fn main() -> i64:
    if f.pair(b: 2, a: 1) != 12:
        return 1
    if f.opt(1) != 17:
        return 2
    0
"#,
    );
    assert_eq!(aliased, 0, "aliased module call failed at case {aliased}");

    let reexport = jit_run_pkg(
        &[
            ("five", FIVE),
            ("facade", "export use pkg.five.{pair, opt}\n"),
        ],
        r#"use pkg.facade

fn main() -> i64:
    if facade.pair(b: 2, a: 1) != 12:
        return 1
    if facade.opt(1) != 17:
        return 2
    0
"#,
    );
    assert_eq!(reexport, 0, "reexport module call failed at case {reexport}");
}

#[test]
fn module_call_preserves_source_evaluation_order_for_named_args() {
    let code = jit_run_pkg(
        &[("five", FIVE)],
        r#"use pkg.five

var counter: i64 = 0

fn next() -> i64:
    counter = counter + 1
    counter

fn main() -> i64:
    val r = five.pair(b: next(), a: next())
    if r != 21:
        return r
    0
"#,
    );
    assert_eq!(code, 0, "source eval order failed: {code}");
}

#[test]
fn module_call_rejects_bad_named_and_positional_arity() {
    let missing = lower_pkg(
        &[("five", FIVE)],
        "use pkg.five\n\nfn main() -> i64:\n    five.pair(a: 1)\n",
    );
    assert!(missing.is_err(), "missing required named arg must fail lowering");

    let unknown = lower_pkg(
        &[("five", FIVE)],
        "use pkg.five\n\nfn main() -> i64:\n    five.pair(a: 1, c: 2)\n",
    );
    assert!(unknown.is_err(), "unknown named arg must fail lowering");

    let excess = lower_pkg(
        &[("five", FIVE)],
        "use pkg.five\n\nfn main() -> i64:\n    five.pair(1, 2, 3)\n",
    );
    assert!(excess.is_err(), "excess positional arg must fail lowering");
}
