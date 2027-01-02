//! Bugs: same_named_type_or_module_val_accepted_silently_2026-12-23 and the seed
//! half of interpolation_struct_tuple_dict_print_labels_not_values_2026-12-26.

use simple_compiler::codegen::JitCompiler;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use std::collections::HashSet;
use std::path::Path;
use std::sync::Mutex;

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn run_interp(src: &str) -> Result<i32, String> {
    let _guard = INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let parsed = Parser::new(src).parse().map_err(|e| format!("parse: {e}"))?;
    interpreter::evaluate_module(&parsed.items).map_err(|e| format!("{e}"))
}

fn run_jit(src: &str) -> Result<i64, String> {
    let parsed = Parser::new(src).parse().map_err(|e| format!("parse: {e}"))?;
    let hir_module = hir::lower(&parsed).map_err(|e| format!("hir: {e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("mir: {e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("jit init: {e}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("jit compile: {e}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("jit run: {e}")) }
}

#[test]
fn second_type_or_module_value_of_one_name_is_refused_by_the_loader_and_the_interpreter() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../test/fixtures/repro/duplicate_top_level_decl/type_and_val_twice.spl");
    // Every run and build lane that starts from a file loads it here.
    let loaded = load_module_with_imports(&path, &mut HashSet::new()).unwrap_err().to_string();
    assert!(loaded.contains("type_and_val_twice.spl: "), "names the file: {loaded}");
    let evaluated = run_interp(&std::fs::read_to_string(&path).unwrap()).unwrap_err();
    for error in [loaded, evaluated] {
        assert!(error.contains("duplicate struct `P`: defined at line 2 and again at line 5"), "got: {error}");
        assert!(error.contains("duplicate module-level val `LIMIT`: defined at line 9 and again at line 10"), "got: {error}");
    }
}

#[test]
fn one_name_in_two_files_loads() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../test/fixtures/repro/duplicate_top_level_decl/shared_names.spl");
    load_module_with_imports(&path, &mut HashSet::new()).expect("each file has its own names");
}

#[test]
fn local_shadowing_and_reassignment_still_run_in_interpreter_and_jit() {
    let src = "struct P:\n    a: i64\nval LIMIT: i64 = 1\nvar total: i64 = 1\nfn add(n: i64) -> i64:\n    val LIMIT = n\n    LIMIT\nfn main() -> i64:\n    total = 4\n    val p = P(a: 7)\n    p.a + add(30) + total + LIMIT\n";
    assert_eq!(run_interp(src).unwrap(), 42);
    assert_eq!(run_jit(src).unwrap(), 42);
}

#[test]
fn interpreter_prints_fields_in_declaration_order() {
    // Eight fields: a hash order matches the declaration once in 40320 runs.
    let src = r#"
struct Wide:
    zeta: i64
    alpha: i64
    mid: i64
    beta: i64
    omega: i64
    chi: i64
    kappa: i64
    delta: i64

class Holder:
    z: i64
    a: Wide

fn main() -> i64:
    val h = Holder(a: Wide(delta: 8, kappa: 7, chi: 6, omega: 5, beta: 4, mid: 3, alpha: 2, zeta: 1), z: 9)
    val want = "Holder(z: 9, a: Wide(zeta: 1, alpha: 2, mid: 3, beta: 4, omega: 5, chi: 6, kappa: 7, delta: 8))"
    if "{h}" == want: 42 else: 1
"#;
    assert_eq!(run_interp(src).unwrap(), 42);
}
