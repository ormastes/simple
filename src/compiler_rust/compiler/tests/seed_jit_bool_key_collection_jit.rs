//! Regression test for `seed_jit_bool_not_found_in_list_or_dict_remove_2026-12-26`.
//!
//! `try_compile_builtin_method_call` boxed integer keys/needles for
//! `rt_index_get`, `rt_get`, `rt_dict_remove`, `rt_collection_remove`, and
//! `rt_contains`, but omitted `TypeId::BOOL`, so `bool` reached those runtime
//! entrypoints as raw `0`/`1` (colliding with `TAG_INT`/`TAG_HEAP`).

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;

const SOURCE: &str = r#"
fn list_contains_typed(xs: [bool], target: bool) -> bool:
    xs.contains(target)

fn dict_has_typed(d: Dict<bool, i64>, k: bool) -> bool:
    d.has(k)

fn dict_contains_key_typed(d: Dict<bool, i64>, k: bool) -> bool:
    d.contains_key(k)

fn dict_get_typed(d: Dict<bool, i64>, k: bool) -> i64?:
    d.get(k)

fn dict_remove_typed(d: Dict<bool, i64>, k: bool) -> i64:
    d.remove(k)
    d.len()

fn opt_unwrap_or_bool(x: bool?, d: bool) -> bool:
    x.unwrap_or(d)

fn main() -> i64:
    val a = [true, false]
    val b = [false]
    if not a.contains(true):
        return 1
    if not a.contains(false):
        return 2
    if not b.contains(false):
        return 3
    if b.contains(true):
        return 4
    if not [true, false].contains(true):
        return 5
    if not [true, false].contains(false):
        return 6
    if [false].contains(true):
        return 7
    if not list_contains_typed(a, true):
        return 8
    if list_contains_typed(b, true):
        return 9
    if not (true in a):
        return 10
    if true in b:
        return 11

    var d: Dict<bool, i64> = {true: 1, false: 2}
    if d.get(true) != Some(1):
        return 12
    if d.get(false) != Some(2):
        return 13
    if not d.has(true):
        return 14
    if not d.contains_key(false):
        return 15
    if not dict_has_typed(d, true):
        return 16
    if not dict_contains_key_typed(d, false):
        return 17
    if dict_get_typed(d, true) != Some(1):
        return 18

    d.remove(false)
    if d.len() != 1:
        return 19
    if d.has(false):
        return 20
    if not d.has(true):
        return 21

    # Dict<bool, i64> index write, read, and typed remove.
    d[false] = 22
    if d.get(false) != Some(22):
        return 22
    if not d.has(false):
        return 23
    d[true] = 11
    if d.get(true) != Some(11):
        return 24

    val rem_len = dict_remove_typed(d, true)
    if rem_len != 1:
        return 25
    if d.has(true):
        return 26
    if not d.has(false):
        return 27

    var none_b: bool? = nil
    if opt_unwrap_or_bool(none_b, false):
        return 28
    if not opt_unwrap_or_bool(none_b, true):
        return 29

    # Untyped dict with bool keys written through index/set/insert and removed/read.
    var u = {}
    u[true] = 100
    u.set(false, 200)
    if u.get(true) != 100:
        return 30
    if u.get(false) != 200:
        return 31
    if not u.has(false):
        return 32
    u.remove(false)
    if u.len() != 1:
        return 33
    if u.has(false):
        return 34
    if not u.has(true):
        return 35

    return 0
"#;

const REPRO_IF_SOURCE: &str = r#"
fn check_if_contains() -> i64:
    if [true, false].contains(true):
        return 1
    return 0

fn main() -> i64:
    check_if_contains()
"#;

fn run_interpreter(source_text: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{source_text}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("source must parse for interpreter");
    interpreter::evaluate_module(&module.items).expect("source must run in interpreter") as i64
}

fn run_jit(source_text: &str) -> i64 {
    let ast = Parser::new(source_text).parse().expect("source must parse for JIT");
    let hir_module = hir::lower(&ast).expect("source must lower to HIR");
    let mir_module = mir::lower_to_mir(&hir_module).expect("source must lower to MIR");
    let mut jit = JitCompiler::new_static().expect("static Cranelift JIT");
    jit.compile_module(&mir_module).expect("MIR must compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

#[test]
fn bool_list_contains_and_dict_key_ops_match_interpreter_and_jit() {
    let interpreted = run_interpreter(SOURCE);
    let jit = run_jit(SOURCE);
    assert_eq!(interpreted, 0, "interpreter failed at row {interpreted}");
    assert_eq!(jit, 0, "static Cranelift JIT failed at row {jit}");
}

#[test]
fn inline_bool_list_contains_in_if_condition_matches_interpreter_and_jit() {
    let interpreted = run_interpreter(REPRO_IF_SOURCE);
    let jit = run_jit(REPRO_IF_SOURCE);
    assert_eq!(interpreted, 1, "interpreter returned {interpreted}");
    assert_eq!(jit, 1, "static Cranelift JIT returned {jit}");
}
