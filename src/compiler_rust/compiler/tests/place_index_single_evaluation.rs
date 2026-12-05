//! An index expression on an assignment place runs exactly once, and the
//! declared-`[uN]` field coercion still applies to plain index places.
//!
//! `is_pure_place_expr` (interpreter/node_exec.rs) gates an extra
//! `resolve_place(receiver)` done only to read a declared `[uN]` field type.
//! It treated a nested index (`x[o[1]].f[0] = v`) as pure, so that extra
//! resolution could evaluate `o[1]` -- a user `__getitem__` -- a second time.
//! Bug: doc/08_tracking/bug/seed_place_expr_nested_index_runs_getitem_twice_2026-12-01.md
use simple_compiler::interpreter;
use std::collections::HashSet;
use std::fs;
use tempfile::tempdir;

const HEAD: &str = "var hits: i64 = 0

struct Idx:
    base: i64
    fn __getitem__(i: i64) -> i64:
        hits = hits + 1
        self.base + i

class Hdr:
    f: [u64]

val HIGH_BIT: i64 = (1 as i64) << 63

";

fn run_main(body: &str) -> Result<i32, String> {
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, format!("{HEAD}fn main() -> i64:\n{body}")).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

#[test]
fn nested_getitem_index_in_field_index_place_runs_once() {
    let body = "    val o = Idx(base: -1)\n    val x = [Hdr(f: [0, 0])]\n    x[o[1]].f[0] = 5\n    hits * 100 + x[0].f[0]\n";
    // hits == 1 and the element was stored -> 105.
    assert_eq!(run_main(body), Ok(105));
}

#[test]
fn nested_getitem_index_in_field_index_place_runs_once_for_a_mutable_root() {
    let body = "    val o = Idx(base: -1)\n    var x = [Hdr(f: [0, 0])]\n    x[o[1]].f[1] = 7\n    hits * 100 + x[0].f[1]\n";
    assert_eq!(run_main(body), Ok(107));
}

#[test]
fn plain_field_index_store_still_coerces_to_u64() {
    // `a.f[i] = v` with `f: [u64]`: the high-bit value is stored as u64.
    let body = "    val a = Hdr(f: [0, 0])\n    val i = 1\n    a.f[i] = HIGH_BIT | 5\n    if a.f[1] >= 0: 1 else: 0\n";
    assert_eq!(run_main(body), Ok(1));
}

#[test]
fn indexed_root_field_index_store_still_coerces_to_u64() {
    // `a[i].f[j] = v` with `f: [u64]`: identifier indices stay on the coercing path.
    let body = "    val a = [Hdr(f: [0, 0])]\n    val i = 0\n    val j = 1\n    a[i].f[j] = HIGH_BIT | 5\n    if a[0].f[1] >= 0: 1 else: 0\n";
    assert_eq!(run_main(body), Ok(1));
}
