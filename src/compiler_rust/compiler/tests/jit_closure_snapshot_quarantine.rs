//! Todo 1139: a closure's creation snapshot of a captured array is released
//! at the end of the block declaring the closure ONLY when the body cannot
//! hand the capture out (`capture_copy::copy_stays_private`). `val f = \: a`
//! followed by `out = f()` keeps the snapshot alive in `out`; releasing it
//! was a use-after-free.
//!
//! Each case builds an only-called closure, writes the captured array in the
//! parent after the creation (so a creation snapshot exists), lets the body
//! hand the snapshot out, and reads it after the declaring block has ended.
//!
//! Run with `SIMPLE_ARRAY_FREE_QUARANTINE=1` on the command line (the tests
//! also set it before their first array free): a freed array is never
//! reused, and its header is poisoned (null buffer, huge length), so a later
//! use crashes the process (SIGSEGV in JIT code; a registry lookup aborts)
//! instead of reading a default. Run one test per process
//! (`--exact --test-threads=1`) so a crash is attributable.
//! The interpreter (capture by value) is the oracle for every expected value.

use std::collections::HashSet;
use std::fs;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::{rt_heap_live_count_by_kind, HeapObjectType};

fn jit_run(src: &str) -> i64 {
    std::env::set_var("SIMPLE_ARRAY_FREE_QUARANTINE", "1");
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .expect("load");
    let hir_module = hir::lower(&module).expect("hir");
    let mir_module = mir::lower_to_mir_jit(&hir_module).expect("mir");
    let mut jit = JitCompiler::new_static().expect("jit");
    jit.compile_module(&mir_module).expect("compile");
    unsafe { jit.call_i64_void("main").expect("main must execute") }
}

fn interp_run(src: &str) -> i64 {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = Parser::new(&source).parse().expect("parse");
    interpreter::evaluate_module(&module.items).map(i64::from).expect("interpret")
}

fn check(src: &str, want: i64) {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(interp_run(src), want, "interpreter oracle");
    assert_eq!(jit_run(src), want, "jit");
}

/// u1a: the body returns the capture itself.
#[test]
fn u1a_snapshot_returned_by_the_body_is_not_released() {
    check(
        "fn main() -> i64:\n    var a = [1, 2]\n    var out = [0]\n    if a.len() > 0:\n        val f = \\: a\n        a.push(3)\n        out = f()\n    var junk = [7, 7, 7, 7]\n    junk.push(8)\n    out.len() * 10 + out[0]\n",
        21,
    );
}

/// u1b: the body stores the capture into a struct field.
#[test]
fn u1b_snapshot_stored_in_a_field_is_not_released() {
    check(
        "struct Holder:\n    items: [i64]\n\nfn main() -> i64:\n    var a = [1, 2]\n    var h = Holder(items: [0])\n    if a.len() > 0:\n        val f = \\: Holder(items: a)\n        a.push(3)\n        h = f()\n    var junk = [7, 7, 7, 7]\n    junk.push(8)\n    h.items.len() * 10 + h.items[0]\n",
        21,
    );
}

/// u1b: the body stores the capture into an array.
#[test]
fn u1b_snapshot_stored_in_an_array_is_not_released() {
    check(
        "fn main() -> i64:\n    var a = [1, 2]\n    var out = [[0]]\n    if a.len() > 0:\n        val f = \\: [a, [5]]\n        a.push(3)\n        out = f()\n    var junk = [7, 7, 7, 7]\n    junk.push(8)\n    out[0].len() * 10 + out[0][0]\n",
        21,
    );
}

/// u1c: the body passes the capture on to a call that hands it back.
#[test]
fn u1c_snapshot_passed_to_a_call_is_not_released() {
    check(
        "fn keep(x: [i64]) -> [i64]:\n    x\n\nfn main() -> i64:\n    var a = [1, 2]\n    var out = [0]\n    if a.len() > 0:\n        val f = \\: keep(a)\n        a.push(3)\n        out = f()\n    var junk = [7, 7, 7, 7]\n    junk.push(8)\n    out.len() * 10 + out[0]\n",
        21,
    );
}

// ---------------------------------------------------------------------------
// Two closures in one loop body: each creation snapshot and call-entry copy
// is released on its own. A capture-all lambda (`\: ..`) lists every local
// in scope, `f` included; that list entry alone used to make `f` look
// escaping, so its snapshot was never freed (176 B per iteration).
// ---------------------------------------------------------------------------

static SERIAL: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Runs `src` under the quarantine and answers the arrays it freed. Also
/// checks that the loop leaves no closure objects behind: a capture-all
/// lambda that seated an earlier only-called closure kept it from its
/// block-end release (one closure per iteration).
fn jit_frees(src: &str, want: i64) -> usize {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(interp_run(src), want, "interpreter oracle");
    std::env::set_var("SIMPLE_ARRAY_FREE_QUARANTINE", "1");
    let before = simple_runtime::value::heap::array_free_quarantine_count();
    let closures = rt_heap_live_count_by_kind(HeapObjectType::Closure as i64);
    assert_eq!(jit_run(src), want, "jit");
    let leaked = rt_heap_live_count_by_kind(HeapObjectType::Closure as i64) - closures;
    assert!(leaked < 16, "{leaked} closures left live");
    simple_runtime::value::heap::array_free_quarantine_count() - before
}

fn two_closure_loop(second: &str) -> String {
    format!(
        "fn main() -> i64:\n    var a = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]\n    var b = [1]\n    var total = 0\n    var i = 0\n    while i < 2000:\n        val f = \\: a.len()\n        a[0] = i\n        total = total + f()\n        val g = {second}\n        total = total + g()\n        i = i + 1\n    total\n"
    )
}

#[test]
fn two_closures_same_array_free_the_snapshot_every_iteration() {
    let frees = jit_frees(&two_closure_loop("\\: a.len()"), 64000);
    assert_eq!(frees, 2000, "one creation snapshot of f per iteration");
}

#[test]
fn two_closures_different_arrays_free_the_snapshot_every_iteration() {
    let frees = jit_frees(&two_closure_loop("\\: b.len()"), 34000);
    assert_eq!(frees, 2000, "one creation snapshot of f per iteration");
}

#[test]
fn two_closures_writing_second_frees_both_copies_every_iteration() {
    let frees = jit_frees(&two_closure_loop("\\: a.push(1).len()"), 66000);
    assert_eq!(frees, 4000, "f's snapshot and g's call-entry copy per iteration");
}
