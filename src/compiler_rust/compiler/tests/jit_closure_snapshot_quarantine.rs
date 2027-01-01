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
    let arrays = rt_heap_live_count_by_kind(HeapObjectType::Array as i64);
    assert_eq!(jit_run(src), want, "jit");
    let leaked = rt_heap_live_count_by_kind(HeapObjectType::Closure as i64) - closures;
    assert!((0..16).contains(&leaked), "{leaked} closures left live");
    let leaked = rt_heap_live_count_by_kind(HeapObjectType::Array as i64) - arrays;
    assert!((0..16).contains(&leaked), "{leaked} arrays left live");
    simple_runtime::value::heap::array_free_quarantine_count() - before
}

fn two_closure_loop(setup: &str, second: &str) -> String {
    format!(
        "fn main() -> i64:\n    var a = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]\n{setup}    var total = 0\n    var i = 0\n    while i < 2000:\n        val f = \\: a[15] + 1\n        a[0] = i\n        total = total + f()\n        val g = {second}\n        total = total + g()\n        i = i + 1\n    total\n"
    )
}

#[test]
fn two_closures_same_array_free_the_snapshot_every_iteration() {
    let frees = jit_frees(&two_closure_loop("", "\\: a.len()"), 64000);
    assert_eq!(frees, 2000, "one creation snapshot of f per iteration");
}

#[test]
fn two_closures_different_arrays_free_the_snapshot_every_iteration() {
    let frees = jit_frees(&two_closure_loop("    var b = [1]\n", "\\: b.len()"), 34000);
    assert_eq!(frees, 2000, "one creation snapshot of f per iteration");
}

#[test]
fn two_closures_writing_second_frees_both_copies_every_iteration() {
    let frees = jit_frees(&two_closure_loop("", "\\: a.push(1).len()"), 66000);
    assert_eq!(frees, 4000, "f's snapshot and g's call-entry copy per iteration");
}

// ---------------------------------------------------------------------------
// Early exits: a `continue`, `break` or `return` that leaves the list
// declaring an only-called closure releases its snapshot on that edge.
// ---------------------------------------------------------------------------

const ARR16: &str = "[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]";

#[test]
fn continue_past_the_declaring_list_frees_the_snapshot() {
    let src = format!("fn main() -> i64:\n    var a = {ARR16}\n    var t = 0\n    var i = 0\n    while i < 2000:\n        i = i + 1\n        val f = \\: a[15] + 1\n        a[0] = i\n        t = t + f()\n        if i % 2 == 0:\n            continue\n        t = t + 1\n    t\n");
    assert_eq!(jit_frees(&src, 33000), 2000, "one snapshot per iteration");
}

#[test]
fn break_out_of_an_inner_loop_frees_the_snapshot() {
    let src = format!("fn main() -> i64:\n    var a = {ARR16}\n    var t = 0\n    var i = 0\n    while i < 2000:\n        i = i + 1\n        while true:\n            val f = \\: a[15] + 1\n            a[0] = i\n            t = t + f()\n            break\n    t\n");
    assert_eq!(jit_frees(&src, 32000), 2000, "one snapshot per iteration");
}

#[test]
fn early_return_frees_the_snapshot() {
    let src = format!("fn main() -> i64:\n    var a = {ARR16}\n    var i = 0\n    var t = 0\n    while i < 2000:\n        val f = \\: a[15] + 1\n        a[0] = i\n        i = i + 1\n        if i == 2000:\n            return t + f()\n        t = t + f()\n    0\n");
    assert_eq!(jit_frees(&src, 32000), 2000, "including the last, early-return edge");
}

/// `f` called only from inside another only-called closure: `g`'s calls
/// are `f`'s, and the snapshot dies with the list declaring `f`.
#[test]
fn snapshot_of_a_closure_called_through_another_is_freed() {
    let src = format!("fn main() -> i64:\n    var a = {ARR16}\n    var t = 0\n    var i = 0\n    while i < 2000:\n        val f = \\: a[15] + 1\n        a[0] = i\n        val g = \\: f()\n        t = t + g()\n        i = i + 1\n    t\n");
    assert_eq!(jit_frees(&src, 32000), 2000, "one snapshot per iteration");
}

#[test]
fn a_length_only_capture_retains_the_original_size_without_an_array_copy() {
    let src = "fn main() -> i64:\n    var a = [1, 2]\n    var total = 0\n    var i = 0\n    while i < 100:\n        val size = \\: a.len()\n        a.push(i)\n        total = total + size()\n        i = i + 1\n    total\n";
    assert_eq!(jit_frees(src, 5150), 0, "capturing only a length requires no snapshot array");
}

#[test]
fn a_call_inside_a_future_keeps_the_array_capture_window_open() {
    // The parent's write follows future creation. The future can call the
    // closure later, so its creation must have captured a private array.
    let src = "fn main() -> i64:\n    var a = [1, 2]\n    val read = \\: a[0]\n    val pending = future(read())\n    a[0] = 7\n    0\n";
    assert_array_capture_copied(src, false);
}

#[test]
fn an_actor_operand_mutates_the_parent_before_spawn() {
    let src = "fn main() -> i64:\n    var a = [7, 11]\n    val read = \\: a[a.len() - 1]\n    val actor = spawn(a.push(9))\n    read()\n";
    assert_array_capture_copied(src, true);
}

fn assert_array_capture_copied(src: &str, actor: bool) {
    let ast = Parser::new(src).parse().expect("parse");
    let hir_module = hir::lower(&ast).expect("lower HIR");
    let module = mir::lower_to_mir_jit(&hir_module).expect("lower JIT MIR");
    let main = module.functions.iter().find(|f| f.name == "main").expect("main");
    let instructions: Vec<_> = main.blocks.iter().flat_map(|b| &b.instructions).collect();
    if actor {
        assert!(instructions.iter().any(|i| matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_actor_spawn")));
    } else {
        assert!(instructions.iter().any(|i| matches!(i, mir::MirInst::FutureCreate { .. })));
    }
    let copies: HashSet<_> = instructions.iter().filter_map(|inst| match inst {
        mir::MirInst::Call { dest: Some(dest), target, .. } if target.name() == "rt_array_copy" => Some(*dest),
        _ => None,
    }).collect();
    assert!(instructions.iter().any(|inst| matches!(inst,
        mir::MirInst::ClosureCreate { captures, .. } if captures.iter().any(|reg| copies.contains(reg))
    )), "a parent write must not reach the saved closure");
}


#[test]
fn deferred_calls_release_the_iteration_snapshot_after_the_last_read() {
    let src = r#"fn main() -> i64:
    var a = [0, 1]
    var i = 0
    var sum = 0
    while i < 100:
        val read = \: a[0]
        defer:
            sum = sum + read()
        a[0] = i + 1
        i = i + 1
        var inner = 0
        while inner < 2:
            inner = inner + 1
            if inner == 1:
                continue
            break
        if i < 100:
            continue
        break
    sum
"#;
    assert_eq!(jit_frees(src, 4950), 100);
}

#[test]
fn iterating_a_mutated_capture_releases_both_arrays_on_each_call() {
    let source = r#"fn main() -> i64:
    var values = [2, 3]
    val read = \k:
        for x in values:
            values.pop()
            if x > k:
                return x
        0
    var total = 0
    var i = 0
    while i < 100:
        total = total + read((i % 2) * 4)
        i = i + 1
    total
"#;
    assert_eq!(jit_frees(source, 100), 200);
}
