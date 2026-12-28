//! Todo 1139: closures capture enclosing locals BY VALUE. The interpreter
//! snapshots a captured array when the closure is built and starts every call
//! from that snapshot; the seed JIT seated the array HANDLE, so a `push` in
//! the body reached the parent (`var a = [1]; val f = \: a.push(2)`, three
//! calls, `a.len()` was 4 under the JIT and 1 under the interpreter) and a
//! parent write after the closure was built reached the closure.
//!
//! Every case runs both engines; the interpreter is the oracle.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};
use simple_parser::Parser;
use simple_runtime::value::heap::{rt_heap_live_count_by_kind, HeapObjectType};

static SERIAL: Mutex<()> = Mutex::new(());

fn jit_compile(src: &str) -> Result<JitCompiler, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    // The CLI's JIT lane (`lower_to_mir_jit`): the copies and their frees
    // are emitted only where block-end array releases are on.
    let mir_module = mir::lower_to_mir_jit(&hir_module).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    Ok(jit)
}

fn jit_run(src: &str) -> Result<i64, String> {
    let jit = jit_compile(src)?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

fn interp_run(src: &str) -> Result<i64, String> {
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let source = format!("{src}\nmain = main()\n");
    let module = Parser::new(&source).parse().map_err(|e| e.to_string())?;
    interpreter::evaluate_module(&module.items)
        .map(i64::from)
        .map_err(|e| e.to_string())
}

fn check_both(cases: &[(&str, &str, i64)]) {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut failures = Vec::new();
    for (label, src, want) in cases {
        for (engine, got) in [("interpreter", interp_run(src)), ("jit", jit_run(src))] {
            match got {
                Ok(v) if v == *want => {}
                Ok(v) => failures.push(format!("[{engine}] {label}: got {v}, want {want}")),
                Err(e) => failures.push(format!("[{engine}] {label}: error: {e}")),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn body_push_on_captured_array_does_not_reach_the_parent() {
    check_both(&[(
        "push x3 then parent len",
        "fn main() -> i64:\n    var a = [1]\n    val f = \\: a.push(2)\n    f()\n    f()\n    f()\n    a.len()\n",
        1,
    )]);
}

#[test]
fn every_call_starts_from_the_snapshot() {
    check_both(&[(
        "third call sees one push",
        "fn main() -> i64:\n    var a = [1]\n    val f = \\: a.push(2).len()\n    f()\n    f()\n    f() * 10 + a.len()\n",
        21,
    )]);
}

#[test]
fn indexed_leaf_writer_only_snapshots_a_live_reader() {
    let source = r#"fn change_first(mut items: [i64]):
    items[0] = 9

fn main() -> i64:
    var a: [i64] = [1, 2]
    val read = \: a[0]
    change_first(a)
    read() * 10 + a[0]
"#;
    check_both(&[("reader keeps 1 and parent observes 9", source, 19)]);
    for (label, src, copies) in [
        ("live", source.to_owned(), 1),
        ("read only", source.replace("items[0] = 9", "val n = items[0]"), 0),
        (
            "after last use",
            source.replace("change_first(a)\n    read()", "val n = read()\n    change_first(a)\n    n"),
            0,
        ),
        (
            "before creation",
            source.replace("val read = \\: a[0]\n    change_first(a)", "change_first(a)\n    val read = \\: a[0]"),
            0,
        ),
        (
            "forwarding call",
            source.replace("items[0] = 9", "forward_write(items)\n\nfn forward_write(mut xs: [i64]):\n    xs[0] = 9"),
            0,
        ),
    ] {
        let ast = Parser::new(&src).parse().expect("parse");
        let hir = hir::lower(&ast).expect("HIR");
        let module = mir::lower_to_mir_jit(&hir).expect("JIT MIR");
        let main = module.functions.iter().find(|f| f.name == "main").expect("main");
        let actual = main
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .filter(|i| matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_array_copy"))
            .count();
        assert_eq!(actual, copies, "{label}");
    }
}

#[test]
fn parent_writes_after_creation_do_not_reach_the_closure() {
    check_both(&[
        (
            "index store after capture",
            "fn main() -> i64:\n    var a = [1, 2]\n    val f = \\: a[0]\n    a[0] = 9\n    f()\n",
            1,
        ),
        (
            "push after capture",
            "fn main() -> i64:\n    var a = [1, 2]\n    val g = \\: a.len()\n    a.push(3)\n    g()\n",
            2,
        ),
        (
            "closures built in a loop each keep their snapshot",
            "fn main() -> i64:\n    var a = [0]\n    var fs = []\n    for i in 0..3:\n        a.push(i)\n        fs.push(\\: a.len())\n    var total = 0\n    for f in fs:\n        total = total * 10 + f()\n    total\n",
            234,
        ),
        (
            "write between creation and call in a loop",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    var i = 0\n    while i < 3:\n        val f = \\: a.len()\n        a.push(i)\n        total = total * 10 + f()\n        i = i + 1\n    total\n",
            123,
        ),
        (
            "write after the last call of a loop-scoped closure",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    var i = 0\n    while i < 3:\n        val f = \\: a.len()\n        total = total * 10 + f()\n        a.push(i)\n        i = i + 1\n    total\n",
            123,
        ),
        (
            "closure called in a loop after its creation",
            "fn main() -> i64:\n    var a = [0]\n    var total = 0\n    val f = \\: a.len()\n    for j in 0..3:\n        total = total * 10 + f()\n        a.push(j)\n    total\n",
            111,
        ),
    ]);
}

#[test]
fn read_only_and_pre_creation_uses_still_see_the_value() {
    check_both(&[
        (
            "built before capture, read in body",
            "fn main() -> i64:\n    var a = [1]\n    a.push(5)\n    val f = \\x: a.contains(x)\n    if f(5): a.len() else: 0\n",
            2,
        ),
        (
            "filter over a captured lookup",
            "fn main() -> i64:\n    val keep = [2, 4]\n    val xs = [1, 2, 3, 4]\n    xs.filter(\\x: keep.contains(x)).len()\n",
            2,
        ),
    ]);
}

// ---------------------------------------------------------------------------
// The copies are released: neither a closure that reads a captured array the
// parent writes (creation snapshot) nor one whose body writes it (call-entry
// copy) may grow the heap per iteration.
// ---------------------------------------------------------------------------

/// Runs `main` (which must answer `want` under both engines) and returns the
/// growth of live arrays across the JIT run.
fn jit_array_growth(src: &str, want: i64) -> i64 {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(interp_run(src), Ok(want), "interpreter:\n{src}");
    let jit = jit_compile(src).expect("compile");
    let before = rt_heap_live_count_by_kind(HeapObjectType::Array as i64);
    let got = unsafe { jit.call_i64_void("main").expect("main must execute") };
    assert_eq!(got, want, "jit:\n{src}");
    rt_heap_live_count_by_kind(HeapObjectType::Array as i64) - before
}

fn loop_2000(body: &str) -> String {
    format!("fn main() -> i64:\n    var a = [0]\n    var total = 0\n    var i = 0\n    while i < 2000:\n{body}        i = i + 1\n    total\n")
}

#[test]
fn creation_snapshot_of_a_scoped_closure_is_released() {
    // Parent index store between creation and call.
    let y = loop_2000("        val f = \\: a.len()\n        a[0] = i\n        total = total + f()\n");
    let g = jit_array_growth(&y, 2000);
    assert!(g < 16, "index store: {g} arrays left live");
    // Parent push + pop between creation and call.
    let v = loop_2000("        val f = \\: a.len()\n        a.push(i)\n        a.pop()\n        total = total + f()\n");
    let g = jit_array_growth(&v, 2000);
    assert!(g < 16, "push + pop: {g} arrays left live");
}

#[test]
fn call_entry_copy_of_a_writing_body_is_released() {
    let z = loop_2000("        val f = \\: a.push(1).len()\n        total = total + f()\n");
    let g = jit_array_growth(&z, 4000);
    assert!(g < 16, "push in body: {g} arrays left live");
    // A `return` out of the body releases the copy too.
    let r = loop_2000("        val f = \\k:\n            a.push(k)\n            if k > 0:\n                return a.len()\n            0\n        total = total + f(1)\n");
    let g = jit_array_growth(&r, 4000);
    assert!(g < 16, "return out of body: {g} arrays left live");
}

/// A body that hands its private copy out keeps it: the caller holds it.
#[test]
fn a_returned_copy_is_not_released() {
    check_both(&[(
        "returned push result",
        "fn main() -> i64:\n    var a = [1]\n    val f = \\: a.push(2)\n    val b = f()\n    val c = f()\n    b.len() * 10 + c.len() + a.len() * 100\n",
        122,
    )]);
}

#[test]
fn deferred_reads_and_writes_follow_scope_exit_order() {
    check_both(&[
        ("deferred_read", r#"fn main() -> i64:
    var items = [7, 11]
    var seen = 0
    if items.len() == 2:
        val read = \: items[0]
        defer:
            seen = read()
        items[0] = 9
    seen
"#, 7),
        ("escape_before_write", r#"fn main() -> i64:
    var items = [7, 11]
    var read: fn() -> i64 = \: 0
    if items.len() == 2:
        defer:
            items[0] = 9
        read = \: items[0]
    read()
"#, 7),
        ("lifo", r#"fn main() -> i64:
    var items = [7, 11]
    var seen = 0
    val read = \: items[0]
    if items.len() == 2:
        defer:
            seen = read()
        defer:
            items[0] = 9
    seen * 10 + items[0]
"#, 79),
        ("loop_exits", r#"fn main() -> i64:
    var items = [7, 11]
    var i = 0
    var seen = 0
    while i < 3:
        val read = \: items[0]
        defer:
            seen = seen * 10 + read()
        i = i + 1
        items[0] = i
        if i == 1:
            continue
        break
    seen
"#, 71),
        ("returning", r#"var return_seen: i64 = 0

fn returning() -> i64:
    var items = [7, 11]
    val read = \: items[0]
    defer:
        return_seen = read()
    items[0] = 9
    return 2

fn main() -> i64:
    val result = returning()
    result * 10 + return_seen
"#, 27),
    ]);
}

#[test]
fn indexing_a_mutation_observes_the_saved_capture() {
    check_both(&[
        ("assignment target", r#"fn main() -> i64:
    var a = [0]
    val index = \: a[0]
    a[0] = 1
    var out = [0, 0]
    out[index()] = 7
    out[0]
"#, 7),
        ("method receiver", r#"fn main() -> i64:
    var a = [0]
    val index = \: a[0]
    a[0] = 1
    var out = [[0], [0]]
    out[index()].push(7)
    out[0].len()
"#, 2),
    ]);
}


#[test]
fn hosted_capture_cleanup_is_absent_from_sandbox_and_freestanding_mir() {
    let src = "fn main() -> i64:\n    var a = [7, 11]\n    val read = \\: a[0]\n    a[0] = 9\n    read()\n";
    let ast = Parser::new(src).parse().expect("parse");
    let hir = hir::lower(&ast).expect("HIR");
    let native = |words, moving| mir::lower_to_mir_full_with_file_and_word_lane(
        &hir, mir::ContractMode::All, None, false, None, words, moving,
    ).expect("target MIR");
    for (module, copies) in [
        (native(true, false), 1),
        (native(false, true), 0),
        (native(false, false), 0),
        (mir::lower_to_mir_sandbox(&hir).expect("sandbox MIR"), 0),
    ] {
        let calls = |name: &str| module.functions.iter().flat_map(|f| &f.blocks)
            .flat_map(|b| &b.instructions)
            .filter(|inst| matches!(inst, mir::MirInst::Call { target, .. } if target.name() == name)).count();
        assert_eq!(calls("rt_array_copy"), copies);
        assert_eq!(calls("rt_array_free"), copies);
        assert_eq!(calls("rt_allocation_owner_identity_v1"), copies);
    }
}

#[test]
fn escaped_array_length_captures_observe_their_creation_order() {
    check_both(&[("escaped length", r#"fn save_length(items: [i64]) -> fn() -> i64:
    \: items.len()

fn main() -> i64:
    var items = [7, 11]
    val older = save_length(items)
    items.push(5)
    val newer = save_length(items)
    items.push(8)
    older() * 100 + newer() * 10 + items.len()
"#, 234)]);
}

#[test]
fn only_builtin_array_length_is_projected_for_escaping_closures() {
    for (body, definition, projected) in [
        ("items.len()", "", true),
        ("items.len() + items[0]", "", false),
        ("items.len()", "fn rt_array_len(a: [i64]) -> i64:\n    42\n", false),
    ] {
        let src = format!("{definition}fn save(items: [i64]) -> fn() -> i64:\n    \\: {body}\n");
        let ast = Parser::new(&src).parse().expect("parse");
        let hir = hir::lower(&ast).expect("HIR");
        let module = mir::lower_to_mir_jit(&hir).expect("JIT MIR");
        let save = module.functions.iter().find(|f| f.name == "save").expect("factory");
        assert_eq!(save.locals.iter().any(|l| l.name == "$captured_array_length"), projected);
        if projected {
            assert!(!save.blocks.iter().flat_map(|b| &b.instructions).any(
                |i| matches!(i, mir::MirInst::Call { target, .. } if target.name() == "rt_array_copy")
            ));
        }
    }
}

const RETURNED_READ: &str = r#"fn save_summary(items: [i64]) -> fn() -> i64:
    \: items.len() + items[0]
"#;

#[test]
fn unique_returned_closures_release_only_unscoped_handles() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = format!("{RETURNED_READ}\n{}", r#"fn main() -> i64:
    val items = [7, 11]
    var i = 0
    var total = 0
    while i < 256:
        val read = save_summary(items)
        total = total + read()
        i = i + 1
    total
"#);
    let jit = jit_compile(&source).expect("compile returned closure");
    let live = || rt_heap_live_count_by_kind(HeapObjectType::Closure as i64);
    let before = live();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 2304);
    assert_eq!(live() - before, 0, "all returned handles must be released");
    assert!(simple_runtime::value::rt_transient_array_scope_begin());
    let result = unsafe { jit.call_i64_void("main").unwrap() };
    let held = live() - before;
    assert!(simple_runtime::value::rt_transient_array_scope_end());
    assert_eq!((result, held, live() - before), (2304, 256, 0));
}

#[test]
fn returned_handle_copy_out_nested_use_and_pins_remain_valid() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = format!("{RETURNED_READ}\n{}", r#"@extern("runtime", "rt_closure_retain")
fn pin(f: fn() -> i64) -> i64
@extern("runtime", "rt_closure_release")
fn unpin(f: fn() -> i64) -> i64

fn keep(items: [i64]) -> fn() -> i64:
    val read = save_summary(items)
    val alias = read
    alias

fn main() -> i64:
    val items = [7, 11]
    val fn_value = keep(items)
    val nested = \: fn_value()
    val pinned = pin(fn_value)
    val sum = fn_value() + nested()
    val dropped = unpin(fn_value)
    sum + pinned + dropped
"#);
    let jit = jit_compile(&source).expect("compile returned aliases");
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 20);
}

#[test]
fn a_reused_jit_with_a_custom_closure_helper_keeps_returned_handles() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut jit = JitCompiler::new_static().expect("static JIT");
    let source = format!("{RETURNED_READ}\n{}", r#"fn main() -> i64:
    val items = [7, 11]
    val read = save_summary(items)
    read()
"#);
    // The custom fact reader returns the same zero as an unannotated closure.
    // Its local binding survives into a module that never declares this name.
    for module in ["fn rt_closure_boundary_facts(handle: i64) -> i64:\n    0\n", source.as_str()] {
        let ast = Parser::new(module).parse().expect("parse fixture");
        let hir = hir::lower(&ast).expect("lower fixture");
        let mir = mir::lower_to_mir_jit(&hir).expect("lower JIT MIR");
        jit.compile_module(&mir).expect("compile on same JIT");
    }
    let live = || rt_heap_live_count_by_kind(HeapObjectType::Closure as i64);
    let before = live();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 9);
    assert_eq!(live() - before, 1, "custom helper must keep generic handle lifetime");
}

const INDEXED_LITERAL: &str = r#"fn save(items: [i64]) -> fn(i64) -> i64:
    \i: items[i]

fn main() -> i64:
    var items = [7, 11]
    val read = save(items)
    items[0] = 21
    read(0) + read(-1)
"#;

#[test]
fn indexed_literal_reader_owns_the_pre_write_scalars() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    assert_eq!(interp_run(INDEXED_LITERAL).unwrap(), 18);
    let jit = jit_compile(INDEXED_LITERAL).unwrap();
    let live = || (rt_heap_live_count_by_kind(HeapObjectType::Closure as i64), rt_heap_live_count_by_kind(HeapObjectType::Array as i64));
    let before = live();
    for _ in 0..256 {
        assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 18);
    }
    assert_eq!(live(), before, "private snapshots and their source literals are both dead");
    assert!(simple_runtime::value::rt_transient_array_scope_begin());
    let answer = unsafe { jit.call_i64_void("main").unwrap() };
    let held = live();
    assert!(simple_runtime::value::rt_transient_array_scope_end());
    assert_eq!((answer, held.0 - before.0, held.1 - before.1), (18, 1, 1));
    assert_eq!(live(), before);
}

#[test]
fn indexed_reader_returned_again_stays_callable_when_retained() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = r#"fn save(items: [i64]) -> fn(i64) -> i64:
    \i: items[i]

@extern("runtime", "rt_closure_retain")
fn pin(f: fn(i64) -> i64) -> i64
@extern("runtime", "rt_closure_release")
fn unpin(f: fn(i64) -> i64) -> i64

fn keep() -> fn(i64) -> i64:
    val items = [7, 11]
    val read = save(items)
    read

fn main() -> i64:
    val f = keep()
    val pinned = pin(f)
    val value = f(-1)
    value + pinned + unpin(f)
"#;
    let jit = jit_compile(source).unwrap();
    let live = || rt_heap_live_count_by_kind(HeapObjectType::Closure as i64);
    let before = live();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 13);
    assert_eq!(live() - before, 1, "published handles keep their existing ownership");
}

#[test]
fn returning_the_source_array_keeps_its_updated_value() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = r#"fn save(items: [i64]) -> fn(i64) -> i64:
    \i: items[i]

fn published() -> [i64]:
    var items = [7, 11]
    val read = save(items)
    items[0] = 21
    read(0)
    items

fn main() -> i64:
    val result = published()
    result[0] + result[1]
"#;
    let jit = jit_compile(source).unwrap();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 32);
}

#[test]
fn generic_wide_capture_preserves_its_source_lifetime() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = INDEXED_LITERAL.replace("fn main()", "fn read_wide()").replace("[7, 11]", "[7, 4000000000000000000]").replace("read(0) + read(-1)", "read(-1)");
    let jit = jit_compile(&source).unwrap();
    let live_arrays = || rt_heap_live_count_by_kind(HeapObjectType::Array as i64);
    let before = live_arrays();
    assert_eq!(unsafe { jit.call_i64_void("read_wide").unwrap() }, 4000000000000000000);
    assert_eq!(live_arrays() - before, 1, "the generic reader keeps its original source lifetime");
}

#[test]
fn a_reused_jit_with_a_custom_writer_keeps_the_source() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut jit = JitCompiler::new_static().unwrap();
    let writer = "fn rt_typed_words_i64_set(a: [i64], i: i64, value: i64) -> bool:\n    false\n";
    for module in [writer, INDEXED_LITERAL] {
        let ast = Parser::new(module).parse().unwrap();
        let hir = hir::lower(&ast).unwrap();
        let mir = mir::lower_to_mir_jit(&hir).unwrap();
        jit.compile_module(&mir).unwrap();
    }
    let arrays = || rt_heap_live_count_by_kind(HeapObjectType::Array as i64);
    let before = arrays();
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 18);
    assert_eq!(arrays() - before, 1, "a replacement writer may retain its receiver");
}

#[test]
fn generic_wide_capture_preserves_pre_write_value_and_releases_fallback_copy() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = INDEXED_LITERAL
        .replace("fn main()", "fn read_wide_both()")
        .replace("[7, 11]", "[7, 4000000000000000000]");
    let jit = jit_compile(&source).unwrap();
    let live = || {
        (
            rt_heap_live_count_by_kind(HeapObjectType::Closure as i64),
            rt_heap_live_count_by_kind(HeapObjectType::Array as i64),
        )
    };
    let before = live();
    assert_eq!(
        unsafe { jit.call_i64_void("read_wide_both").unwrap() },
        4000000000000000007
    );
    let after = live();
    assert_eq!(
        (after.0 - before.0, after.1 - before.1),
        (0, 1),
        "fallback closure and its private copy are freed while source stays live"
    );
}

#[test]
fn escaping_indexed_reader_after_source_write_keeps_pre_write_snapshot() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let source = r#"fn save(items: [i64]) -> fn(i64) -> i64:
    \i: items[i]

fn keep_mutated() -> fn(i64) -> i64:
    var items = [7, 11]
    val read = save(items)
    items[0] = 21
    read

fn main() -> i64:
    val f = keep_mutated()
    f(0) + f(-1)
"#;
    assert_eq!(interp_run(source).unwrap(), 18);
    assert_eq!(jit_run(source).unwrap(), 18);
}

#[test]
fn a_reused_jit_with_a_custom_array_copy_is_not_bypassed() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut jit = JitCompiler::new_static().unwrap();
    let custom_copy = r#"var g_copy_calls: i64 = 0
fn rt_array_copy(a: [i64]) -> [i64]:
    g_copy_calls = g_copy_calls + 1
    a
fn copy_calls() -> i64:
    g_copy_calls
"#;
    for module in [custom_copy, INDEXED_LITERAL] {
        let ast = Parser::new(module).parse().unwrap();
        let hir = hir::lower(&ast).unwrap();
        let mir = mir::lower_to_mir_jit(&hir).unwrap();
        jit.compile_module(&mir).unwrap();
    }
    // Custom rt_array_copy returns `a` unchanged, so items[0] = 21 is visible: 21 + 11 = 32.
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 32);
    assert_eq!(unsafe { jit.call_i64_void("copy_calls").unwrap() }, 1);
}

#[test]
fn a_reused_jit_with_a_custom_array_free_is_not_called_on_reader_cleanup() {
    let _guard = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let mut jit = JitCompiler::new_static().unwrap();
    let custom_free = r#"var g_free_calls: i64 = 0
fn rt_array_free(a: [i64]):
    g_free_calls = g_free_calls + 1
fn free_calls() -> i64:
    g_free_calls
"#;
    let wide = INDEXED_LITERAL
        .replace("fn main()", "fn read_wide()")
        .replace("[7, 11]", "[7, 4000000000000000000]");
    let combined = format!("{INDEXED_LITERAL}\n{}", wide.replace("fn save(items: [i64]) -> fn(i64) -> i64:\n    \\i: items[i]\n", ""));
    for module in [custom_free, combined.as_str()] {
        let ast = Parser::new(module).parse().unwrap();
        let hir = hir::lower(&ast).unwrap();
        let mir = mir::lower_to_mir_jit(&hir).unwrap();
        jit.compile_module(&mir).unwrap();
    }
    assert_eq!(unsafe { jit.call_i64_void("main").unwrap() }, 18);
    assert_eq!(
        unsafe { jit.call_i64_void("read_wide").unwrap() },
        4000000000000000007
    );
    assert_eq!(unsafe { jit.call_i64_void("free_calls").unwrap() }, 0);
}

#[test]
fn captured_value_struct_field_writes_preserve_by_value_snapshot() {
    check_both(&[
        (
            "closure replacing field of captured struct param and local stays isolated",
            r#"struct ClosBox:
    items: [i64]
    n: i64

fn probe_param(p: ClosBox) -> i64:
    var p_local = p
    val g = \x:
        p_local.items = []
        0
    val _ignored = g(0)
    p_local.items.len()

fn probe_local() -> i64:
    var s = ClosBox(items: [1, 2], n: 0)
    val g = \x:
        s.items = []
        0
    val _ignored = g(0)
    s.items.len()

fn main() -> i64:
    val outer = ClosBox(items: [1, 2], n: 0)
    probe_param(outer) * 100 + outer.items.len() * 10 + probe_local()
"#,
            222,
        ),
        (
            "parent field replacement after closure creation does not overwrite captured struct snapshot",
            r#"struct ClosBox:
    items: [i64]
    n: i64

fn main() -> i64:
    var s = ClosBox(items: [1, 2], n: 7)
    val read = \: s.items.len() * 10 + s.n
    s.items = []
    s.n = 9
    read() * 100 + s.items.len() * 10 + s.n
"#,
            2709,
        ),
    ]);
}
