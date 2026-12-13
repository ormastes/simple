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
