//! Todo 1149: a class/struct local created inside a transient scope that is
//! ended (through a wrapper fn, so no analysis sees it) before the block end
//! was freed twice: once by the scope end, which owns every block allocated
//! while it is live, and again by the compiler's block-end release of the
//! proven-dead local (`rt_free`) -- glibc "free(): double free detected in
//! tcache 2", rc 134.
//!
//! The release now runs only when `rt_object_unscoped`, asked right after
//! the local's `Let` stored the fresh object, answered 1 (no transient scope
//! or session owned allocations at creation). A double free aborts this test
//! process, so the red state is a crash, not an assertion.

use std::collections::HashSet;
use std::fs;
use std::sync::Mutex;

use simple_compiler::codegen::JitCompiler;
use simple_compiler::{hir, interpreter, mir};

static SERIAL: Mutex<()> = Mutex::new(());

fn jit_run(src: &str, jit_lane: bool) -> Result<i64, String> {
    let dir = tempfile::tempdir().expect("tempdir");
    let main_path = dir.path().join("main.spl");
    fs::write(&main_path, src).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| e.to_string())?;
    let hir_module = hir::lower(&module).map_err(|e| e.to_string())?;
    let mir_module = if jit_lane {
        mir::lower_to_mir_jit(&hir_module)
    } else {
        mir::lower_to_mir(&hir_module)
    }
    .map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| e.to_string())?;
    jit.compile_module(&mir_module).map_err(|e| e.to_string())?;
    unsafe { jit.call_i64_void("main").map_err(|e| e.to_string()) }
}

const SCOPE_WRAPPERS: &str = "extern fn rt_transient_array_scope_begin() -> bool
extern fn rt_transient_array_scope_end() -> bool

class C:
    name: i64
    k: i64

fn sb() -> bool:
    rt_transient_array_scope_begin()

fn se() -> bool:
    rt_transient_array_scope_end()

fn mk(i: i64) -> C:
    C(name: i, k: 1)

struct P:
    name: text
    k: i64

struct V:
    a: i64
    b: i64

fn sei() -> i64:
    se()
    0

fn use2(c: C, z: i64) -> i64:
    z + 1

fn takev(v: V) -> i64:
    val w = v
    val s = w.a + w.b
    se()
    s
";

/// `step` is the body of `fn step(i: i64) -> i64`, indented by 4 spaces.
fn program(step: &str) -> String {
    format!(
        "{SCOPE_WRAPPERS}
fn step(i: i64) -> i64:
{step}
fn main() -> i64:
    var kept: [text] = []
    var total = 0
    var i = 0
    while i < 3000:
        total = total + step(i)
        kept.push(\"k{{i}}\")
        i = i + 1
    total + kept.len()
"
    )
}

/// sum over i < 3000 of (i + 1), plus the 3000 kept strings.
const WANT: i64 = 3000 * 3001 / 2 + 3000;

#[test]
fn literal_local_ended_scope_is_not_freed_twice() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    sb()\n    val p = C(name: i, k: 1)\n    val n = p.name + p.k\n    se()\n    n\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}

#[test]
fn fresh_call_local_ended_scope_is_not_freed_twice() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    sb()\n    val p = mk(i)\n    val n = p.name + p.k\n    se()\n    n\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}

#[test]
fn local_made_outside_any_scope_still_runs() {
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    val p = C(name: i, k: 1)\n    sb()\n    val n = p.name + p.k\n    se()\n    n\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}

#[test]
fn text_field_local_ended_scope_is_not_read_or_freed_after_the_scope() {
    // The release frees the literal's owned text field first: reading the
    // field of a block the scope already freed is a use after free too.
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    sb()\n    val p = P(name: \"w{i}\".replace(\"w\", \"X\"), k: 1)\n    val n = p.k + i + p.name.len() * 0\n    se()\n    n\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}

#[test]
fn temp_argument_with_scope_ending_operand_is_not_freed_twice() {
    // The temporary is made in the scope; the next operand ends it before
    // the consumer's release.
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    sb()\n    use2(C(name: i, k: 1), sei()) + i\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}

#[test]
fn param_entry_copy_with_scope_ended_in_body_is_not_freed_twice() {
    // The callee's entry copy (and its bind copy) is made in the caller's
    // scope; the callee ends it before its exit free.
    let _g = SERIAL.lock().unwrap_or_else(|e| e.into_inner());
    let src = program("    sb()\n    takev(V(a: i, b: 1))\n");
    for jit_lane in [true, false] {
        assert_eq!(jit_run(&src, jit_lane), Ok(WANT), "jit_lane={jit_lane}");
    }
}
