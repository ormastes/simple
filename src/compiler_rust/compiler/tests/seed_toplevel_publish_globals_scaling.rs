// Top-level module calls must not scan O(module globals) on every call in
// `publish_live_bound_globals`, while preserving all module-global write
// visibility, cross-module imports, nested/recursive calls, closures, and
// local shadowing semantics.
//
// Bug: doc/08_tracking/bug/seed_per_call_env_rebuild_o_globals_regression_2026-08-21.md

use simple_compiler::interpreter;
use simple_compiler::perf_counters::{
    self, PUBLISH_GLOBALS_CALLS, PUBLISH_GLOBALS_NONLOCAL, PUBLISH_GLOBALS_PUBLISHED, PUBLISH_GLOBALS_SCANNED,
};
use std::collections::HashSet;
use std::fs;
use std::sync::atomic::Ordering;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

const HIGH_LIMIT: u64 = 4_000_000_000;

static INTERP_LOCK: Mutex<()> = Mutex::new(());

fn lock_interp() -> MutexGuard<'static, ()> {
    INTERP_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn eval_pkg(files: &[(&str, &str)], main_src: &str) -> Result<i32, String> {
    simple_compiler::set_execution_limit(HIGH_LIMIT);
    let dir = tempdir().unwrap();
    let pkg = dir.path().join("src").join("pkg");
    fs::create_dir_all(&pkg).unwrap();
    for (name, body) in files {
        fs::write(pkg.join(name), body).unwrap();
    }
    let main_path = pkg.join("main.spl");
    fs::write(&main_path, main_src).unwrap();

    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new()).unwrap();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let result = interpreter::evaluate_module(&module.items);
    interpreter::set_current_file(None);
    result.map_err(|e| format!("{e:?}"))
}

fn measure_toplevel_scan(kind: &str, globals: usize, calls: usize) -> (u64, u64, u64, u64) {
    let helper = "var counter = 0\n\nfn bump(x: i64) -> i64:\n    counter = counter + x\n    counter\n";
    let mut main_src = String::from("use pkg.helper.{bump}\n");
    for i in 0..globals {
        main_src.push_str(&format!("{kind} g_{i} = {i}\n"));
    }
    main_src.push_str(&format!(
        "var idx = 0\nvar last = 0\nwhile idx < {calls}:\n    last = bump(1)\n    idx = idx + 1\nif last != {calls}:\n    return 1\nreturn 0\n"
    ));

    perf_counters::set_enabled(true);
    PUBLISH_GLOBALS_CALLS.store(0, Ordering::Relaxed);
    PUBLISH_GLOBALS_SCANNED.store(0, Ordering::Relaxed);
    PUBLISH_GLOBALS_NONLOCAL.store(0, Ordering::Relaxed);
    PUBLISH_GLOBALS_PUBLISHED.store(0, Ordering::Relaxed);

    let rc = eval_pkg(&[("helper.spl", helper)], &main_src);
    assert_eq!(rc, Ok(0), "{kind} globals={globals} calls={calls} failed");

    (
        PUBLISH_GLOBALS_CALLS.load(Ordering::Relaxed),
        PUBLISH_GLOBALS_SCANNED.load(Ordering::Relaxed),
        PUBLISH_GLOBALS_NONLOCAL.load(Ordering::Relaxed),
        PUBLISH_GLOBALS_PUBLISHED.load(Ordering::Relaxed),
    )
}

#[test]
fn toplevel_cross_module_calls_do_not_scale_scanned_with_var_or_val_globals() {
    let _guard = lock_interp();
    let calls = 400usize;
    for kind in ["var", "val"] {
        let (c0, s0, _, p0) = measure_toplevel_scan(kind, 0, calls);
        let (c512, s512, nl512, p512) = measure_toplevel_scan(kind, 512, calls);
        let (c2048, s2048, nl2048, p2048) = measure_toplevel_scan(kind, 2048, calls);

        // Anti-vacuity: the call-entry publish path genuinely ran on every call,
        // and nonlocal_overlay actually holds the declared globals.
        assert!(c0 >= calls as u64, "{kind} n=0 calls={c0} < {calls}");
        assert!(c512 >= calls as u64, "{kind} n=512 calls={c512} < {calls}");
        assert!(c2048 >= calls as u64, "{kind} n=2048 calls={c2048} < {calls}");
        assert!(
            nl2048 > nl512 && nl512 >= 512 * calls as u64,
            "{kind}: expected nonlocal superset to track declared globals (nl512={nl512}, nl2048={nl2048})"
        );
        assert_eq!((p0, p512, p2048), (0, 0, 0));

        // O(1) per-call lock: scanned must stay flat across n=0, 512, 2048
        // (pre-fix: s512 >= 204,800 and s2048 >= 819,200).
        assert_eq!(
            s0, 0,
            "{kind} n=0: expected 0 scanned for unscoped top-level frame, got {s0}"
        );
        assert_eq!(
            s512, 0,
            "{kind} n=512: expected 0 scanned for unscoped top-level frame, got {s512}"
        );
        assert_eq!(
            s2048, 0,
            "{kind} n=2048: expected 0 scanned for unscoped top-level frame, got {s2048}"
        );
    }
}

#[test]
fn toplevel_and_cross_module_global_semantics_remain_exact() {
    let _guard = lock_interp();

    let mod_a = r#"
var x = 10
val k = 7

fn read_x() -> i64:
    x

fn set_x(v: i64):
    x = v

fn bump_x(delta: i64) -> i64:
    x = x + delta
    x

fn read_k() -> i64:
    k
"#;

    let main_src = r#"
use pkg.mod_a.{x, k, read_x, set_x, bump_x, read_k}

var g = 1
val c = 100
var pad_0 = 0
var pad_1 = 1
val pad_2 = 2

fn read_g() -> i64:
    g

fn bump_g(d: i64) -> i64:
    g = g + d
    g

fn nested_mid(v: i64) -> i64:
    g = v
    read_g() + bump_g(3)

fn shadowed_param(g: i64) -> i64:
    var local_g = g + 5
    local_g

fn shadowed_local() -> i64:
    var g = 999
    g = g + 1
    g

fn rec_sum(n: i64) -> i64:
    if n <= 0:
        return g
    g = g + n
    rec_sum(n - 1)

# 1. Top-level var mutation visible to same-module function
g = 2
if read_g() != 2:
    return 1

# 2. Top-level mutation of imported var visible to defining module function
x = 25
if read_x() != 25:
    return 2

# 3. Imported function mutation visible to top-level caller
set_x(99)
if x != 99:
    return 3
if bump_x(1) != 100 or x != 100:
    return 4

# 4. Immutable val globals remain readable locally and cross-module
if c != 100 or k != 7 or read_k() != 7:
    return 5

# 5. Nested calls (top -> nested_mid -> read_g / bump_g) publish caller writes
val mid_res = nested_mid(10)
if mid_res != 23 or g != 13:
    return 6

# 6. Shadowed parameter & local do not clobber module global g
if shadowed_param(50) != 55 or g != 13:
    return 7
if shadowed_local() != 1000 or g != 13:
    return 8

# 7. Recursive calls from top level accumulate into module global g
g = 0
if rec_sum(4) != 10 or g != 10:
    return 9

# 8. Top-level closures read live mutations and write back visibly
val read_closure = \: g
val write_closure = \v:
    g = v
g = 42
if read_closure() != 42:
    return 10
write_closure(77)
if g != 77 or read_g() != 77:
    return 11

# 9. Top-level if-expression mutating global across a call preserves write
val branch_val = if true:
    g = 88
    val seen = read_g()
    seen + 1
else:
    0
if branch_val != 89 or g != 88 or read_g() != 88:
    return 12

return 0
"#;

    let rc = eval_pkg(&[("mod_a.spl", mod_a)], main_src);
    assert_eq!(rc, Ok(0), "semantic invariant check failed");
}

#[test]
fn scoped_frame_caller_write_still_publishes_on_call_entry() {
    let _guard = lock_interp();

    let main_src = r#"
var g = 0

fn read_g() -> i64:
    g

fn main() -> i32:
    var i = 0
    var last = 0
    while i < 50:
        g = i + 1
        last = read_g()
        if last != i + 1:
            return 1
        i = i + 1
    if g != 50:
        return 2
    0
"#;

    perf_counters::set_enabled(true);
    PUBLISH_GLOBALS_CALLS.store(0, Ordering::Relaxed);
    PUBLISH_GLOBALS_SCANNED.store(0, Ordering::Relaxed);
    PUBLISH_GLOBALS_PUBLISHED.store(0, Ordering::Relaxed);

    let rc = eval_pkg(&[], main_src);
    assert_eq!(rc, Ok(0));
    let published = PUBLISH_GLOBALS_PUBLISHED.load(Ordering::Relaxed);
    let scanned = PUBLISH_GLOBALS_SCANNED.load(Ordering::Relaxed);
    assert!(
        published >= 50,
        "anti-vacuity: scoped caller write to g must still publish on every call (published={published})"
    );
    assert!(
        scanned <= 120,
        "scoped caller writing 1 global per call must scan O(1), got scanned={scanned}"
    );
}
