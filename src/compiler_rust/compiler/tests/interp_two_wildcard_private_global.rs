//! Two wildcard imports (`use left.*` and `use right.*`) that each own a
//! `_`-prefixed private module global must refuse bare reads and writes with
//! `ambiguous private global \`_tmp\` must be imported explicitly` in the seed
//! interpreter (flattened and unflattened) and in the seed JIT, matching PR #22780
//! native/HIR behavior. Unused imports, local/own-module shadowing, explicit
//! disambiguation in either order, single wildcard owner, duplicate/diamond
//! imports of the same owner, and non-exported transitive `use` must all succeed.
//!
//! Bug: doc/08_tracking/bug/db/interp_two_wildcard_owners_private_global_silent_2026-12-31.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::{hir, mir};
use simple_parser::Parser;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

static TEST_LOCK: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

const LEFT_SPL: &str = r#"var _tmp: i64 = 10
pub fn owner_tmp() -> i64:
    _tmp
"#;

const RIGHT_SPL: &str = r#"var _tmp: i64 = 20
pub fn right_tmp() -> i64:
    _tmp
"#;

fn write_files(dir: &Path, files: &[(&str, &str)]) {
    for (rel, content) in files {
        let path = dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(path, content).unwrap();
    }
}

fn run_interp_flattened(files: &[(&str, &str)], entry: &str) -> Result<i32, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
        .map_err(|e| format!("{e:?}"))?;
    interpreter::set_current_file(Some(main_path));
    let res = interpreter::evaluate_module(&module.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn run_interp_unflattened(files: &[(&str, &str)], entry: &str) -> Result<i32, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    let src = fs::read_to_string(&main_path).unwrap();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    let module = Parser::new(&src).parse().map_err(|e| format!("{e:?}"))?;
    interpreter::set_current_file(Some(main_path));
    let res = interpreter::evaluate_module(&module.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn run_jit(files: &[(&str, &str)], entry: &str) -> Result<i64, String> {
    let _serial = lock();
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main_path = dir.path().join(entry);
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main_path.clone()));
    let mut ast =
        simple_compiler::pipeline::module_loader::load_module_with_imports(&main_path, &mut HashSet::new())
            .map_err(|e| format!("{e:?}"))?;
    simple_compiler::pipeline::cfg_strip::strip_inactive_cfg_arch_fns_for_host(&mut ast);
    let project_hint = simple_compiler::pipeline::native_single_file_project_hint(&main_path);
    let hir_res = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &ast,
        &main_path,
        project_hint.as_deref(),
        HashMap::new(),
    );
    let private_refs = hir::take_private_ref_violations();
    interpreter::set_current_file(None);
    let hir_module = hir_res.map_err(|e| format!("{e}"))?;
    if let Some(first) = private_refs.first() {
        return Err(first.message.clone());
    }
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("{e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("{e:?}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("{e:?}")) }
}

fn assert_ambiguous(res: Result<impl std::fmt::Debug, String>, var_name: &str, lane: &str) {
    let expected = format!("ambiguous private global `{var_name}` must be imported explicitly");
    match res {
        Err(msg) => {
            assert!(
                msg.contains(&expected),
                "{lane}: expected `{expected}`, got: {msg}"
            );
        }
        Ok(val) => panic!("{lane}: expected `{expected}`, but succeeded with {val:?}"),
    }
}

fn assert_all_lanes_ambiguous(files: &[(&str, &str)], var_name: &str) {
    assert_ambiguous(run_interp_flattened(files, "main.spl"), var_name, "interp-flattened");
    assert_ambiguous(run_interp_unflattened(files, "main.spl"), var_name, "interp-unflattened");
    assert_ambiguous(run_jit(files, "main.spl"), var_name, "jit");
}

fn assert_all_lanes_ok(files: &[(&str, &str)], expected: i64) {
    assert_eq!(
        run_interp_flattened(files, "main.spl").expect("interp-flattened should succeed") as i64,
        expected,
        "interp-flattened"
    );
    assert_eq!(
        run_interp_unflattened(files, "main.spl").expect("interp-unflattened should succeed") as i64,
        expected,
        "interp-unflattened"
    );
    assert_eq!(
        run_jit(files, "main.spl").expect("jit should succeed"),
        expected,
        "jit"
    );
}

#[test]
fn repro_assign_in_imported_module_refused_in_interp_and_jit() {
    let filler = r#"use left.*
use right.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    let main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let files = [
        ("left.spl", LEFT_SPL),
        ("right.spl", RIGHT_SPL),
        ("filler.spl", filler),
        ("main.spl", main),
    ];
    assert_all_lanes_ambiguous(&files, "_tmp");
}

#[test]
fn read_assign_compound_assign_closure_method_and_toplevel_refused() {
    // Bare read in imported module
    let read_filler = "use left.*\nuse right.*\npub fn work() -> i64:\n    _tmp + 1\n";
    let call_main = "use filler.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", read_filler), ("main.spl", call_main)],
        "_tmp",
    );

    // Compound assignment in imported module
    let aug_filler = "use left.*\nuse right.*\npub fn work() -> i64:\n    _tmp += 1\n    _tmp\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", aug_filler), ("main.spl", call_main)],
        "_tmp",
    );

    // Inside a closure/lambda in imported module
    let lambda_filler = "use left.*\nuse right.*\npub fn work() -> i64:\n    val f = \\x: _tmp + x\n    f(1)\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lambda_filler), ("main.spl", call_main)],
        "_tmp",
    );

    // Inside a method in imported module
    let method_filler = r#"use left.*
use right.*
pub struct Worker:
    seed: i64
impl Worker:
    pub fn run(self) -> i64:
        _tmp = self.seed
        _tmp
pub fn work() -> i64:
    val w = Worker(seed: 7)
    w.run()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", method_filler), ("main.spl", call_main)],
        "_tmp",
    );

    // Top-level assignment in entry module
    let entry_top_assign = "use left.*\nuse right.*\n_tmp = 1\nfn main() -> i64:\n    owner_tmp() + right_tmp()\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_top_assign)],
        "_tmp",
    );

    // Top-level read in entry module
    let entry_top_read = "use left.*\nuse right.*\nval _seen: i64 = _tmp + 1\nfn main() -> i64:\n    _seen\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_top_read)],
        "_tmp",
    );

    // Top-level assignment in imported module
    let mid_top_assign = "use left.*\nuse right.*\n_tmp = 1\npub fn work() -> i64:\n    owner_tmp()\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", mid_top_assign), ("main.spl", call_main)],
        "_tmp",
    );
}

#[test]
fn mixed_var_val_const_static_private_globals_refused() {
    let right_val = "val _tmp: i64 = 20\npub fn right_tmp() -> i64:\n    _tmp\n";
    let right_const = "const _tmp: i64 = 20\npub fn right_tmp() -> i64:\n    _tmp\n";
    let right_static = "static _tmp: i64 = 20\npub fn right_tmp() -> i64:\n    _tmp\n";
    let filler_read = "use left.*\nuse right.*\npub fn work() -> i64:\n    _tmp\n";
    let filler_assign = "use left.*\nuse right.*\npub fn work() -> i64:\n    _tmp = 1\n    1\n";
    let main = "use filler.{work}\nfn main() -> i64:\n    work()\n";

    for right in [right_val, right_const, right_static] {
        assert_all_lanes_ambiguous(
            &[("left.spl", LEFT_SPL), ("right.spl", right), ("filler.spl", filler_read), ("main.spl", main)],
            "_tmp",
        );
        assert_all_lanes_ambiguous(
            &[("left.spl", LEFT_SPL), ("right.spl", right), ("filler.spl", filler_assign), ("main.spl", main)],
            "_tmp",
        );
    }
}

#[test]
fn unused_private_global_with_two_wildcards_succeeds() {
    let filler = r#"use left.*
use right.*
pub fn work() -> i64:
    owner_tmp() + right_tmp()
"#;
    let main = r#"use filler.{work}
fn main() -> i64:
    work()
"#;
    let files = [
        ("left.spl", LEFT_SPL),
        ("right.spl", RIGHT_SPL),
        ("filler.spl", filler),
        ("main.spl", main),
    ];
    assert_all_lanes_ok(&files, 30);
}

#[test]
fn own_module_and_local_declarations_shadow_two_wildcards() {
    let own_var_filler = r#"use left.*
use right.*
var _tmp: i64 = 5
pub fn work() -> i64:
    _tmp = _tmp + 2
    _tmp * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let main = "use filler.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", own_var_filler), ("main.spl", main)],
        71020,
    );

    let own_val_filler = r#"use left.*
use right.*
val _tmp: i64 = 5
pub fn work() -> i64:
    _tmp * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", own_val_filler), ("main.spl", main)],
        51020,
    );

    let locals_filler = r#"use left.*
use right.*
fn with_param(_tmp: i64) -> i64:
    _tmp + 1
pub fn work() -> i64:
    var _tmp: i64 = 3
    _tmp += 4
    var acc: i64 = _tmp
    for _tmp in [1, 2, 3]:
        acc += _tmp
    acc + with_param(5) + owner_tmp() + right_tmp()
"#;
    // acc = 7 + 6 = 13; with_param(5) = 6; owner_tmp() = 10; right_tmp() = 20 => 49
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", locals_filler), ("main.spl", main)],
        49,
    );
}

#[test]
fn explicit_import_disambiguates_in_both_orders() {
    let main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;

    let explicit_first = r#"use left.{_tmp}
use right.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", explicit_first), ("main.spl", main)],
        20120,
    );

    let explicit_after = r#"use left.*
use right.*
use left.{_tmp}
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", explicit_after), ("main.spl", main)],
        20120,
    );
}

#[test]
fn single_wildcard_owner_duplicate_and_diamond_reexport_succeed() {
    let main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;

    // Single wildcard owner with an unrelated colliding module in the program.
    let single_owner = r#"use left.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", single_owner), ("main.spl", main)],
        20120,
    );

    // Duplicate `use left.*` of the same owner is not ambiguous.
    let duplicate_owner = r#"use left.*
use left.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", duplicate_owner), ("main.spl", main)],
        20120,
    );

    // Diamond re-export pointing to the same canonical owner is not ambiguous.
    let facade_a = "export use left.*\n";
    let facade_b = "export use left.*\n";
    let diamond_filler = r#"use facade_a.*
use facade_b.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("facade_a.spl", facade_a),
            ("facade_b.spl", facade_b),
            ("filler.spl", diamond_filler),
            ("main.spl", main),
        ],
        20120,
    );

    // Two facades re-exporting DIFFERENT owners MUST refuse as ambiguous.
    let facade_r = "export use right.*\n";
    let split_filler = r#"use facade_a.*
use facade_r.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("facade_a.spl", facade_a),
            ("facade_r.spl", facade_r),
            ("filler.spl", split_filler),
            ("main.spl", main),
        ],
        "_tmp",
    );

    // Private non-exported `use left.*` in `mid.spl` does not leak ambiguity into `filler.spl`.
    let mid_private_use = "use left.*\npub fn mid_ping() -> i64:\n    owner_tmp()\n";
    let non_leaking_filler = r#"use mid.*
use right.*
pub fn work() -> i64:
    _tmp = 1
    _tmp + 1
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("mid.spl", mid_private_use),
            ("filler.spl", non_leaking_filler),
            ("main.spl", main),
        ],
        21001,
    );
}

#[test]
fn facade_selective_disambiguates_and_ambiguous_facade_refuses() {
    let main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let facade_l = "export use left.*\n";
    let fac_both = "export use left.*\nexport use right.*\n";

    // P0-1a: `use facade_l.{_tmp}` + `use right.*` must disambiguate to `left._tmp` (7,7,20), not `right._tmp` (7,10,7).
    let filler_ok = r#"use facade_l.{_tmp}
use right.*
pub fn work() -> i64:
    _tmp = 7
    _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("facade_l.spl", facade_l),
            ("filler.spl", filler_ok),
            ("main.spl", main),
        ],
        70720,
    );

    // P0-1b: `use fac_both.{_tmp}` (facade re-exporting both left.* and right.*) must refuse as ambiguous.
    let filler_ambig = r#"use fac_both.{_tmp}
pub fn work() -> i64:
    _tmp = 7
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("fac_both.spl", fac_both),
            ("filler.spl", filler_ambig),
            ("main.spl", main),
        ],
        "_tmp",
    );

    // Also in entry module directly.
    let entry_ambig = r#"use fac_both.{_tmp}
fn main() -> i64:
    _tmp = 7
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("fac_both.spl", fac_both),
            ("main.spl", entry_ambig),
        ],
        "_tmp",
    );
}

#[test]
fn direct_call_on_ambiguous_private_global_callable_refused() {
    let left_fn = "var _fn_val = \\: 10\npub fn left_tag() -> i64:\n    10\n";
    let right_fn = "var _fn_val = \\: 20\npub fn right_tag() -> i64:\n    20\n";
    let filler_call = "use left.*\nuse right.*\npub fn work() -> i64:\n    _fn_val()\n";
    let main = "use filler.{work}\nfn main() -> i64:\n    work()\n";

    assert_all_lanes_ambiguous(
        &[
            ("left.spl", left_fn),
            ("right.spl", right_fn),
            ("filler.spl", filler_call),
            ("main.spl", main),
        ],
        "_fn_val",
    );

    // Own-module `fn _fn_val()` and local `val _fn_val = \: 5` must still succeed.
    let filler_own_fn = "use left.*\nuse right.*\nfn _fn_val() -> i64:\n    5\npub fn work() -> i64:\n    _fn_val() + left_tag() + right_tag()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_fn),
            ("right.spl", right_fn),
            ("filler.spl", filler_own_fn),
            ("main.spl", main),
        ],
        35,
    );

    let filler_local_fn = "use left.*\nuse right.*\npub fn work() -> i64:\n    val _fn_val = \\: 5\n    _fn_val() + left_tag() + right_tag()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_fn),
            ("right.spl", right_fn),
            ("filler.spl", filler_local_fn),
            ("main.spl", main),
        ],
        35,
    );
}

#[test]
fn nested_field_and_indexed_field_assignments_refused() {
    let types = r#"pub struct Inner:
    v: i64
pub struct BoxItem:
    x: i64
    inner: Inner
"#;
    let left_box = r#"use types.{Inner, BoxItem}
var _box = BoxItem(x: 10, inner: Inner(v: 10))
var _boxes = [BoxItem(x: 10, inner: Inner(v: 10))]
pub fn left_x() -> i64:
    _box.x
"#;
    let right_box = r#"use types.{Inner, BoxItem}
var _box = BoxItem(x: 20, inner: Inner(v: 20))
var _boxes = [BoxItem(x: 20, inner: Inner(v: 20))]
pub fn right_x() -> i64:
    _box.x
"#;
    let main = "use filler.{work}\nfn main() -> i64:\n    work()\n";

    // Compound field assign: `_box.x += 1`
    let f1 = "use left.*\nuse right.*\npub fn work() -> i64:\n    _box.x += 1\n    1\n";
    assert_all_lanes_ambiguous(
        &[("types.spl", types), ("left.spl", left_box), ("right.spl", right_box), ("filler.spl", f1), ("main.spl", main)],
        "_box",
    );

    // 2-level field assign: `_box.inner.v = 1`
    let f2 = "use left.*\nuse right.*\npub fn work() -> i64:\n    _box.inner.v = 1\n    1\n";
    assert_all_lanes_ambiguous(
        &[("types.spl", types), ("left.spl", left_box), ("right.spl", right_box), ("filler.spl", f2), ("main.spl", main)],
        "_box",
    );

    // Indexed field assign: `_boxes[0].x = 1`
    let f3 = "use left.*\nuse right.*\npub fn work() -> i64:\n    _boxes[0].x = 1\n    1\n";
    assert_all_lanes_ambiguous(
        &[("types.spl", types), ("left.spl", left_box), ("right.spl", right_box), ("filler.spl", f3), ("main.spl", main)],
        "_boxes",
    );
}

#[test]
fn hoisted_local_does_not_bypass_ambiguity_before_decl_while_nil_local_succeeds() {
    let main = "use filler.{work}\nfn main() -> i64:\n    work()\n";

    // `var _tmp: i64 = _tmp` reads ambiguous `_tmp` before local is initialized.
    let self_init = "use left.*\nuse right.*\npub fn work() -> i64:\n    var _tmp: i64 = _tmp\n    _tmp\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", self_init), ("main.spl", main)],
        "_tmp",
    );

    // `_tmp = 1` before `var _tmp: i64 = 2` writes ambiguous `_tmp` before local declaration.
    let pre_decl = "use left.*\nuse right.*\npub fn work() -> i64:\n    _tmp = 1\n    var _tmp: i64 = 2\n    _tmp\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", pre_decl), ("main.spl", main)],
        "_tmp",
    );

    // Initialized `val _tmp: i64? = nil` and `var _tmp: i64 = 5` shadow cleanly.
    let nil_local = r#"use left.*
use right.*
pub fn work() -> i64:
    val _tmp: i64? = nil
    val a = _tmp ?? 7
    a + owner_tmp() + right_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", nil_local), ("main.spl", main)],
        37,
    );
}

#[test]
fn function_local_use_explicit_writes_through_and_local_wildcards_refuse() {
    let main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;

    // P1-5a: Top-level `use left.*; use right.*` + fn-local `use left.{_tmp}; _tmp = 8` -> mutates `left._tmp` (8,8,20).
    let local_explicit = r#"use left.*
use right.*
pub fn work() -> i64:
    use left.{_tmp}
    _tmp = 8
    _tmp
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", local_explicit), ("main.spl", main)],
        80820,
    );

    // P1-5b: Function-local `use left.*; use right.*; _tmp = 1` refuses in both interpreter and JIT.
    let local_globs = r#"pub fn work() -> i64:
    use left.*
    use right.*
    _tmp = 1
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", local_globs), ("main.spl", main)],
        "_tmp",
    );

    // P2-1 Repro A: Function-body `use facade_l.{_tmp}` (unflattened facade) disambiguates to `left._tmp` (8,8,20).
    let facade_l = "export use left.*\n";
    let local_facade_ok = r#"use left.*
use right.*
pub fn work() -> i64:
    use facade_l.{_tmp}
    _tmp = 8
    _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("facade_l.spl", facade_l),
            ("filler.spl", local_facade_ok),
            ("main.spl", main),
        ],
        80820,
    );

    // P2-1 Repro B: Function-body `use fac_both.{_tmp}` (unflattened multi-owner facade) refuses.
    let fac_both = "export use left.*\nexport use right.*\n";
    let local_fac_both = r#"pub fn work() -> i64:
    use fac_both.{_tmp}
    _tmp = 8
    _tmp
"#;
    let call_only_main = "use filler.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("fac_both.spl", fac_both),
            ("filler.spl", local_fac_both),
            ("main.spl", call_only_main),
        ],
        "_tmp",
    );

    // P2-1 Repro C: Module-level `use left.*` + function-body `use right.*` refuses.
    let mixed_scope_globs = r#"use left.*
pub fn work() -> i64:
    use right.*
    _tmp = 1
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("filler.spl", mixed_scope_globs),
            ("main.spl", call_only_main),
        ],
        "_tmp",
    );
}

#[test]
fn function_local_use_does_not_leak_across_sibling_functions() {
    let call_only_main = "use filler.{work}\nfn main() -> i64:\n    work()\n";

    // P2-2 Repro A (no false negative): sibling `helper` with `use left.{_tmp}` must not
    // leak `self.globals["_tmp"]` into `work` which has `use left.*; use right.*`.
    let leak_fn_a = r#"fn helper() -> i64:
    use left.{_tmp}
    _tmp = 8
    _tmp
pub fn work() -> i64:
    use left.*
    use right.*
    val h = helper()
    _tmp = 1
    h + _tmp
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("filler.spl", leak_fn_a),
            ("main.spl", call_only_main),
        ],
        "_tmp",
    );

    // P2-2 Repro B (no false positive): sibling `first` with `use left.*` must not
    // leak `glob_private_globals["_tmp"]` into `work` which only has `use right.*`.
    let leak_fn_b = r#"fn first() -> i64:
    use left.*
    0
pub fn work() -> i64:
    use right.*
    val z = first()
    _tmp = 7
    _tmp + z
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("filler.spl", leak_fn_b),
            ("main.spl", call_only_main),
        ],
        7,
    );

    let full_main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val s = work()
    s * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("filler.spl", leak_fn_b),
            ("main.spl", full_main),
        ],
        71007,
    );
}

#[test]
fn block_closure_lambda_and_if_local_use_parity() {
    let call_only_main = "use filler.{work}\nfn main() -> i64:\n    work()\n";
    let full_main = r#"use filler.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let left_only_main = r#"use filler.{work}
use left.{owner_tmp}
fn main() -> i64:
    val w = work()
    w * 100 + owner_tmp()
"#;

    // Lambda body with two wildcard imports must refuse.
    let lam_ambig = r#"pub fn work() -> i64:
    val f = \:
        use left.*
        use right.*
        _tmp = 1
        _tmp
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lam_ambig), ("main.spl", call_only_main)],
        "_tmp",
    );

    // `if true:` inside lambda body with two wildcard imports must refuse (`exec_block_closure_mut`).
    let lam_if_ambig = r#"pub fn work() -> i64:
    val f = \:
        if true:
            use left.*
            use right.*
            _tmp = 1
            _tmp
        else:
            0
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lam_if_ambig), ("main.spl", call_only_main)],
        "_tmp",
    );

    // Outer `use left.*` + lambda `use right.*` must refuse.
    let lam_mixed_ambig = r#"use left.*
pub fn work() -> i64:
    val f = \:
        use right.*
        _tmp = 1
        _tmp
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lam_mixed_ambig), ("main.spl", call_only_main)],
        "_tmp",
    );

    // Outer two wildcards + lambda explicit `use left.{_tmp}` disambiguates and writes through (8,8,20).
    let lam_explicit = r#"use left.*
use right.*
pub fn work() -> i64:
    val f = \:
        use left.{_tmp}
        _tmp = 8
        _tmp
    f()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lam_explicit), ("main.spl", full_main)],
        80820,
    );

    // Outer two wildcards + lambda explicit `use facade_l.{_tmp}` disambiguates and writes through (8,8,20).
    let facade_l = "export use left.*\n";
    let lam_facade = r#"use left.*
use right.*
pub fn work() -> i64:
    val f = \:
        use facade_l.{_tmp}
        _tmp = 8
        _tmp
    f()
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", LEFT_SPL),
            ("right.spl", RIGHT_SPL),
            ("facade_l.spl", facade_l),
            ("filler.spl", lam_facade),
            ("main.spl", full_main),
        ],
        80820,
    );

    // Standalone lambda `use left.{_tmp}; _tmp = 8` writes back to `left._tmp` (8,8).
    let lam_writeback = r#"pub fn work() -> i64:
    val f = \:
        use left.{_tmp}
        _tmp = 8
        _tmp
    f()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("filler.spl", lam_writeback), ("main.spl", left_only_main)],
        808,
    );
}

#[test]
fn lazy_wildcard_imports_refuse_ambiguity_and_single_owner_writes_through() {
    let call_only_main = "use filler.{work}\nfn main() -> i64:\n    work()\n";
    let left_only_main = r#"use filler.{work}
use left.{owner_tmp}
fn main() -> i64:
    val w = work()
    w * 100 + owner_tmp()
"#;

    // Two lazy wildcards on write -> refused.
    let lazy_write = r#"use lazy left.*
use lazy right.*
pub fn work() -> i64:
    _tmp = 1
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lazy_write), ("main.spl", call_only_main)],
        "_tmp",
    );

    // Two lazy wildcards on read -> refused.
    let lazy_read = r#"use lazy left.*
use lazy right.*
pub fn work() -> i64:
    _tmp + 1
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("filler.spl", lazy_read), ("main.spl", call_only_main)],
        "_tmp",
    );

    // Single lazy wildcard writes through to `left._tmp` (9,9).
    let lazy_single = r#"use lazy left.*
pub fn work() -> i64:
    _tmp = 9
    _tmp
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("filler.spl", lazy_single), ("main.spl", left_only_main)],
        909,
    );
}

#[test]
fn unflattened_local_use_isolated_from_flattened_toplevel_owner() {
    let left2 = "var _tmp: i64 = 2\npub fn read_l() -> i64:\n    _tmp\n";
    let main = r#"use left.{read_l}
use mid.{work}
fn main() -> i64:
    val w = work()
    w * 100 + read_l()
"#;

    // Write: `mid` has top-level `use left.*`, function-body `use right.{_tmp}` (right unflattened) -> 99,2.
    let mid_write = r#"use left.*
pub fn work() -> i64:
    use right.{_tmp}
    _tmp = 99
    _tmp
"#;
    assert_all_lanes_ok(
        &[("left.spl", left2), ("right.spl", RIGHT_SPL), ("mid.spl", mid_write), ("main.spl", main)],
        9902,
    );

    // Read-before-write: reads `right._tmp`'s real initial value 20 without touching `left._tmp` (20,2).
    let mid_read = r#"use left.*
pub fn work() -> i64:
    use right.{_tmp}
    _tmp
"#;
    assert_all_lanes_ok(
        &[("left.spl", left2), ("right.spl", RIGHT_SPL), ("mid.spl", mid_read), ("main.spl", main)],
        2002,
    );
}

#[test]
fn entry_top_level_lambdas_and_lazy_lambdas_refuse_ambiguity() {
    // Entry-file top-level lambda reading ambiguous wildcard global.
    let entry_lam_read = r#"use left.*
use right.*
val f = \: _tmp + 1
fn main() -> i64:
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_lam_read)],
        "_tmp",
    );

    // Entry-file `use left.*` + top-level lambda `use right.*` writing `_tmp`.
    let entry_lam_mixed = r#"use left.*
val f = \:
    use right.*
    _tmp = 1
    _tmp
fn main() -> i64:
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_lam_mixed)],
        "_tmp",
    );

    // Entry-file `use lazy left.*; use lazy right.*` + top-level lambda reading `_tmp`.
    let entry_lam_lazy = r#"use lazy left.*
use lazy right.*
val f = \: _tmp + 1
fn main() -> i64:
    f()
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_lam_lazy)],
        "_tmp",
    );
}

#[test]
fn block_and_closure_local_use_writeback_without_cross_owner_corruption() {
    let full_main = r#"use mid.{work}
use left.{owner_tmp}
use right.{right_tmp}
fn main() -> i64:
    val w = work()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let left_only_main = r#"use mid.{work}
use left.{owner_tmp}
fn main() -> i64:
    val w = work()
    w * 100 + owner_tmp()
"#;

    // `if`-expression disambiguation writes `left._tmp` (8) without corrupting `right._tmp` (20).
    let mid_if_expr = r#"use left.*
use right.*
pub fn work() -> i64:
    val x = if true:
        use left.{_tmp}
        _tmp = 8
        _tmp
    else:
        0
    x
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_if_expr), ("main.spl", full_main)],
        80820,
    );

    // `if`-expression writeback when outer `env` has no `_tmp` at all (8,8).
    let mid_if_writeback = r#"pub fn work() -> i64:
    val x = if true:
        use left.{_tmp}
        _tmp = 8
        _tmp
    else:
        0
    x
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("mid.spl", mid_if_writeback), ("main.spl", left_only_main)],
        808,
    );

    // Collection `.map` lambda disambiguation writes back to `left._tmp` without corrupting `right._tmp`.
    let mid_map_lam = r#"use left.*
use right.*
pub fn work() -> i64:
    val xs = [1].map(\x:
        use left.{_tmp}
        _tmp = 8
        _tmp + x - 1
    )
    xs[0]
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_map_lam), ("main.spl", full_main)],
        80820,
    );

    // Entry-level lambda disambiguation writes `left._tmp` (8) without corrupting `right._tmp` (20).
    // Test both top-level `val f` (where `local_env.scope().is_none()` in interpreter) and `fn main()` lambda (all 3 lanes).
    let entry_top_lam_disambig = r#"use left.*
use right.*
val f = \:
    use left.{_tmp}
    _tmp = 8
    _tmp
fn main() -> i64:
    val w = f()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let top_files = [
        ("left.spl", LEFT_SPL),
        ("right.spl", RIGHT_SPL),
        ("main.spl", entry_top_lam_disambig),
    ];
    assert_eq!(run_interp_flattened(&top_files, "main.spl").expect("flattened interp"), 80820);
    assert_eq!(run_interp_unflattened(&top_files, "main.spl").expect("unflattened interp"), 80820);

    let entry_fn_lam_disambig = r#"use left.*
use right.*
fn main() -> i64:
    val f = \:
        use left.{_tmp}
        _tmp = 8
        _tmp
    val w = f()
    w * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_fn_lam_disambig)],
        80820,
    );
}

#[test]
fn function_local_use_allowed_alongside_enclosing_selective_import() {
    let main = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // Enclosing file has `use left.{owner_tmp}`, function body adds `use left.{_tmp}`.
    let mid_fn = r#"use left.{owner_tmp}
pub fn work() -> i64:
    use left.{_tmp}
    _tmp = 8
    _tmp * 100 + owner_tmp()
"#;
    assert_all_lanes_ok(&[("left.spl", LEFT_SPL), ("mid.spl", mid_fn), ("main.spl", main)], 808);

    // Enclosing file has `use left.{owner_tmp}`, lambda body adds `use left.{_tmp}`.
    let mid_lam = r#"use left.{owner_tmp}
pub fn work() -> i64:
    val f = \:
        use left.{_tmp}
        _tmp = 8
        _tmp
    f() * 100 + owner_tmp()
"#;
    assert_all_lanes_ok(&[("left.spl", LEFT_SPL), ("mid.spl", mid_lam), ("main.spl", main)], 808);
}

#[test]
fn unflattened_local_use_dynamic_inits_and_helper_fns_in_jit() {
    let left_base = "var _base: i64 = 900\nvar _tmp: i64 = 2\npub fn read_l() -> i64:\n    _tmp\n";
    let mid_read = r#"use left.*
pub fn read_r_local() -> i64:
    use right.{_tmp}
    _tmp
"#;
    let main = r#"use left.{read_l}
use mid.{read_r_local}
fn main() -> i64:
    read_r_local() * 100 + read_l()
"#;

    // P4-4 Repro A: right's `_tmp = _base + 10` reads right's `_base` (10), not left's (900) -> 20,2.
    let right_base = "val _base: i64 = 10\nvar _tmp: i64 = _base + 10\n";
    assert_all_lanes_ok(
        &[("left.spl", left_base), ("right.spl", right_base), ("mid.spl", mid_read), ("main.spl", main)],
        2002,
    );

    // P4-4 Repro B: right's `_tmp = init_val()` calls right's helper function -> 20,2.
    let right_fn_init = "fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    assert_all_lanes_ok(
        &[("left.spl", left_base), ("right.spl", right_fn_init), ("mid.spl", mid_read), ("main.spl", main)],
        2002,
    );

    // P4-4 Repro C: unimported `var _other = init_val()` in right does not break `use right.{_tmp}` -> 20,2.
    let right_unimported_other = "fn init_val() -> i64:\n    20\nvar _other: i64 = init_val()\nvar _tmp: i64 = 20\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_base),
            ("right.spl", right_unimported_other),
            ("mid.spl", mid_read),
            ("main.spl", main),
        ],
        2002,
    );
}

#[test]
fn block_scoped_local_use_does_not_leak_across_branches_or_outer_scope() {
    let call_false_main = "use mid.{work}\nfn main() -> i64:\n    work(false)\n";
    let call_zero_main = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // P4-5 Repro A: `use left.{_tmp}` in `then` branch must not leak into `else` branch.
    let mid_if_else = r#"use left.*
use right.*
pub fn work(flag: bool) -> i64:
    if flag:
        use left.{_tmp}
        return _tmp
    else:
        return _tmp
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_if_else), ("main.spl", call_false_main)],
        "_tmp",
    );

    // P4-5 Repro B: `use left.{_tmp}` inside `if` expression must not leak past the expression.
    let mid_if_expr_leak = r#"use left.*
use right.*
pub fn work() -> i64:
    val x = if true:
        use left.{_tmp}
        _tmp
    else:
        0
    x + _tmp
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_if_expr_leak), ("main.spl", call_zero_main)],
        "_tmp",
    );

    // P4-5 Repro C: `use left.{_tmp}` inside `if` statement must not leak into outer statements.
    let mid_if_stmt_leak = r#"use left.*
use right.*
pub fn work() -> i64:
    if true:
        use left.{_tmp}
        val y = _tmp
    _tmp
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_if_stmt_leak), ("main.spl", call_zero_main)],
        "_tmp",
    );
}

#[test]
fn tuple_destructuring_assignment_refuses_ambiguity_and_writes_back_disambiguated() {
    let call_only_main = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // P5-1 Repro A: `(_tmp, y) = (1, 9)` in imported module refuses in all lanes.
    let mid_tuple_ambig = r#"use left.*
use right.*
pub fn work() -> i64:
    var y: i64 = 0
    (_tmp, y) = (1, 9)
    y
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_tuple_ambig), ("main.spl", call_only_main)],
        "_tmp",
    );

    // P5-1 Repro A2: entry top-level `(_tmp, y) = (1, 9)` refuses in all lanes.
    let entry_tuple_ambig = r#"use left.*
use right.*
var y: i64 = 0
(_tmp, y) = (1, 9)
fn main() -> i64:
    y
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_tuple_ambig)],
        "_tmp",
    );

    // P5-1 Repro A3: nested tuple `((_tmp, y), z) = ((1, 9), 3)` refuses in all lanes.
    let nested_tuple_ambig = r#"use left.*
use right.*
pub fn work() -> i64:
    var y: i64 = 0
    var z: i64 = 0
    ((_tmp, y), z) = ((1, 9), 3)
    y + z
"#;
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", nested_tuple_ambig), ("main.spl", call_only_main)],
        "_tmp",
    );

    // P5-1 Repro B: disambiguated entry top-level `(_tmp, y) = (8, 9)` writes back to `left._tmp` (8,8,20).
    let entry_tuple_ok = r#"use left.*
use right.*
use left.{_tmp}
var y: i64 = 0
(_tmp, y) = (8, 9)
fn main() -> i64:
    _tmp * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("main.spl", entry_tuple_ok)],
        80820,
    );
}

#[test]
fn unflattened_local_use_helper_fn_preserves_owner_and_private_visibility() {
    let left_base = "var _base: i64 = 900\nvar _tmp: i64 = 2\npub fn read_l() -> i64:\n    _tmp\n";
    let mid_read = r#"use left.*
pub fn read_r_local() -> i64:
    use right.{_tmp}
    _tmp
"#;
    let main = r#"use left.{read_l}
use mid.{read_r_local}
fn main() -> i64:
    read_r_local() * 100 + read_l()
"#;

    // P5-2 Repro A: unflattened `right.spl` helper `init_val()` reads `right._base` (10), not `left._base` (900) -> 20,2.
    let right_base_fn = "val _base: i64 = 10\nfn init_val() -> i64:\n    _base + 10\nvar _tmp: i64 = init_val()\n";
    assert_all_lanes_ok(
        &[("left.spl", left_base), ("right.spl", right_base_fn), ("mid.spl", mid_read), ("main.spl", main)],
        2002,
    );

    // P5-2 Repro B: unflattened `right.spl` `init_val()` calls nested helper `helper2()` -> 20,2.
    let right_nested_fn = "fn helper2() -> i64:\n    20\nfn init_val() -> i64:\n    helper2()\nvar _tmp: i64 = init_val()\n";
    assert_all_lanes_ok(
        &[("left.spl", left_base), ("right.spl", right_nested_fn), ("mid.spl", mid_read), ("main.spl", main)],
        2002,
    );

    // P5-2 Repro C: cross-directory `sub_a/left.spl` private `fn init_val()` vs `sub_b/right.spl` private `fn init_val()` -> 20,2.
    let sub_a_left = "fn init_val() -> i64:\n    900\nvar _tmp: i64 = 2\npub fn read_l() -> i64:\n    _tmp\n";
    let sub_b_right = "fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let mid_cross_dir = r#"use sub_a.left.*
pub fn read_r_local() -> i64:
    use sub_b.right.{_tmp}
    _tmp
"#;
    let main_cross_dir = r#"use sub_a.left.{read_l}
use mid.{read_r_local}
fn main() -> i64:
    read_r_local() * 100 + read_l()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_cross_dir),
            ("main.spl", main_cross_dir),
        ],
        2002,
    );
}

#[test]
fn imported_module_toplevel_disambiguated_write_under_lazy_and_local_use() {
    let mid_top_write = r#"use left.*
use right.*
use left.{_tmp}
_tmp = 8
pub fn read_m() -> i64:
    _tmp
"#;

    // P5-3 Repro A: `use lazy mid.{read_m}` executes `mid`'s top-level `_tmp = 8` on `left._tmp` (8,8,20).
    let main_lazy = r#"use left.{owner_tmp}
use right.{right_tmp}
use lazy mid.{read_m}
fn main() -> i64:
    val m = read_m()
    m * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_top_write), ("main.spl", main_lazy)],
        80820,
    );

    // P5-3 Repro B: function-local `use mid.{read_m}` executes `mid`'s top-level `_tmp = 8` on `left._tmp` (8,8,20).
    let main_local = r#"use left.{owner_tmp}
use right.{right_tmp}
fn call_mid() -> i64:
    use mid.{read_m}
    read_m()
fn main() -> i64:
    val m = call_mid()
    m * 10000 + owner_tmp() * 100 + right_tmp()
"#;
    let local_files = [
        ("left.spl", LEFT_SPL),
        ("right.spl", RIGHT_SPL),
        ("mid.spl", mid_top_write),
        ("main.spl", main_local),
    ];
    assert_eq!(run_interp_flattened(&local_files, "main.spl").expect("flattened interp"), 80820);
    assert_eq!(run_interp_unflattened(&local_files, "main.spl").expect("unflattened interp"), 80820);
}

#[test]
fn unflattened_local_use_private_call_refused_and_wildcard_pub_not_poisoned() {
    // 1. Cross-directory private call bypass: `sub_b/right.spl` private `fn init_val()` imported via
    // `use sub_b.right.{_tmp, init_val}` must be rejected in BOTH interpreter and JIT.
    let sub_b_right_priv = "fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let mid_priv_bypass = r#"pub fn work() -> i64:
    use sub_b.right.{_tmp, init_val}
    _tmp + init_val()
"#;
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";
    let priv_files = [
        ("sub_b/right.spl", sub_b_right_priv),
        ("mid.spl", mid_priv_bypass),
        ("main.spl", main_work),
    ];
    let flat_err = run_interp_flattened(&priv_files, "main.spl")
        .expect_err("flattened interp must reject cross-dir private fn init_val");
    assert!(
        flat_err.contains("private") && flat_err.contains("init_val"),
        "expected private fn error in flattened interp, got: {flat_err}"
    );
    let unflat_err = run_interp_unflattened(&priv_files, "main.spl")
        .expect_err("unflattened interp must reject cross-dir private fn init_val");
    assert!(
        unflat_err.contains("private") && unflat_err.contains("init_val"),
        "expected private fn error in unflattened interp, got: {unflat_err}"
    );
    let jit_err = run_jit(&priv_files, "main.spl")
        .expect_err("jit must reject cross-dir private fn init_val");
    assert!(
        jit_err.contains("private") && jit_err.contains("init_val"),
        "expected private fn error in jit, got: {jit_err}"
    );

    // 2. Wildcard public-call poisoning: `use sub_b.right.*` reading `_tmp` + calling `pub fn init_val()`
    // from `sub_a2/left2.spl` succeeds without false ambiguity (20 + 900 = 920).
    let sub_a2_left2 = "pub fn init_val() -> i64:\n    900\n";
    let mid_wildcard_pub = r#"use sub_a2.left2.*
pub fn work() -> i64:
    use sub_b.right.*
    val t = _tmp
    t + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a2/left2.spl", sub_a2_left2),
            ("sub_b/right.spl", sub_b_right_priv),
            ("mid.spl", mid_wildcard_pub),
            ("main.spl", main_work),
        ],
        920,
    );

    // 3. Single-collision external dispatch: `sub_a/left.spl::pub fn init_val() -> 900` +
    // unflattened `sub_b/right.spl::pub fn init_val() -> 20` + `_tmp = init_val()`,
    // `use sub_b.right.{_tmp, init_val}; _tmp + init_val()` returns 40 (not 920) in all lanes.
    let sub_a_left_pub = "pub fn init_val() -> i64:\n    900\n";
    let sub_b_right_pub = "pub fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let mid_external_dispatch = r#"use sub_a.left.*
pub fn work() -> i64:
    use sub_b.right.{_tmp, init_val}
    _tmp + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("mid.spl", mid_external_dispatch),
            ("main.spl", main_work),
        ],
        40,
    );
}

#[test]
fn lazy_tuple_assignment_in_block_closure_and_unflattened_toplevel_non_ident_ambiguity() {
    // 1. `use lazy left.*` tuple assignment `(_tmp, y) = (8, 9)` inside a block closure writes through to `left._tmp` (8,8).
    let mid_lazy_tuple_closure = r#"use lazy left.*
pub fn work() -> i64:
    val f = \:
        var y: i64 = 0
        (_tmp, y) = (8, 9)
        _tmp
    f()
"#;
    let main_left_only = r#"use mid.{work}
use left.{owner_tmp}
fn main() -> i64:
    val w = work()
    w * 100 + owner_tmp()
"#;
    assert_all_lanes_ok(
        &[("left.spl", LEFT_SPL), ("mid.spl", mid_lazy_tuple_closure), ("main.spl", main_left_only)],
        808,
    );

    // 2. Unflattened imported module top-level non-identifier ambiguity: `(_tmp, y) = (1, 9)` refused
    // in unflattened interpreter, flattened interpreter, function-local `use mid.{work}`, and JIT.
    let mid_top_tuple = r#"use left.*
use right.*
var y: i64 = 0
(_tmp, y) = (1, 9)
pub fn work() -> i64:
    y
"#;
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ambiguous(
        &[("left.spl", LEFT_SPL), ("right.spl", RIGHT_SPL), ("mid.spl", mid_top_tuple), ("main.spl", main_work)],
        "_tmp",
    );

    let main_local_use_mid = r#"fn main() -> i64:
    use mid.{work}
    work()
"#;
    let local_tuple_files = [
        ("left.spl", LEFT_SPL),
        ("right.spl", RIGHT_SPL),
        ("mid.spl", mid_top_tuple),
        ("main.spl", main_local_use_mid),
    ];
    let err_flat = run_interp_flattened(&local_tuple_files, "main.spl").expect_err("must refuse local-use mid tuple");
    assert!(err_flat.contains("ambiguous private global `_tmp` must be imported explicitly"), "got: {err_flat}");
    let err_unflat = run_interp_unflattened(&local_tuple_files, "main.spl").expect_err("must refuse local-use mid tuple");
    assert!(err_unflat.contains("ambiguous private global `_tmp` must be imported explicitly"), "got: {err_unflat}");

    // 3. Unflattened imported module top-level field assignment `_box.x = 1` refused in unflattened interpreter & local `use mid.{work}`.
    let box_types = "pub struct BoxItem:\n    x: i64\n";
    let left_box = "use box_types.{BoxItem}\nvar _box = BoxItem(x: 10)\n";
    let right_box = "use box_types.{BoxItem}\nvar _box = BoxItem(x: 20)\n";
    let mid_top_field = r#"use left_box.*
use right_box.*
_box.x = 1
pub fn work() -> i64:
    1
"#;
    let field_files = [
        ("box_types.spl", box_types),
        ("left_box.spl", left_box),
        ("right_box.spl", right_box),
        ("mid.spl", mid_top_field),
        ("main.spl", main_work),
    ];
    assert_all_lanes_ambiguous(&field_files, "_box");

    let local_field_files = [
        ("box_types.spl", box_types),
        ("left_box.spl", left_box),
        ("right_box.spl", right_box),
        ("mid.spl", mid_top_field),
        ("main.spl", main_local_use_mid),
    ];
    let err_f_flat = run_interp_flattened(&local_field_files, "main.spl").expect_err("must refuse local-use mid field");
    assert!(err_f_flat.contains("ambiguous private global `_box` must be imported explicitly"), "got: {err_f_flat}");
    let err_f_unflat = run_interp_unflattened(&local_field_files, "main.spl").expect_err("must refuse local-use mid field");
    assert!(err_f_unflat.contains("ambiguous private global `_box` must be imported explicitly"), "got: {err_f_unflat}");
}

#[test]
fn order_independent_unflattened_callable_and_private_glob_non_shadowing() {
    let sub_b_right_priv = "fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let sub_b_right_pub = "pub fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let sub_a_left_pub = "pub fn init_val() -> i64:\n    900\n";
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // 1. Reversed order `init_val() + _tmp` with cross-dir private `sub_b/right.spl::init_val` -> refused in all lanes.
    let mid_rev_priv = r#"pub fn work() -> i64:
    use sub_b.right.{_tmp, init_val}
    init_val() + _tmp
"#;
    let rev_priv_files = [
        ("sub_b/right.spl", sub_b_right_priv),
        ("mid.spl", mid_rev_priv),
        ("main.spl", main_work),
    ];
    let e_flat = run_interp_flattened(&rev_priv_files, "main.spl").expect_err("flattened must reject private init_val");
    assert!(e_flat.contains("private") && e_flat.contains("init_val"), "got: {e_flat}");
    let e_unflat = run_interp_unflattened(&rev_priv_files, "main.spl").expect_err("unflattened must reject private init_val");
    assert!(e_unflat.contains("private") && e_unflat.contains("init_val"), "got: {e_unflat}");
    let e_jit = run_jit(&rev_priv_files, "main.spl").expect_err("jit must reject private init_val");
    assert!(e_jit.contains("private") && e_jit.contains("init_val"), "got: {e_jit}");

    // 2a. Reversed order `init_val() + _tmp` with public `sub_b/right.spl::pub fn init_val() -> 20` +
    // top-level `sub_a/left.spl::pub fn init_val() -> 900` -> 40 in all lanes.
    let mid_rev_pub = r#"use sub_a.left.*
pub fn work() -> i64:
    use sub_b.right.{_tmp, init_val}
    init_val() + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("mid.spl", mid_rev_pub),
            ("main.spl", main_work),
        ],
        40,
    );

    // 2b. Function-body glob `use sub_b.right.*` with public `pub fn init_val() -> 20` alongside
    // single top-level `sub_a/left.spl::pub fn init_val() -> 900` -> 40 in all lanes.
    let mid_glob_pub = r#"use sub_a.left.*
pub fn work() -> i64:
    use sub_b.right.*
    init_val() + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("mid.spl", mid_glob_pub),
            ("main.spl", main_work),
        ],
        40,
    );

    // 3a. Same-dir sibling private `right.spl::fn init_val() -> 20` via `use right.*` does NOT shadow
    // `use sub_a2.left2.*` (920 in all lanes).
    let mid_samedir_glob = r#"use sub_a2.left2.*
pub fn work() -> i64:
    use right.*
    val t = _tmp
    t + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a2/left2.spl", sub_a_left_pub),
            ("right.spl", sub_b_right_priv),
            ("mid.spl", mid_samedir_glob),
            ("main.spl", main_work),
        ],
        920,
    );

    // 3b. Same-dir sibling private `right.spl::fn init_val() -> 20` via `use right.*` does NOT shadow
    // explicit `use sub_a2.left2.{init_val}` (920 in all lanes).
    let mid_samedir_explicit = r#"use sub_a2.left2.{init_val}
pub fn work() -> i64:
    use right.*
    val t = _tmp
    t + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a2/left2.spl", sub_a_left_pub),
            ("right.spl", sub_b_right_priv),
            ("mid.spl", mid_samedir_explicit),
            ("main.spl", main_work),
        ],
        920,
    );

    // 4. `test/` caller importing cross-dir private `test/sub_b/right.spl::fn init_val() -> 20` via `use sub_b.right.*`
    // does NOT shadow `use sub_a2.left2.*` (920 in all lanes).
    let test_entry_src = r#"use sub_a2.left2.*
fn work() -> i64:
    use sub_b.right.*
    val t = _tmp
    t + init_val()
fn main() -> i64:
    work()
"#;
    let test_caller_files = [
        ("test/sub_a2/left2.spl", sub_a_left_pub),
        ("test/sub_b/right.spl", sub_b_right_priv),
        ("test/main.spl", test_entry_src),
    ];
    assert_eq!(
        run_interp_flattened(&test_caller_files, "test/main.spl").expect("flattened interp"),
        920
    );
    assert_eq!(
        run_interp_unflattened(&test_caller_files, "test/main.spl").expect("unflattened interp"),
        920
    );
    assert_eq!(
        run_jit(&test_caller_files, "test/main.spl").expect("jit"),
        920
    );
}

#[test]
fn unflattened_facade_lazy_glob_no_sibling_leak_and_own_fn_precedence() {
    let sub_a_left_pub = "pub fn init_val() -> i64:\n    900\n";
    let sub_b_right_pub = "pub fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let sub_b_right_priv = "fn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let facade_pub = "export use sub_b.right.*\n";
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // 1a. Unflattened facade `facade.spl` (`export use sub_b.right.*`) with `sub_a/left.spl` (900)
    // + `mid.spl` (`use facade.{_tmp, init_val}`) -> 40 in all lanes.
    let mid_fac_explicit = r#"use sub_a.left.*
pub fn work() -> i64:
    use facade.{_tmp, init_val}
    init_val() + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("facade.spl", facade_pub),
            ("mid.spl", mid_fac_explicit),
            ("main.spl", main_work),
        ],
        40,
    );

    // 1b. Same unflattened facade via `use facade.*` -> 40 in all lanes.
    let mid_fac_glob = r#"use sub_a.left.*
pub fn work() -> i64:
    use facade.*
    init_val() + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("facade.spl", facade_pub),
            ("mid.spl", mid_fac_glob),
            ("main.spl", main_work),
        ],
        40,
    );

    // 2. Unflattened facade `facade.spl` WITHOUT `sub_a/left.spl` -> 40 in all lanes (zero unresolved external symbol).
    let mid_fac_solo = r#"pub fn work() -> i64:
    use facade.*
    init_val() + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("sub_b/right.spl", sub_b_right_pub),
            ("facade.spl", facade_pub),
            ("mid.spl", mid_fac_solo),
            ("main.spl", main_work),
        ],
        40,
    );

    // 3. `test/` caller with `val f = init_val; t + f()` -> 920 in all lanes.
    let test_fn_val_src = r#"use sub_a2.left2.*
fn work() -> i64:
    use sub_b.right.*
    val t = _tmp
    val f = init_val
    t + f()
fn main() -> i64:
    work()
"#;
    let test_fn_val_files = [
        ("test/sub_a2/left2.spl", sub_a_left_pub),
        ("test/sub_b/right.spl", sub_b_right_priv),
        ("test/main.spl", test_fn_val_src),
    ];
    assert_eq!(run_interp_flattened(&test_fn_val_files, "test/main.spl").expect("flat"), 920);
    assert_eq!(run_interp_unflattened(&test_fn_val_files, "test/main.spl").expect("unflat"), 920);
    assert_eq!(run_jit(&test_fn_val_files, "test/main.spl").expect("jit"), 920);

    // 4. `use lazy sub_a2.left2.*` + function-body same-dir private `use right.*` -> 920 in all lanes.
    let mid_lazy_pub_vs_priv = r#"use lazy sub_a2.left2.*
pub fn work() -> i64:
    use right.*
    val t = _tmp
    t + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a2/left2.spl", sub_a_left_pub),
            ("right.spl", sub_b_right_priv),
            ("mid.spl", mid_lazy_pub_vs_priv),
            ("main.spl", main_work),
        ],
        920,
    );

    // 5. `<entry>` sibling function `after()` after `work()` ran function-local `use sub_b.right.*` -> 40,1800 (401800).
    let entry_no_leak = r#"use sub_a.left.*
fn work() -> i64:
    use sub_b.right.*
    init_val() + _tmp
fn after() -> i64:
    init_val() + init_val()
fn main() -> i64:
    val a = work()
    val b = after()
    a * 10000 + b
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left_pub),
            ("sub_b/right.spl", sub_b_right_pub),
            ("main.spl", entry_no_leak),
        ],
        401800,
    );

    // 6a. Caller module's own `pub fn init_val() -> 900` vs function-body public `use sub_b.right.*`
    // (both unflattened AND flattened) -> 40 in all lanes.
    let mid_own_vs_pub_glob = r#"pub fn init_val() -> i64:
    900
pub fn work() -> i64:
    use sub_b.right.*
    _tmp + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_b/right.spl", sub_b_right_pub),
            ("mid.spl", mid_own_vs_pub_glob),
            ("main.spl", main_work),
        ],
        40,
    );
    let main_flattening_right = "use sub_b.right.{init_val as _keep}\nuse mid.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ok(
        &[
            ("sub_b/right.spl", sub_b_right_pub),
            ("mid.spl", mid_own_vs_pub_glob),
            ("main.spl", main_flattening_right),
        ],
        40,
    );

    // 6b. Caller module's own `pub fn init_val() -> 900` vs function-body same-dir private `use right.*`
    // (both unflattened AND flattened) -> 920 in all lanes.
    let mid_own_vs_priv_glob = r#"pub fn init_val() -> i64:
    900
pub fn work() -> i64:
    use right.*
    _tmp + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("right.spl", sub_b_right_priv),
            ("mid.spl", mid_own_vs_priv_glob),
            ("main.spl", main_work),
        ],
        920,
    );
    let right_priv_with_pub = "pub fn tag() -> i64:\n    1\nfn init_val() -> i64:\n    20\nvar _tmp: i64 = init_val()\n";
    let main_flattening_priv_right = "use right.{tag}\nuse mid.{work}\nfn main() -> i64:\n    work() + tag() - 1\n";
    assert_all_lanes_ok(
        &[
            ("right.spl", right_priv_with_pub),
            ("mid.spl", mid_own_vs_priv_glob),
            ("main.spl", main_flattening_priv_right),
        ],
        920,
    );
}

#[test]
fn block_scoped_local_use_callable_and_call_site_candidate_precedence() {
    let sub_a_left = "pub fn init_val() -> i64:\n    900\n";
    let sub_b_right = "pub fn init_val() -> i64:\n    20\n";
    let other_mod = "pub fn init_val() -> i64:\n    500\n";
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // [P1-1] Block-scoped local `use sub_b.right.*` and `use sub_b.right.{init_val}` inside `if`
    // and `Expr::If` must unwind on block exit so outer `init_val()` returns 900.
    let mid_if_glob = r#"use sub_a.left.*
pub fn work() -> i64:
    var inside: i64 = 0
    if true:
        use sub_b.right.*
        inside = init_val()
    inside * 1000 + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_if_glob),
            ("main.spl", main_work),
        ],
        20900,
    );

    let mid_if_explicit = r#"use sub_a.left.*
pub fn work() -> i64:
    var inside: i64 = 0
    if true:
        use sub_b.right.{init_val}
        inside = init_val()
    inside * 1000 + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_if_explicit),
            ("main.spl", main_work),
        ],
        20900,
    );

    let mid_expr_if = r#"use sub_a.left.*
pub fn work() -> i64:
    val inside = if true:
        use sub_b.right.*
        init_val()
    else:
        0
    inside * 1000 + init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_a/left.spl", sub_a_left),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_expr_if),
            ("main.spl", main_work),
        ],
        20900,
    );

    // [P1-2] Module declaring BOTH own `fn init_val()` (900) AND `use other.{init_val}` (500):
    // function-body Tier-1 `use sub_b.right.{init_val}` and Tier-2 `use sub_b.right.*` must win -> 20.
    let mid_dual_tier1 = r#"use other.{init_val}
pub fn init_val() -> i64:
    900
pub fn work() -> i64:
    use sub_b.right.{init_val}
    init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("other.spl", other_mod),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_dual_tier1),
            ("main.spl", main_work),
        ],
        20,
    );

    let mid_dual_tier2 = r#"use other.{init_val}
pub fn init_val() -> i64:
    900
pub fn work() -> i64:
    use sub_b.right.*
    init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("other.spl", other_mod),
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_dual_tier2),
            ("main.spl", main_work),
        ],
        20,
    );

    let entry_dual_tier2 = r#"use other.{init_val}
fn init_val() -> i64:
    900
fn main() -> i64:
    use sub_b.right.*
    init_val()
"#;
    assert_all_lanes_ok(
        &[
            ("other.spl", other_mod),
            ("sub_b/right.spl", sub_b_right),
            ("main.spl", entry_dual_tier2),
        ],
        20,
    );

    // [P2] Two sibling functions importing the same unflattened callable both see its global symbol.
    let mid_two_siblings = r#"pub fn first() -> i64:
    use sub_b.right.{init_val}
    init_val()
pub fn second() -> i64:
    use sub_b.right.{init_val}
    init_val()
pub fn work() -> i64:
    first() + second()
"#;
    assert_all_lanes_ok(
        &[
            ("sub_b/right.spl", sub_b_right),
            ("mid.spl", mid_two_siblings),
            ("main.spl", main_work),
        ],
        40,
    );
}

#[test]
fn block_lifo_shadow_unwind_and_local_use_preserves_params_and_enclosing_locals() {
    let left_mod = "var _tmp: i64 = 10\npub fn owner_tmp() -> i64:\n    _tmp\n";
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // 1a. Same-block `val owner_tmp = 42; use left.*` inside statement `if` does NOT overwrite outer `val owner_tmp = 999`.
    let mid_stmt_if_outer = r#"pub fn work() -> i64:
    val owner_tmp: i64 = 999
    var inside: i64 = 0
    if true:
        val owner_tmp: i64 = 42
        use left.*
        inside = _tmp
    inside * 1000 + owner_tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_stmt_if_outer),
            ("main.spl", main_work),
        ],
        10999,
    );

    // 1b. Same-block `val owner_tmp = 42; use left.*` inside `Expr::If` does NOT overwrite outer `val owner_tmp = 999`.
    let mid_expr_if_outer = r#"pub fn work() -> i64:
    val owner_tmp: i64 = 999
    val inside = if true:
        val owner_tmp: i64 = 42
        use left.*
        _tmp
    else:
        0
    inside * 1000 + owner_tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_expr_if_outer),
            ("main.spl", main_work),
        ],
        10999,
    );

    // 1c. Same-block `val owner_tmp = 42; use left.*` inside `if` does NOT leak `owner_tmp` outside the block
    // (outer module-level `pub fn owner_tmp() -> 777` remains visible).
    let mid_no_leak = r#"pub fn owner_tmp() -> i64:
    777
pub fn work() -> i64:
    var inside: i64 = 0
    if true:
        val owner_tmp: i64 = 42
        use left.*
        inside = _tmp
    inside * 1000 + owner_tmp()
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_no_leak),
            ("main.spl", main_work),
        ],
        10777,
    );

    // 2. Function parameter `_tmp` is NOT clobbered by function-body `use left.*`.
    let mid_param = r#"pub fn work_param(_tmp: i64) -> i64:
    use left.*
    _tmp
pub fn work() -> i64:
    work_param(999)
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_param),
            ("main.spl", main_work),
        ],
        999,
    );

    // 3. Enclosing local `val _tmp = 999` is NOT clobbered by nested-block `use left.*`.
    let mid_enclosing = r#"pub fn work() -> i64:
    val _tmp: i64 = 999
    var inside: i64 = 0
    if true:
        use left.*
        inside = _tmp
    inside * 1000 + _tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_enclosing),
            ("main.spl", main_work),
        ],
        999999,
    );
}

#[test]
fn local_use_preserves_params_locals_and_handles_hoisted_let_after_use() {
    let left_mod = r#"var _tmp: i64 = 10
pub fn owner_tmp() -> i64:
    _tmp
pub struct Item:
    v: i64
"#;
    let right_mod = "var _tmp: i64 = 20\npub fn right_tmp() -> i64:\n    _tmp\n";
    let other_mod = "var _tmp: i64 = 888\npub fn other_tmp() -> i64:\n    _tmp\n";
    let mod_a = "pub fn f() -> i64:\n    100\n";
    let mod_b = "pub fn f() -> i64:\n    200\n";
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";

    // 1a. Parameter `owner_tmp: i64` is NOT clobbered by `use left.*` callable -> 1000.
    let mid_param_fn = r#"pub fn work_param(owner_tmp: i64) -> i64:
    use left.*
    owner_tmp + 1
pub fn work() -> i64:
    work_param(999)
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_param_fn),
            ("main.spl", main_work),
        ],
        1000,
    );

    // 1b. Parameter `Item: i64` is NOT clobbered by `use left.*` struct constructor -> 999.
    let mid_param_ctor = r#"pub fn work_param(Item: i64) -> i64:
    use left.*
    Item
pub fn work() -> i64:
    work_param(999)
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_param_ctor),
            ("main.spl", main_work),
        ],
        999,
    );

    // 2a. Same-block `val owner_tmp: i64 = 42; use left.*; owner_tmp` returns 42 (not fn).
    let mid_same_block_val = r#"pub fn work() -> i64:
    val owner_tmp: i64 = 42
    use left.*
    owner_tmp
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_same_block_val),
            ("main.spl", main_work),
        ],
        42,
    );

    // 2b. Later Tier-1 `use mod_b.{f}` STILL overrides earlier `use mod_a.*` -> 200.
    let mid_use_override = r#"pub fn work() -> i64:
    use mod_a.*
    use mod_b.{f}
    f()
"#;
    assert_all_lanes_ok(
        &[
            ("mod_a.spl", mod_a),
            ("mod_b.spl", mod_b),
            ("mid.spl", mid_use_override),
            ("main.spl", main_work),
        ],
        200,
    );

    // 3a. Hoisted `val _tmp = 42` AFTER `use left.*; val before_let = _tmp` reads `left._tmp` (10),
    // not unrelated `other._tmp` (888) -> 1042.
    let mid_hoisted_read = r#"pub fn work() -> i64:
    use left.*
    val before_let = _tmp
    val _tmp: i64 = 42
    before_let * 100 + _tmp
"#;
    let main_with_other = "use other.{other_tmp}\nuse mid.{work}\nfn main() -> i64:\n    val _ = other_tmp()\n    work()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("other.spl", other_mod),
            ("mid.spl", mid_hoisted_read),
            ("main.spl", main_with_other),
        ],
        1042,
    );

    // 3b. Ambiguous `use left.*; use right.*; val before_let = _tmp; val _tmp = 42` MUST refuse in all lanes.
    let mid_hoisted_ambig = r#"pub fn work() -> i64:
    use left.*
    use right.*
    val before_let = _tmp
    val _tmp: i64 = 42
    before_let * 100 + _tmp
"#;
    assert_all_lanes_ambiguous(
        &[
            ("left.spl", left_mod),
            ("right.spl", right_mod),
            ("mid.spl", mid_hoisted_ambig),
            ("main.spl", main_work),
        ],
        "_tmp",
    );

    // 4. Pre-`let` write inside `if true: use left.*; _tmp = 25; val _tmp = 42; return _tmp`
    // writes 25 to `left._tmp` and returns 42 -> 42025.
    let mid_pre_let_write = r#"pub fn work() -> i64:
    if true:
        use left.*
        _tmp = 25
        val _tmp: i64 = 42
        return _tmp
    0
"#;
    let main_read_left = "use left.{owner_tmp}\nuse mid.{work}\nfn main() -> i64:\n    val w = work()\n    w * 1000 + owner_tmp()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_pre_let_write),
            ("main.spl", main_read_left),
        ],
        42025,
    );
}

#[test]
fn test_pass12_p1_1_scoped_user_shadow_save_restore_and_implicit_local() {
    let left_mod = "var _tmp: i64 = 10\nvar _acc_: i64 = 9\npub fn owner_tmp() -> i64:\n    _tmp\npub fn bump_left() -> i64:\n    _tmp = _tmp + 5\n    _tmp\n";
    let mod_a = "pub fn helper() -> i64:\n    100\n";
    let mod_b = "pub fn helper() -> i64:\n    200\n";

    // 1. `if val Some(_tmp) = Some(77)` shadows outer `use left.*` `_tmp`, then
    // restores `global_bindings["_tmp"]` so post-`if` read & write still reach `left._tmp`.
    let mid_if_val = r#"pub fn work() -> i64:
    use left.*
    var seen_in: i64 = 0
    val opt = Some(77)
    if val Some(_tmp) = opt:
        seen_in = _tmp
    val after_read = _tmp
    _tmp = 33
    seen_in * 100 + after_read
"#;
    let main_read_left = "use left.{owner_tmp}\nuse mid.{work}\nfn main() -> i64:\n    val w = work()\n    w * 100 + owner_tmp()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_if_val),
            ("main.spl", main_read_left),
        ],
        771033,
    );

    // 2. `for _tmp in [5, 6]` and `match Some(8): case Some(_tmp) if _tmp == 8:`
    // satisfy `is_active_user_local` inside the loop/arm/guard AND restore `left._tmp` afterward.
    let mid_for_and_match = r#"pub fn work() -> i64:
    use left.*
    var sum: i64 = 0
    for _tmp in [5, 6]:
        use left.*
        sum = sum + _tmp
    val opt = Some(8)
    var m: i64 = 0
    match opt:
        case Some(_tmp) if _tmp == 8:
            use left.*
            m = _tmp
        case _:
            m = 0
    _tmp = 44
    sum * 10 + m
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_for_and_match),
            ("main.spl", main_read_left),
        ],
        11844,
    );

    // 3. `if val Some(helper) = Some(7)` restores outer `use mod_a.{helper}` (`value_names`),
    // so after `if val` exits `use mod_b.{helper}` still overrides or `helper()` still calls `mod_a.helper`.
    let mid_callable_restore = r#"pub fn work() -> i64:
    use mod_a.{helper}
    var inner: i64 = 0
    val opt = Some(7)
    if val Some(helper) = opt:
        inner = helper
    val outer = helper()
    inner * 1000 + outer
"#;
    let main_work = "use mid.{work}\nfn main() -> i64:\n    work()\n";
    assert_all_lanes_ok(
        &[
            ("mod_a.spl", mod_a),
            ("mod_b.spl", mod_b),
            ("mid.spl", mid_callable_restore),
            ("main.spl", main_work),
        ],
        7100,
    );

    // 4. Genuine `is_first_assignment` implicit local `_acc_ = 55` is marked local so a
    // subsequent `use left.*` does not clobber `_acc_` with `left._acc_` (9).
    let mid_implicit_local = r#"pub fn work() -> i64:
    _acc_ = 55
    use left.*
    _acc_
"#;
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_implicit_local),
            ("main.spl", main_work),
        ],
        55,
    );
}

#[test]
fn test_pass12_p1_2_pre_let_local_use_window_refresh_and_forward() {
    let left_mod = "var _tmp: i64 = 10\npub fn owner_tmp() -> i64:\n    _tmp\npub fn bump_left() -> i64:\n    _tmp = _tmp + 5\n    _tmp\n";

    // Pre-`let` window before a hoisted `val _tmp = 42` in the same block:
    // 1) `bump_left()` updates `left._tmp` from 10 to 15; pre-`let` read sees live 15.
    // 2) Pre-`let` assignment `_tmp = 25` and compound update `_tmp += 5` update `left._tmp` to 30.
    // 3) `val _tmp: i64 = 42` flushes + forwards `(left, _tmp) = 30` before dropping `global_bindings`,
    //    then shadows `_tmp` with 42 for the rest of the block.
    let mid_pre_let_window = r#"pub fn work() -> i64:
    if true:
        use left.*
        val _ = bump_left()
        val after_bump = _tmp
        _tmp = 25
        _tmp += 5
        val _tmp: i64 = 42
        return after_bump * 100 + _tmp
    0
"#;
    let main_read_left = "use left.{owner_tmp}\nuse mid.{work}\nfn main() -> i64:\n    val w = work()\n    w * 100 + owner_tmp()\n";
    assert_all_lanes_ok(
        &[
            ("left.spl", left_mod),
            ("mid.spl", mid_pre_let_window),
            ("main.spl", main_read_left),
        ],
        154230,
    );
}
