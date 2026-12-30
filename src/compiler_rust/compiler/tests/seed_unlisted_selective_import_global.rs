//! Unlisted module variables of a selectively-imported module (`use leaf.{read}`)
//! must be rejected on both read and write in the seed interpreter (flattened
//! and unflattened) and in the seed JIT, while explicitly listed, aliased,
//! glob-imported, local, and own-module variables remain valid and write
//! through to the defining module.
//!
//! Bug: doc/08_tracking/bug/db/seed_unlisted_import_name_write_stays_local_2026-12-26.sdn

use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter::{self, UNLISTED_SELECTIVE_IMPORT_TAG};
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

const LEAF_SPL: &str = r#"pub var counter: i64 = 3
pub val limit: i64 = 10

pub fn read() -> i64:
    counter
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
    interpreter::set_current_file(None);
    let hir_module = hir_res.map_err(|e| format!("{e}"))?;
    let mir_module = mir::lower_to_mir(&hir_module).map_err(|e| format!("{e}"))?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("{e:?}"))?;
    jit.compile_module(&mir_module).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("{e:?}")) }
}

fn assert_unlisted_rejected(res: Result<impl std::fmt::Debug, String>, var_name: &str, lane: &str) {
    match res {
        Err(msg) => {
            assert!(
                msg.contains(UNLISTED_SELECTIVE_IMPORT_TAG) && msg.contains(var_name),
                "{lane}: expected {UNLISTED_SELECTIVE_IMPORT_TAG} mentioning `{var_name}`, got: {msg}"
            );
        }
        Ok(val) => panic!("{lane}: expected {UNLISTED_SELECTIVE_IMPORT_TAG} for `{var_name}`, but succeeded with {val:?}"),
    }
}

#[test]
fn repro_unlisted_var_write_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}

fn main() -> i64:
    counter = 40
    counter * 100 + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn repro_unlisted_val_read_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}

fn main() -> i64:
    limit + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "limit", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "limit", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "limit", "jit");
}

#[test]
fn unlisted_top_level_write_rejected_in_interp_and_jit() {
    let main = r#"use leaf.{read}
counter = 40
fn main() -> i64:
    read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_var_write_inside_imported_module_rejected() {
    let mid = r#"use leaf.{read}

pub fn mid_write() -> i64:
    counter = 40
    read()
"#;
    let main = r#"use mid.{mid_write}

fn main() -> i64:
    mid_write()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("mid.spl", mid), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_original_name_after_aliased_import_rejected() {
    let main = r#"use leaf.{counter as c, read}

fn main() -> i64:
    counter = 40
    c + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn unlisted_var_through_reexport_facade_rejected() {
    let facade = "export use leaf.*\n";
    let main = r#"use facade.{read}

fn main() -> i64:
    counter = 40
    read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("facade.spl", facade), ("main.spl", main)];
    assert_unlisted_rejected(run_interp_flattened(&files, "main.spl"), "counter", "interp-flattened");
    assert_unlisted_rejected(run_interp_unflattened(&files, "main.spl"), "counter", "interp-unflattened");
    assert_unlisted_rejected(run_jit(&files, "main.spl"), "counter", "jit");
}

#[test]
fn listed_selective_import_writes_through_in_fn_and_top_level() {
    let main_fn = r#"use leaf.{counter, read}

fn main() -> i64:
    counter = 40
    counter * 100 + read()
"#;
    let files_fn = [("leaf.spl", LEAF_SPL), ("main.spl", main_fn)];
    assert_eq!(run_interp_flattened(&files_fn, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files_fn, "main.spl"), Ok(4040));
    assert_eq!(run_jit(&files_fn, "main.spl"), Ok(4040));

    let main_top = r#"use leaf.{counter, read}
counter = 40
return (counter * 100 + read()).to_i32()
"#;
    let files_top = [("leaf.spl", LEAF_SPL), ("main.spl", main_top)];
    assert_eq!(run_interp_flattened(&files_top, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files_top, "main.spl"), Ok(4040));
}

#[test]
fn aliased_selective_import_writes_through_in_interp_and_jit() {
    let main = r#"use leaf.{counter as c, read}

fn main() -> i64:
    c = 40
    c * 100 + read()
"#;
    let files = [("leaf.spl", LEAF_SPL), ("main.spl", main)];
    assert_eq!(run_interp_flattened(&files, "main.spl"), Ok(4040));
    assert_eq!(run_interp_unflattened(&files, "main.spl"), Ok(4040));
    assert_eq!(run_jit(&files, "main.spl"), Ok(4040));
}

#[test]
fn glob_import_and_explicit_local_or_own_global_shadow_remain_valid() {
    let main_glob = r#"use leaf.*

fn main() -> i64:
    counter = 40
    counter * 100 + read() + limit
"#;
    let files_glob = [("leaf.spl", LEAF_SPL), ("main.spl", main_glob)];
    assert_eq!(run_interp_flattened(&files_glob, "main.spl"), Ok(4050));
    assert_eq!(run_interp_unflattened(&files_glob, "main.spl"), Ok(4050));
    assert_eq!(run_jit(&files_glob, "main.spl"), Ok(4050));

    let main_local = r#"use leaf.{read}

fn main() -> i64:
    var counter: i64 = 40
    counter = 41
    counter * 100 + read()
"#;
    let files_local = [("leaf.spl", LEAF_SPL), ("main.spl", main_local)];
    assert_eq!(run_interp_flattened(&files_local, "main.spl"), Ok(4103));
    assert_eq!(run_interp_unflattened(&files_local, "main.spl"), Ok(4103));
    assert_eq!(run_jit(&files_local, "main.spl"), Ok(4103));

    let main_own = r#"use leaf.{read}
var counter: i64 = 50

fn main() -> i64:
    counter = 51
    counter * 100 + read()
"#;
    let files_own = [("leaf.spl", LEAF_SPL), ("main.spl", main_own)];
    assert_eq!(run_interp_flattened(&files_own, "main.spl"), Ok(5103));
    assert_eq!(run_interp_unflattened(&files_own, "main.spl"), Ok(5103));
    assert_eq!(run_jit(&files_own, "main.spl"), Ok(5103));
}

/// A listed name in a library initializer stays valid when the entry imports the
/// same module without that name: the imports of the library decide, not the entry's.
#[test]
fn library_initializer_uses_the_imports_of_its_own_module() {
    let files: &[(&str, &str)] = &[
        ("base.spl", "pub const MARK: i64 = 5\npub const OTHER: i64 = 7\n"),
        (
            "user.spl",
            "use base.{MARK}\npub const COPY: i64 = MARK\npub val seen: i64 = MARK + 1\npub fn total() -> i64:\n    COPY + seen\n",
        ),
        (
            "main.spl",
            "use base.{OTHER}\nuse user.{total}\nfn main() -> i64:\n    OTHER + total()\n",
        ),
    ];
    assert_eq!(run_interp_flattened(files, "main.spl"), Ok(18));
    assert_eq!(run_interp_unflattened(files, "main.spl"), Ok(18));
    assert_eq!(run_jit(files, "main.spl"), Ok(18));

    // The rule itself holds in an initializer too.
    let unlisted: &[(&str, &str)] = &[
        files[0],
        ("user.spl", "use base.{OTHER}\npub const COPY: i64 = MARK\npub fn total() -> i64:\n    COPY\n"),
        ("main.spl", "use base.{MARK}\nuse user.{total}\nfn main() -> i64:\n    MARK + total()\n"),
    ];
    let err = run_interp_flattened(unlisted, "main.spl").unwrap_err();
    assert!(err.contains(UNLISTED_SELECTIVE_IMPORT_TAG), "{err}");
}
