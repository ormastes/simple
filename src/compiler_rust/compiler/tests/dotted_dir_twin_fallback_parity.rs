//! Regression & prevention tests for `seed_driver_dotted_dir_fallback_disagree_2026-12-16`.
//!
//! When both a nested directory (`src/app/package/registry/`) and a dotted twin
//! (`src/app/package.registry/`) exist:
//! - A leaf present in both (`app.package.registry.auth`) resolves to the nested
//!   file (matching the pure-Simple driver `_driver_resolve_entry_import`).
//! - A leaf present only in the dotted directory (`app.package.registry.verify`)
//!   falls back per-leaf to the dotted directory instead of failing with E1034
//!   ("module path segment `app` not found").

use simple_compiler::hir;
use simple_compiler::interpreter;
use simple_compiler::module_resolver::ModuleResolver;
use simple_compiler::pipeline::module_loader::load_module_with_imports;
use simple_parser::Parser;
use simple_parser::ast::ModulePath;
use std::collections::HashSet;
use std::fs;
use std::path::Path;
use std::sync::{Mutex, MutexGuard};
use tempfile::tempdir;

static INTERP_TEST_LOCK: Mutex<()> = Mutex::new(());

fn interp_lock() -> MutexGuard<'static, ()> {
    INTERP_TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

fn eval_unflattened(main_path: &Path) -> Result<i32, String> {
    let source = fs::read_to_string(main_path).map_err(|e| e.to_string())?;
    let ast = Parser::new(&source).parse().map_err(|e| format!("parse: {e:?}"))?;
    let _serial = interp_lock();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::clear_bdd_state();
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let res = interpreter::evaluate_module(&ast.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn eval_flattened(main_path: &Path) -> Result<i32, String> {
    let _serial = interp_lock();
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::clear_bdd_state();
    let loaded = load_module_with_imports(main_path, &mut HashSet::new()).map_err(|e| format!("{e}"))?;
    interpreter::set_current_file(Some(main_path.to_path_buf()));
    let res = interpreter::evaluate_module(&loaded.items).map_err(|e| format!("{e}"));
    interpreter::set_current_file(None);
    res
}

fn lower_hir_per_file(main_path: &Path) -> Result<(), String> {
    let source = fs::read_to_string(main_path).map_err(|e| e.to_string())?;
    let ast = Parser::new(&source).parse().map_err(|e| format!("parse: {e:?}"))?;
    hir::lower_with_context(&ast, main_path)
        .map(|_| ())
        .map_err(|e| format!("{e}"))
}

#[test]
fn per_leaf_dotted_dir_fallback_matches_driver_when_nested_twin_exists() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();

    let nested = root.join("src/app/package/registry");
    let dotted = root.join("src/app/package.registry");
    let caller_dir = root.join("src/app/yank");
    fs::create_dir_all(&nested).unwrap();
    fs::create_dir_all(&dotted).unwrap();
    fs::create_dir_all(&caller_dir).unwrap();

    // `auth` exists in both: nested must win (returns 10, dotted returns 99).
    fs::write(nested.join("auth.spl"), "pub fn auth_tag() -> i64:\n    10\n").unwrap();
    fs::write(dotted.join("auth.spl"), "pub fn auth_tag() -> i64:\n    99\n").unwrap();
    // `verify` exists only in dotted: must fall back per-leaf (returns 32).
    fs::write(dotted.join("verify.spl"), "pub fn verify_tag() -> i64:\n    32\n").unwrap();

    let main_path = caller_dir.join("main.spl");
    fs::write(
        &main_path,
        "use app.package.registry.auth.{auth_tag}\nuse app.package.registry.verify.{verify_tag}\n\nmain = auth_tag() + verify_tag()\n",
    )
    .unwrap();

    // 1. ModuleResolver (HIR/JIT)
    let resolver = ModuleResolver::single_file_with_project_hint(&main_path, None);
    let auth_resolved = resolver
        .resolve(
            &ModulePath::new(vec!["app".into(), "package".into(), "registry".into(), "auth".into()]),
            &main_path,
        )
        .expect("app.package.registry.auth must resolve");
    assert_eq!(
        fs::canonicalize(&auth_resolved.path).unwrap(),
        fs::canonicalize(nested.join("auth.spl")).unwrap(),
        "when both nested twin and dotted dir contain the leaf, nested must win"
    );

    let verify_resolved = resolver
        .resolve(
            &ModulePath::new(vec!["app".into(), "package".into(), "registry".into(), "verify".into()]),
            &main_path,
        )
        .expect("app.package.registry.verify must fall back to dotted dir when nested twin lacks leaf");
    assert_eq!(
        fs::canonicalize(&verify_resolved.path).unwrap(),
        fs::canonicalize(dotted.join("verify.spl")).unwrap()
    );

    // 2. HIR per-file lowering
    lower_hir_per_file(&main_path).expect("HIR per-file lowering must resolve both nested and dotted-fallback leaves");

    // 3. Flattened module_loader + interpreter
    assert_eq!(eval_flattened(&main_path).expect("flattened eval"), 42);

    // 4. Unflattened interpreter
    assert_eq!(eval_unflattened(&main_path).expect("unflattened eval"), 42);
}

#[test]
fn multi_segment_dotted_dir_fallback_works_with_nested_twin() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();

    let nested = root.join("src/app/ui/chromium/acid2");
    let dotted = root.join("src/app/ui.chromium.acid2");
    let caller_dir = root.join("src/app/runner");
    fs::create_dir_all(&nested).unwrap();
    fs::create_dir_all(&dotted).unwrap();
    fs::create_dir_all(&caller_dir).unwrap();

    fs::write(nested.join("nested_leaf.spl"), "pub fn nested_val() -> i64:\n    7\n").unwrap();
    fs::write(dotted.join("__init__.spl"), "pub fn pkg_val() -> i64:\n    15\n").unwrap();
    fs::write(dotted.join("grid.spl"), "pub fn grid_val() -> i64:\n    20\n").unwrap();

    let main_path = caller_dir.join("main.spl");
    fs::write(
        &main_path,
        "use app.ui.chromium.acid2.{pkg_val}\nuse app.ui.chromium.acid2.grid.{grid_val}\nuse app.ui.chromium.acid2.nested_leaf.{nested_val}\n\nmain = pkg_val() + grid_val() + nested_val()\n",
    )
    .unwrap();

    let resolver = ModuleResolver::single_file_with_project_hint(&main_path, None);
    let pkg_resolved = resolver
        .resolve(
            &ModulePath::new(vec!["app".into(), "ui".into(), "chromium".into(), "acid2".into()]),
            &main_path,
        )
        .expect("app.ui.chromium.acid2 package must fall back to dotted __init__.spl");
    assert_eq!(
        fs::canonicalize(&pkg_resolved.path).unwrap(),
        fs::canonicalize(dotted.join("__init__.spl")).unwrap()
    );

    let grid_resolved = resolver
        .resolve(
            &ModulePath::new(vec![
                "app".into(),
                "ui".into(),
                "chromium".into(),
                "acid2".into(),
                "grid".into(),
            ]),
            &main_path,
        )
        .expect("app.ui.chromium.acid2.grid must fall back to dotted dir");
    assert_eq!(
        fs::canonicalize(&grid_resolved.path).unwrap(),
        fs::canonicalize(dotted.join("grid.spl")).unwrap()
    );

    lower_hir_per_file(&main_path).expect("HIR per-file lowering");
    assert_eq!(eval_flattened(&main_path).expect("flattened eval"), 42);
    assert_eq!(eval_unflattened(&main_path).expect("unflattened eval"), 42);
}

#[test]
fn unambiguous_dotted_dir_without_nested_parent_resolves() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();

    // No `src/app/game/` directory exists at all — only `src/app/game.breakout/`.
    let dotted = root.join("src/app/game.breakout");
    let caller_dir = root.join("src/app/launcher");
    fs::create_dir_all(&dotted).unwrap();
    fs::create_dir_all(&caller_dir).unwrap();

    fs::write(dotted.join("engine.spl"), "pub fn score() -> i64:\n    42\n").unwrap();
    let main_path = caller_dir.join("main.spl");
    fs::write(&main_path, "use app.game.breakout.engine.{score}\n\nmain = score()\n").unwrap();

    lower_hir_per_file(&main_path).expect("HIR lowering for unambiguous dotted dir");
    assert_eq!(eval_flattened(&main_path).expect("flattened eval"), 42);
    assert_eq!(eval_unflattened(&main_path).expect("unflattened eval"), 42);
}

#[test]
fn missing_leaf_with_twin_dirs_still_fails_closed() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();

    let nested = root.join("src/app/package/registry");
    let dotted = root.join("src/app/package.registry");
    let caller_dir = root.join("src/app/yank");
    fs::create_dir_all(&nested).unwrap();
    fs::create_dir_all(&dotted).unwrap();
    fs::create_dir_all(&caller_dir).unwrap();

    fs::write(nested.join("auth.spl"), "pub fn auth_tag() -> i64:\n    10\n").unwrap();
    fs::write(dotted.join("verify.spl"), "pub fn verify_tag() -> i64:\n    32\n").unwrap();

    let main_path = caller_dir.join("main.spl");
    fs::write(
        &main_path,
        "use app.package.registry.nonexistent.{missing_fn}\n\nmain = missing_fn()\n",
    )
    .unwrap();

    let resolver = ModuleResolver::single_file_with_project_hint(&main_path, None);
    let resolved = resolver.resolve(
        &ModulePath::new(vec![
            "app".into(),
            "package".into(),
            "registry".into(),
            "nonexistent".into(),
        ]),
        &main_path,
    );
    assert!(resolved.is_err(), "missing leaf must fail closed, got {resolved:?}");
    assert!(
        lower_hir_per_file(&main_path).is_err(),
        "HIR lowering must fail on missing leaf"
    );
    assert!(
        eval_unflattened(&main_path).is_err(),
        "unflattened interpreter must fail on missing leaf"
    );
}

#[test]
fn non_twin_nested_sibling_and_dotted_dir_coexist_cleanly() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir_all(root.join(".git")).unwrap();

    let nested_parent = root.join("src/app/package");
    let dotted = root.join("src/app/package.registry");
    let caller_dir = root.join("src/app/yank");
    fs::create_dir_all(&nested_parent).unwrap();
    fs::create_dir_all(&dotted).unwrap();
    fs::create_dir_all(&caller_dir).unwrap();

    fs::write(nested_parent.join("mobile_cli.spl"), "pub fn mobile_tag() -> i64:\n    12\n").unwrap();
    fs::write(dotted.join("verify.spl"), "pub fn verify_tag() -> i64:\n    30\n").unwrap();

    let main_path = caller_dir.join("main.spl");
    fs::write(
        &main_path,
        "use app.package.mobile_cli.{mobile_tag}\nuse app.package.registry.verify.{verify_tag}\n\nmain = mobile_tag() + verify_tag()\n",
    )
    .unwrap();

    lower_hir_per_file(&main_path).expect("HIR lowering for coexisting sibling and dotted dir");
    assert_eq!(eval_flattened(&main_path).expect("flattened eval"), 42);
    assert_eq!(eval_unflattened(&main_path).expect("unflattened eval"), 42);
}
