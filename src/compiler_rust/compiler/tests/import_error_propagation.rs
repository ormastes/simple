//! Regression & prevention tests for `failed_to_load_imported_types_is_only_a_warning_2026-08-07`
//! (Rust seed HIR lowering `load_imported_types` error propagation).

use simple_compiler::hir::{LowerError, Lowerer, TypeId};
use simple_compiler::module_resolver::ModuleResolver;
use simple_parser::Parser;
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn lower_file_both_paths(project_root: &Path, src_root: &Path, file_path: &Path) -> (Result<(), String>, Result<(), String>) {
    let source = fs::read_to_string(file_path).expect("read entry file");
    let ast = Parser::new(&source).parse().expect("entry parses");

    let resolver_a = ModuleResolver::new(project_root.to_path_buf(), src_root.to_path_buf());
    let res_a = Lowerer::with_module_resolver(resolver_a, file_path.to_path_buf())
        .lower_module(&ast)
        .map(|_| ())
        .map_err(|e| format!("{e}"));

    let resolver_b = ModuleResolver::new(project_root.to_path_buf(), src_root.to_path_buf());
    let res_b = Lowerer::with_module_resolver(resolver_b, file_path.to_path_buf())
        .lower_module_with_warnings(&ast)
        .map(|_| ())
        .map_err(|e| format!("{e}"));

    (res_a, res_b)
}

#[test]
fn reproducer_unparseable_imported_module_must_fail_closed() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();

    fs::write(src.join("broken.spl"), "fn broken(\n").unwrap();
    let main_path = src.join("main.spl");
    fs::write(
        &main_path,
        "use broken.{Widget}\n\nfn main() -> i64:\n    0\n",
    )
    .unwrap();

    let (res_a, res_b) = lower_file_both_paths(dir.path(), &src, &main_path);
    let err_a = res_a.expect_err("lower_module must fail closed when imported module fails to parse");
    let err_b = res_b.expect_err("lower_module_with_warnings must fail closed when imported module fails to parse");
    assert!(
        err_a.contains("Failed to read or parse module file"),
        "expected module parse error in lower_module, got: {err_a}"
    );
    assert!(
        err_b.contains("Failed to read or parse module file"),
        "expected module parse error in lower_module_with_warnings, got: {err_b}"
    );
}

#[test]
fn reproducer_missing_stdlib_module_inside_repo_must_fail_closed() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    let lib = src.join("lib").join("nogc_async_mut");
    let app = src.join("app");
    fs::create_dir_all(&lib).unwrap();
    fs::create_dir_all(&app).unwrap();
    fs::write(lib.join("mod.spl"), "fn ok() -> i64:\n    1\n").unwrap();

    let main_path = app.join("main.spl");
    fs::write(
        &main_path,
        "use std.nonexistent_r100_mod.{Ghost}\n\nfn main() -> i64:\n    0\n",
    )
    .unwrap();

    let (res_a, res_b) = lower_file_both_paths(dir.path(), &src, &main_path);
    let err_a = res_a.expect_err("lower_module must fail closed for missing std.* when stdlib root exists");
    let err_b = res_b.expect_err("lower_module_with_warnings must fail closed for missing std.* when stdlib root exists");
    assert!(
        err_a.contains("cannot resolve import") && err_a.contains("std.nonexistent_r100_mod"),
        "expected UnresolvedImport for std.nonexistent_r100_mod in lower_module, got: {err_a}"
    );
    assert!(
        err_b.contains("cannot resolve import") && err_b.contains("std.nonexistent_r100_mod"),
        "expected UnresolvedImport for std.nonexistent_r100_mod in lower_module_with_warnings, got: {err_b}"
    );
}

#[test]
fn prevention_export_use_failure_must_propagate() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();

    let missing_facade = src.join("missing_facade.spl");
    fs::write(&missing_facade, "export use missing_reexport_target.{Ghost}\n").unwrap();
    let (res_a, res_b) = lower_file_both_paths(dir.path(), &src, &missing_facade);
    let err_a = res_a.expect_err("lower_module must fail closed on unresolved export use");
    let err_b = res_b.expect_err("lower_module_with_warnings must fail closed on unresolved export use");
    assert!(err_a.contains("cannot resolve import"), "got: {err_a}");
    assert!(err_b.contains("cannot resolve import"), "got: {err_b}");

    fs::write(src.join("broken_target.spl"), "struct Bad(\n").unwrap();
    let broken_facade = src.join("broken_facade.spl");
    fs::write(&broken_facade, "export use broken_target.{Bad}\n").unwrap();
    let (res_c, res_d) = lower_file_both_paths(dir.path(), &src, &broken_facade);
    assert!(
        res_c.is_err() && res_d.is_err(),
        "export use targeting an unparseable module must fail closed: ({res_c:?}, {res_d:?})"
    );
}

#[test]
fn prevention_transitive_import_loader_failure_must_propagate() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();

    fs::write(
        src.join("mid_missing.spl"),
        "use missing_transitive_leaf.{Leaf}\n\nfn helper() -> i64:\n    1\n",
    )
    .unwrap();
    let main_missing = src.join("main_missing.spl");
    fs::write(
        &main_missing,
        "use mid_missing.{helper}\n\nfn main() -> i64:\n    helper()\n",
    )
    .unwrap();

    let (res_a, res_b) = lower_file_both_paths(dir.path(), &src, &main_missing);
    let err_a = res_a.expect_err("lower_module must propagate transitive unresolved import");
    let err_b = res_b.expect_err("lower_module_with_warnings must propagate transitive unresolved import");
    assert!(
        err_a.contains("cannot resolve import") && err_a.contains("missing_transitive_leaf"),
        "expected missing_transitive_leaf error, got: {err_a}"
    );
    assert!(
        err_b.contains("cannot resolve import") && err_b.contains("missing_transitive_leaf"),
        "expected missing_transitive_leaf error, got: {err_b}"
    );

    fs::write(src.join("broken_leaf.spl"), "fn bad(\n").unwrap();
    fs::write(
        src.join("mid_broken.spl"),
        "use broken_leaf.{Leaf}\n\nfn helper() -> i64:\n    1\n",
    )
    .unwrap();
    let main_broken = src.join("main_broken.spl");
    fs::write(
        &main_broken,
        "use mid_broken.{helper}\n\nfn main() -> i64:\n    helper()\n",
    )
    .unwrap();
    let (res_c, res_d) = lower_file_both_paths(dir.path(), &src, &main_broken);
    assert!(
        res_c.is_err() && res_d.is_err(),
        "transitive parse error must propagate: ({res_c:?}, {res_d:?})"
    );
}

#[test]
fn valid_transitive_and_export_use_imports_lower_with_concrete_types() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("src");
    fs::create_dir_all(&src).unwrap();

    fs::write(
        src.join("leaf.spl"),
        "struct Metric:\n    count: i64\n",
    )
    .unwrap();
    fs::write(
        src.join("mid.spl"),
        "use leaf.{Metric}\n\nfn metric_count(m: Metric) -> i64:\n    m.count\n",
    )
    .unwrap();
    fs::write(
        src.join("facade.spl"),
        "export use mid.{metric_count}\nexport use leaf.{Metric}\n",
    )
    .unwrap();
    let main_path = src.join("main.spl");
    fs::write(
        &main_path,
        "use facade.{Metric, metric_count}\n\nfn main() -> i64:\n    val m = Metric(count: 42)\n    metric_count(m)\n",
    )
    .unwrap();

    let source = fs::read_to_string(&main_path).unwrap();
    let ast = Parser::new(&source).parse().expect("parse main");
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), src);
    let hir = Lowerer::with_module_resolver(resolver, main_path)
        .lower_module(&ast)
        .expect("valid transitive and export use imports must lower");
    let main_fn = hir.functions.iter().find(|f| f.name == "main").expect("main fn");
    assert_eq!(main_fn.return_type, TypeId::I64);
}

#[test]
fn standalone_outside_repo_stdlib_preload_policy_remains_non_fatal() {
    let dir = tempdir().unwrap();
    let file = dir.path().join("standalone.spl");
    let source = "use std.text.{split}\n\nfn main() -> i64:\n    0\n";
    fs::write(&file, source).unwrap();
    let ast = Parser::new(source).parse().expect("parse standalone");
    let resolver = ModuleResolver::single_file(&file);
    let res = Lowerer::with_module_resolver(resolver, file).lower_module(&ast);
    assert!(
        !matches!(res, Err(LowerError::UnresolvedImport { .. })),
        "outside-repo stdlib preload without stdlib roots must stay non-fatal: {res:?}"
    );
    res.expect("standalone outside-repo stdlib import stays warning");
}
