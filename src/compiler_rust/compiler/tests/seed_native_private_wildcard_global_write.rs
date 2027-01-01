//! Regression tests for `seed_native_private_wildcard_global_write_is_local_2026-12-31`:
//! writing to a `_`-prefixed module variable imported via `use owner.*` in the
//! seed native build (`NativeProjectBuilder`) must update the owning module's
//! global rather than minting a function-local variable, while preserving
//! fail-closed ambiguity, immutability, and shadowing rules.

use simple_common::target::{Target, TargetArch, TargetOS};
use simple_compiler::codegen::JitCompiler;
use simple_compiler::interpreter;
use simple_compiler::pipeline::{module_loader, NativeBuildConfig, NativeProjectBuilder};
use simple_compiler::{hir, mir};
use std::collections::{HashMap, HashSet};
use std::path::Path;
use std::sync::Mutex;
use tempfile::tempdir;

static TEST_LOCK: Mutex<()> = Mutex::new(());

type Files<'a> = &'a [(&'a str, &'a str)];

fn write_files(dir: &Path, files: Files) {
    for (name, content) in files {
        let path = dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        std::fs::write(path, content).unwrap();
    }
}

fn native_run(files: Files) -> Result<String, String> {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    let source = dir.path().join("src");
    std::fs::create_dir_all(&source).unwrap();
    write_files(&source, files);
    let exe = dir.path().join("probe");
    let built = NativeProjectBuilder::new(dir.path().to_path_buf(), exe.clone())
        .config(NativeBuildConfig {
            entry_closure: true,
            cache_dir: Some(dir.path().join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .map_err(|e| format!("{e:?}"))?;
    if built.failed != 0 {
        return Err(format!("{} file(s) failed: {:?}", built.failed, built.failures));
    }
    let run = std::process::Command::new(exe).output().unwrap();
    assert!(run.status.success(), "{run:?}");
    Ok(String::from_utf8_lossy(&run.stdout).trim().to_string())
}

#[test]
fn wildcard_imported_private_dict_write_updates_owner_module() {
    let out = native_run(&[
        (
            "owner.spl",
            "var _tab: Dict<text, i64> = {}\npub fn show_len():\n    print(_tab.len())\n",
        ),
        (
            "filler.spl",
            "use owner.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
        ),
        (
            "main.spl",
            "use filler.{fill}\nuse owner.{show_len}\nfn main():\n    fill()\n    show_len()\n",
        ),
    ])
    .expect("native build should succeed");
    assert_eq!(out, "1");
}

#[test]
fn wildcard_imported_pub_private_dict_write_updates_owner_module() {
    let out = native_run(&[
        (
            "owner.spl",
            "pub var _tab: Dict<text, i64> = {}\npub fn show_len():\n    print(_tab.len())\n",
        ),
        (
            "filler.spl",
            "use owner.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
        ),
        (
            "main.spl",
            "use filler.{fill}\nuse owner.{show_len}\nfn main():\n    fill()\n    show_len()\n",
        ),
    ])
    .expect("native build should succeed");
    assert_eq!(out, "1");
}

#[test]
fn wildcard_imported_private_dict_index_write_without_prior_reassign() {
    let out = native_run(&[
        (
            "owner.spl",
            "var _tab: Dict<text, i64> = {}\npub fn show_len():\n    print(_tab.len())\n",
        ),
        (
            "filler.spl",
            "use owner.*\npub fn put_only():\n    _tab[\"a\"] = 1\n",
        ),
        (
            "main.spl",
            "use filler.{put_only}\nuse owner.{show_len}\nfn main():\n    put_only()\n    show_len()\n",
        ),
    ])
    .expect("native build should succeed");
    assert_eq!(out, "1");
}

#[test]
fn wildcard_imported_private_global_ignores_unrelated_unimported_collision() {
    let out = native_run(&[
        (
            "owner.spl",
            "var _tab: Dict<text, i64> = {}\npub fn show_len():\n    print(_tab.len())\n",
        ),
        (
            "unrelated.spl",
            "var _tab: Dict<text, i64> = {}\npub fn unrelated_len() -> i64:\n    _tab.len()\n",
        ),
        (
            "filler.spl",
            "use owner.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
        ),
        (
            "main.spl",
            "use filler.{fill}\nuse owner.{show_len}\nuse unrelated.{unrelated_len}\nfn main():\n    fill()\n    show_len()\n    print(unrelated_len())\n",
        ),
    ])
    .expect("native build should succeed despite unrelated _tab");
    assert_eq!(out, "1\n0");
}

#[test]
fn wildcard_imported_private_global_through_export_use_facade() {
    let out = native_run(&[
        (
            "owner.spl",
            "var _tab: Dict<text, i64> = {}\npub fn show_len():\n    print(_tab.len())\n",
        ),
        ("facade.spl", "export use owner.*\n"),
        (
            "filler.spl",
            "use facade.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
        ),
        (
            "main.spl",
            "use filler.{fill}\nuse owner.{show_len}\nfn main():\n    fill()\n    show_len()\n",
        ),
    ])
    .expect("native build through export use facade should succeed");
    assert_eq!(out, "1");
}

#[test]
fn wildcard_imported_private_global_respects_local_and_same_module_shadowing() {
    let out = native_run(&[
        (
            "owner.spl",
            "var _count: i64 = 10\npub fn owner_count() -> i64:\n    _count\n",
        ),
        (
            "local_shadow.spl",
            "use owner.*\npub fn touch_local() -> i64:\n    var _count: i64 = 1\n    _count = 99\n    _count\n",
        ),
        (
            "mod_shadow.spl",
            "use owner.*\nvar _count: i64 = 5\npub fn bump_own() -> i64:\n    _count = _count + 2\n    _count\n",
        ),
        (
            "main.spl",
            "use owner.{owner_count}\nuse local_shadow.{touch_local}\nuse mod_shadow.{bump_own}\nfn main():\n    val a = touch_local()\n    val b = bump_own()\n    val c = owner_count()\n    print(\"{a},{b},{c}\")\n",
        ),
    ])
    .expect("shadowing native build should succeed");
    assert_eq!(out, "99,7,10");
}

#[test]
fn ambiguous_wildcard_private_globals_fail_closed() {
    let err = native_run(&[
        ("left.spl", "var _tab: i64 = 1\npub fn l() -> i64:\n    _tab\n"),
        ("right.spl", "var _tab: i64 = 2\npub fn r() -> i64:\n    _tab\n"),
        (
            "filler.spl",
            "use left.*\nuse right.*\npub fn fill():\n    _tab = 9\n",
        ),
        (
            "main.spl",
            "use filler.{fill}\nuse left.{l}\nuse right.{r}\nfn main():\n    fill()\n    print(l() + r())\n",
        ),
    ])
    .expect_err("ambiguous two-glob write to _tab must fail closed");
    assert!(err.contains("ambiguous private global `_tab`"), "{err}");
}

#[test]
fn immutable_wildcard_private_val_rejects_write() {
    let ok = native_run(&[
        ("owner.spl", "val _CONST: i64 = 42\n"),
        (
            "reader.spl",
            "use owner.*\npub fn read_const() -> i64:\n    _CONST\n",
        ),
        (
            "main.spl",
            "use reader.{read_const}\nfn main():\n    print(read_const())\n",
        ),
    ])
    .expect("reading glob-imported private val should succeed");
    assert_eq!(ok, "42");

    let err = native_run(&[
        ("owner.spl", "val _CONST: i64 = 42\n"),
        (
            "writer.spl",
            "use owner.*\npub fn write_const():\n    _CONST = 99\n",
        ),
        (
            "main.spl",
            "use writer.{write_const}\nfn main():\n    write_const()\n",
        ),
    ])
    .expect_err("writing to glob-imported immutable val _CONST must fail");
    assert!(err.contains("cannot assign to const '_CONST'"), "{err}");
}

fn jit_run_i64(files: Files) -> Result<i64, String> {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    write_files(dir.path(), files);
    let main = dir.path().join("main.spl");
    interpreter::clear_module_cache();
    interpreter::clear_interpreter_state();
    interpreter::set_current_file(Some(main.clone()));
    let ast = module_loader::load_module_with_imports(&main, &mut HashSet::new()).unwrap();
    let hint = simple_compiler::pipeline::native_single_file_project_hint(&main);
    let hir = hir::lower_with_context_lenient_project_hint_and_duplicate_structs(
        &ast,
        &main,
        hint.as_deref(),
        HashMap::new(),
    );
    interpreter::set_current_file(None);
    let mir = mir::lower_to_mir(&hir.map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    let mut jit = JitCompiler::new_static().map_err(|e| format!("{e:?}"))?;
    jit.compile_module(&mir).map_err(|e| format!("{e:?}"))?;
    unsafe { jit.call_i64_void("main").map_err(|e| format!("{e:?}")) }
}

#[test]
fn freestanding_runtime_initialized_val_global_builds_cleanly() {
    let _serial = TEST_LOCK.lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempdir().unwrap();
    let source = dir.path().join("src");
    std::fs::create_dir_all(&source).unwrap();
    write_files(
        &source,
        &[(
            "main.spl",
            "fn make_first() -> i64:\n    41\nval FIRST: i64 = make_first()\nfn spl_start() -> i64:\n    FIRST + 1\n",
        )],
    );
    let archive = dir.path().join("freestanding.a");
    let built = NativeProjectBuilder::new(dir.path().to_path_buf(), archive)
        .config(NativeBuildConfig {
            backend: "cranelift".to_string(),
            target: Some(Target::new(TargetArch::X86_64, TargetOS::None)),
            entry_closure: true,
            emit_archive: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(dir.path().join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .expect("freestanding native archive with runtime-initialized val must build");
    assert_eq!(built.failed, 0, "freestanding units failed: {:?}", built.failures);
}

#[test]
fn selective_import_through_export_use_star_does_not_leak_private_globals() {
    let out = native_run(&[
        (
            "inner.spl",
            "var _tab: i64 = 100\npub fn some_public_fn() -> i64:\n    _tab\n",
        ),
        ("facade.spl", "export use inner.*\n"),
        (
            "main.spl",
            "use facade.{some_public_fn}\nfn main():\n    _tab = 7\n    print(\"local={_tab},inner={some_public_fn()}\")\n",
        ),
    ])
    .expect("selective import through export use * must succeed");
    assert_eq!(out, "local=7,inner=100");

    let out2 = native_run(&[
        (
            "inner.spl",
            "var _tab: i64 = 100\npub fn some_public_fn() -> i64:\n    _tab\n",
        ),
        ("facade.spl", "export use inner.*\n"),
        (
            "other.spl",
            "var _tab: i64 = 200\npub fn other_fn() -> i64:\n    _tab\n",
        ),
        (
            "main.spl",
            "use facade.{some_public_fn}\nuse other.{other_fn}\nfn main():\n    _tab = 7\n    print(\"local={_tab},inner={some_public_fn()},other={other_fn()}\")\n",
        ),
    ])
    .expect("selective facade import plus unrelated _tab must have zero false ambiguity");
    assert_eq!(out2, "local=7,inner=100,other=200");
}

#[test]
fn local_var_global_shadowing_imported_val_succeeds_in_native_and_jit() {
    let files: Files = &[
        (
            "mod_a.spl",
            "val SHARED_X: i64 = 1\npub fn mod_a_val() -> i64:\n    SHARED_X\n",
        ),
        (
            "main.spl",
            "use mod_a.*\nvar SHARED_X: i64 = 2\nfn main():\n    SHARED_X = 3\n    print(\"{SHARED_X},{mod_a_val()}\")\n",
        ),
    ];
    let native_out = native_run(files).expect("native build with local var shadowing imported val must succeed");
    assert_eq!(native_out, "3,1");

    let jit_files: Files = &[
        (
            "mod_a.spl",
            "val SHARED_X: i64 = 1\npub fn mod_a_val() -> i64:\n    SHARED_X\n",
        ),
        (
            "main.spl",
            "use mod_a.*\nvar SHARED_X: i64 = 2\nfn main() -> i64:\n    SHARED_X = 3\n    SHARED_X * 10 + mod_a_val()\n",
        ),
    ];
    let jit_val = jit_run_i64(jit_files).expect("flattened JIT with local var shadowing imported val must succeed");
    assert_eq!(jit_val, 31);
}

#[test]
fn private_struct_in_wildcard_import_does_not_hijack_public_method_dispatch() {
    let out = native_run(&[
        (
            "mod_a.spl",
            "struct _Hidden:\n    x: i64\nimpl _Hidden:\n    fn tag() -> i64:\n        999\npub struct RealBox:\n    x: i64\nimpl RealBox:\n    fn tag() -> i64:\n        42\npub fn make_box() -> RealBox:\n    RealBox(x: 1)\n",
        ),
        (
            "main.spl",
            "use mod_a.*\nfn call_tag(obj) -> i64:\n    obj.tag()\nfn main():\n    val b = make_box()\n    print(call_tag(b))\n",
        ),
    ])
    .expect("private struct in wildcard import must not hijack public method dispatch");
    assert_eq!(out, "42");
}
