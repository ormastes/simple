//! Todo 1138: a body-less `@extern("runtime", "rt_x") fn alias(...)` must call
//! `rt_x` under `simple run` too, in both the Cranelift JIT lane and the
//! tree-walk interpreter lane (`SIMPLE_EXECUTION_MODE=interpret`), with the
//! same rules as the seed native-build (todo 1128): the call binds the target
//! symbol, a bodied local function of the same name wins (glob-import
//! shadowing), and an import rename reaches the target.
//!
//! The tests drive the real `simple` binary. `SIMPLE_EXTERN_ALIAS_TEST_SEED=<path>`
//! points them at another seed binary (used to record the red run).

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn seed() -> PathBuf {
    std::env::var_os("SIMPLE_EXTERN_ALIAS_TEST_SEED")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_BIN_EXE_simple")))
}

fn write_files(tag: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("extern_alias_run_{}_{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    for (name, source) in files {
        std::fs::write(dir.join(name), source).expect("source");
    }
    dir.join("main.spl")
}

/// Runs `main` and returns (child pid, output).
fn run(main: &Path, interpret: bool) -> (u32, Output) {
    run_with_policy(main, interpret, false)
}

fn run_with_policy(main: &Path, interpret: bool, strict: bool) -> (u32, Output) {
    let mut command = Command::new(seed());
    command
        .arg("run")
        .arg(main)
        .current_dir(main.parent().expect("dir"))
        .env("SIMPLE_RUST_SEED_WARNING", "0")
        .env("SIMPLE_ENGINE_RECEIPT", "1")
        .env_remove("SIMPLE_EXECUTION_MODE")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if interpret {
        command.env("SIMPLE_EXECUTION_MODE", "interpret");
    } else if strict {
        command.env("SIMPLE_JIT_STRICT", "1").env("SIMPLE_JIT_STRICT_ALL", "1");
    }
    let child = command.spawn().expect("spawn seed");
    let pid = child.id();
    (pid, child.wait_with_output().expect("seed output"))
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The JIT lane must really run JIT: no splice, no whole-module demotion.
fn assert_pure_jit(tag: &str, stderr: &str) {
    assert!(
        stderr.contains("engine=cranelift-jit") && stderr.contains("demoted=no") && !stderr.contains("[engine-demotion]"),
        "{tag} jit: not a pure JIT run:\n{stderr}"
    );
}

/// Both lanes must print `a=<the seed process's own pid>`.
fn assert_prints_own_pid(tag: &str, files: &[(&str, &str)]) {
    let main = write_files(tag, files);
    for interpret in [false, true] {
        let (pid, out) = run(&main, interpret);
        let lane = if interpret { "interpreter" } else { "jit" };
        let stderr = text(&out.stderr);
        assert!(out.status.success(), "{tag} {lane}: run failed:\n{stderr}");
        if !interpret {
            assert_pure_jit(tag, &stderr);
        }
        let stdout = text(&out.stdout);
        assert!(stdout.contains(&format!("a={pid};")), "{tag} {lane}: want a={pid};, got:\n{stdout}\n{stderr}");
        assert!(!stdout.contains("same=false"), "{tag} {lane}: alias and target disagree:\n{stdout}");
    }
}

#[test]
fn bodyless_extern_alias_calls_target_in_declaring_file() {
    let main = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n\nfn main():\n    val a = my_pid()\n    print \"a={a};\"\n";
    assert_prints_own_pid("single", &[("main.spl", main)]);
}

#[test]
fn bodyless_extern_named_and_keyword_forms_call_target() {
    let main = "@extern(name: \"rt_getpid\")\nfn my_pid() -> i64\n\n@extern(\"runtime\", \"rt_getpid\")\nextern fn my_pid_kw() -> i64\n\nfn main():\n    val a = my_pid()\n    val b = my_pid_kw()\n    print \"a={a}; same={a == b}\"\n";
    assert_prints_own_pid("named_kw", &[("main.spl", main)]);
}

#[test]
fn bodyless_extern_alias_calls_target_across_import_and_rename() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n";
    let main = "use defs.{my_pid}\nuse defs.{my_pid as p}\n\nfn main():\n    val a = my_pid()\n    val b = p()\n    print \"a={a}; same={a == b}\"\n";
    assert_prints_own_pid("import", &[("defs.spl", defs), ("main.spl", main)]);
}

/// A bodied local function shadowing a glob-imported alias keeps its body.
#[test]
fn bodyless_extern_alias_does_not_hijack_shadowing_local_function() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n";
    let main = "use defs.*\n\nfn my_pid() -> i64:\n    42\n\nfn main():\n    val a = my_pid()\n    print \"a={a};\"\n";
    let main_path = write_files("shadow", &[("defs.spl", defs), ("main.spl", main)]);
    for interpret in [false, true] {
        let (_, out) = run(&main_path, interpret);
        let stderr = text(&out.stderr);
        assert!(out.status.success(), "interpret={interpret}: run failed:\n{stderr}");
        if !interpret {
            assert_pure_jit("shadow", &stderr);
        }
        assert!(text(&out.stdout).contains("a=42;"), "interpret={interpret}: {}\n{stderr}", text(&out.stdout));
    }
}

/// Runs `files` in both lanes and requires `want` in stdout.
fn assert_prints(tag: &str, files: &[(&str, &str)], want: &str) {
    let main = write_files(tag, files);
    for interpret in [false, true] {
        let (_, out) = run(&main, interpret);
        let lane = if interpret { "interpreter" } else { "jit" };
        let stderr = text(&out.stderr);
        assert!(out.status.success(), "{tag} {lane}: run failed:\n{stderr}");
        if !interpret {
            assert_pure_jit(tag, &stderr);
        }
        let stdout = text(&out.stdout);
        assert!(stdout.contains(want), "{tag} {lane}: want {want}, got:\n{stdout}\n{stderr}");
    }
}

/// The same private alias name in two modules binds each module's own target.
#[test]
fn same_alias_name_in_two_modules_calls_each_modules_target() {
    let d1 = "@extern(\"runtime\", \"rt_getpid\")\nfn q() -> i64\n\npub fn one() -> i64:\n    q()\n";
    let d2 = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn q() -> i64\n\npub fn two() -> i64:\n    q()\n";
    let main = "use d1.{one}\nuse d2.{two}\n\nfn main():\n    val a = one()\n    val b = two()\n    print \"pid_small={a < 100000000}; micros_big={b > 100000000};\"\n";
    assert_prints(
        "collision",
        &[("d1.spl", d1), ("d2.spl", d2), ("main.spl", main)],
        "pid_small=true; micros_big=true;",
    );
}

/// "A bodied local fn wins" means the CALLER's module: an unrelated module's
/// private bodied fn of the same name must not capture an imported alias.
#[test]
fn unrelated_modules_bodied_fn_does_not_capture_imported_alias() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n";
    let helper = "fn my_pid() -> i64:\n    42\n\npub fn h() -> i64:\n    my_pid()\n";
    let main = "use defs.{my_pid}\nuse helper.{h}\n\nfn main():\n    val a = my_pid()\n    val b = h()\n    print \"alias_is_pid={a != 42}; helper={b};\"\n";
    assert_prints(
        "unrelated_shadow",
        &[("defs.spl", defs), ("helper.spl", helper), ("main.spl", main)],
        "alias_is_pid=true; helper=42;",
    );
}

/// A rename-only import (`use defs.{my_pid as p}`) binds the alias even when
/// an unrelated module has a bodied fn of the alias's own name.
#[test]
fn renamed_alias_import_binds_target_beside_unrelated_bodied_fn() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64\n";
    let helper = "fn my_pid() -> i64:\n    42\n\npub fn h() -> i64:\n    my_pid()\n";
    let main = "use defs.{my_pid as p}\nuse helper.{h}\n\nfn main():\n    val a = p()\n    val b = h()\n    print \"alias_is_pid={a != 42}; helper={b};\"\n";
    assert_prints(
        "rename_unrelated",
        &[("defs.spl", defs), ("helper.spl", helper), ("main.spl", main)],
        "alias_is_pid=true; helper=42;",
    );
}

/// A closure binds the alias of the module that WROTE it, in both
/// directions: d1's closure invoked from d2, and d2's closure invoked from d1.
#[test]
fn closure_binds_alias_of_its_defining_module() {
    let d1 = "@extern(\"runtime\", \"rt_getpid\")\nfn q() -> i64\n\npub fn one() -> i64:\n    q()\n\npub fn mk() -> fn() -> i64:\n    \\: q()\n\npub fn call_it(f: fn() -> i64) -> i64:\n    f()\n";
    let d2 = "use d1.{one, call_it}\n\n@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn q() -> i64\n\npub fn apply(f: fn() -> i64) -> i64:\n    f()\n\npub fn nested() -> i64:\n    val p = one()\n    val m = q()\n    if p < 100000000 and m > 100000000: 1 else: 0\n\npub fn via_d1() -> i64:\n    call_it(\\: q())\n";
    let main = "use d1.{mk}\nuse d2.{apply, nested, via_d1}\n\nfn main():\n    val f = mk()\n    val a = apply(f)\n    val n = nested()\n    val v = via_d1()\n    print \"closure_pid={a < 100000000}; nested_ok={n}; d2_closure_in_d1_micros={v > 100000000};\"\n";
    assert_prints(
        "closure",
        &[("d1.spl", d1), ("d2.spl", d2), ("main.spl", main)],
        "closure_pid=true; nested_ok=1; d2_closure_in_d1_micros=true;",
    );
}

/// A glob-imported pub alias binds beside an unrelated module's private
/// same-named alias of another target.
#[test]
fn glob_imported_alias_binds_beside_unrelated_private_alias() {
    let d1 = "@extern(\"runtime\", \"rt_getpid\")\npub fn q() -> i64\n";
    let d2 = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn q() -> i64\n\npub fn two() -> i64:\n    q()\n";
    let main = "use d1.*\nuse d2.{two}\n\nfn main():\n    val a = q()\n    val b = two()\n    print \"glob_pid={a < 100000000}; two_micros={b > 100000000};\"\n";
    assert_prints(
        "glob",
        &[("d1.spl", d1), ("d2.spl", d2), ("main.spl", main)],
        "glob_pid=true; two_micros=true;",
    );
}

/// A glob import never reaches a PRIVATE alias: with `use d3.*` (pub q) and
/// `use d1.*` (private q of another target), `q` is d3's, and d1's own calls
/// keep d1's target.
#[test]
fn glob_import_skips_private_alias_of_later_glob() {
    let d1 = "@extern(\"runtime\", \"rt_getpid\")\nfn q() -> i64\n\npub fn one() -> i64:\n    q()\n";
    let d3 = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\npub fn q() -> i64\n";
    let main = "use d3.*\nuse d1.*\n\nfn main():\n    val a = q()\n    print \"main_q_is_d3_micros={a > 100000000}; one_pid={one() < 100000000};\"\n";
    assert_prints(
        "privglob",
        &[("d1.spl", d1), ("d3.spl", d3), ("main.spl", main)],
        "main_q_is_d3_micros=true; one_pid=true;",
    );
}

/// A glob import alone does not reach a private alias.
#[test]
fn glob_import_alone_does_not_reach_private_alias() {
    let d1 = "@extern(\"runtime\", \"rt_getpid\")\nfn q() -> i64\n\npub fn one() -> i64:\n    q()\n";
    let main = "use d1.*\n\nfn main():\n    val a = q()\n    print \"private_alias_reached={a > 1};\"\n";
    let main_path = write_files("privonly", &[("d1.spl", d1), ("main.spl", main)]);
    for interpret in [false, true] {
        let (_, out) = run_with_policy(&main_path, interpret, true);
        let stdout = text(&out.stdout);
        let stderr = text(&out.stderr);
        assert!(
            !out.status.success() && !stdout.contains("private_alias_reached=true"),
            "private alias reached through a glob:\n{stdout}\n{stderr}"
        );
        let diagnostic = if interpret {
            "unknown extern function: q"
        } else {
            "extern alias 'q' is outside this module's scope"
        };
        assert!(stderr.contains(diagnostic), "expected {diagnostic}:\n{stderr}");
    }
}

#[test]
fn bodied_runtime_declaration_calls_c_symbol_through_direct_and_renamed_imports() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\npub fn my_pid() -> i64:\n    -1\n";
    let main = "use defs.{my_pid}\nuse defs.{my_pid as p}\n\nfn main():\n    val a = my_pid()\n    val b = p()\n    print \"a={a}; same={a == b}\"\n";
    assert_prints_own_pid("bodied_renamed", &[("defs.spl", defs), ("main.spl", main)]);
}

#[test]
fn missing_bodied_runtime_symbol_fails_by_name() {
    let source = "@extern(\"runtime\", \"rt_missing_1141\")\nfn answer() -> i64:\n    42\n\nfn main():\n    val result = answer()\n    print \"result={result}\"\n";
    let main = write_files("missing_bodied", &[("main.spl", source)]);
    for interpret in [false, true] {
        let (_, out) = run(&main, interpret);
        assert!(!out.status.success(), "ran the Simple body: {}", text(&out.stdout));
        let stderr = text(&out.stderr);
        assert!(stderr.lines().any(|line| line.contains("rt_missing_1141")
            && (line.contains("unknown extern function") || line.contains("backed by no implementation"))),
            "missing runtime diagnostic: {stderr}");
    }
}

#[test]
fn local_function_shadows_glob_imported_bodied_runtime_declaration() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\npub fn my_pid() -> i64:\n    -1\n";
    let main = "use defs.*\n\nfn my_pid() -> i64:\n    42\n\nfn main():\n    val a = my_pid()\n    print \"a={a};\"\n";
    assert_prints("bodied_shadow", &[("defs.spl", defs), ("main.spl", main)], "a=42;");
}

#[test]
fn compiled_smf_calls_the_bodied_runtime_target() {
    let source = "@extern(\"runtime\", \"rt_getpid\")\nfn my_pid() -> i64:\n    -1\n\nfn main():\n    if my_pid() > 0:\n        print \"runtime-pid\"\n    else:\n        print \"local-body\"\n";
    let main = write_files("bodied_smf", &[("main.spl", source)]);
    let smf = main.with_extension("smf");
    let compile = Command::new(seed()).arg("compile").arg(&main).arg("-o").arg(&smf)
        .output().expect("compile SMF");
    assert!(compile.status.success(), "{}", text(&compile.stderr));
    let runtime = Command::new(seed()).arg("run").arg(smf).output().expect("run SMF");
    assert!(runtime.status.success(), "{}", text(&runtime.stderr));
    assert!(text(&runtime.stdout).contains("runtime-pid"), "{}", text(&runtime.stdout));
}

#[test]
fn interpreter_orders_arguments_for_a_bodied_runtime_target() {
    let source = "@extern(\"runtime\", \"rt_atomic_int_new\")\nfn mk(initial: i64) -> i64:\n    -1\n\n@extern(\"runtime\", \"rt_atomic_int_fetch_add\")\nfn add(handle: i64, value: i64) -> i64:\n    -2\n\n@extern(\"runtime\", \"rt_atomic_int_load\")\nfn read(handle: i64) -> i64:\n    -3\n\nfn main():\n    val h = mk(40)\n    add(value: 2, handle: h)\n    val result = read(h)\n    print \"value={result}\"\n";
    let main = write_files("bodied_args", &[("main.spl", source)]);
    let (_, run) = run(&main, true);
    assert!(run.status.success(), "{}", text(&run.stderr));
    assert!(text(&run.stdout).contains("value=42"), "{}", text(&run.stdout));
}

#[test]
fn runtime_target_with_a_same_named_simple_function_remains_external() {
    let source = "@extern(\"runtime\", \"rt_getpid\")\nfn actual_pid() -> i64:\n    -1\n\nfn rt_getpid() -> i64:\n    -2\n\nfn main():\n    val c = actual_pid()\n    val local = rt_getpid()\n    print \"runtime={c > 0}; local={local}\"\n";
    assert_prints("target_shadow", &[("main.spl", source)], "runtime=true; local=-2");
}

#[test]
fn absent_bodied_runtime_symbol_does_not_call_a_simple_namesake() {
    let source = r#"@extern("runtime", "rt_missing_1141")
fn missing() -> i64:
    41

fn rt_missing_1141() -> i64:
    42

fn main():
    print missing()
"#;
    let main = write_files("missing_target_shadow", &[("main.spl", source)]);
    for interpret in [false, true] {
        let (_, result) = run(&main, interpret);
        let stderr = text(&result.stderr);
        assert!(!result.status.success(), "interpret={interpret}: {}", text(&result.stdout));
        assert!(stderr.lines().any(|line| line.contains("rt_missing_1141")
            && (line.contains("unknown extern function") || line.contains("backed by no implementation"))),
            "{stderr}");
    }
}

#[test]
fn native_build_separates_runtime_target_from_imported_simple_namesake() {
    assert_native_target_shadow("native_target_shadow", "use defs.{actual_pid, rt_getpid}", "cranelift");
}

#[test]
fn native_build_separates_runtime_target_from_glob_imported_simple_namesake() {
    assert_native_target_shadow("native_glob_target_shadow", "use defs.*", "cranelift");
}

#[cfg(feature = "llvm")]
#[test]
fn llvm_links_imported_simple_namesake_alongside_its_runtime_target() {
    assert_native_target_shadow("llvm_target_shadow", "use defs.{actual_pid, rt_getpid}", "llvm");
    assert_native_target_shadow("llvm_glob_target_shadow", "use defs.*", "llvm");
}

fn assert_native_target_shadow(tag: &str, imports: &str, backend: &str) {
    let defs = r#"@extern("runtime", "rt_getpid")
pub fn actual_pid() -> i64:
    -1

pub fn rt_getpid() -> i64:
    -2
"#;
    let source = r#"use defs.{actual_pid as other_pid}

fn main():
    val a = actual_pid()
    val b = other_pid()
    val local = rt_getpid()
    print "a={a}; same={a == b}; local={local}"
"#;
    let source = format!("{imports}\n{source}");
    let main = write_files(tag, &[("defs.spl", defs), ("main.spl", &source)]);
    let (pid, stdout) = run_native_fixture_with_backend(&main, backend);
    assert!(stdout.contains(&format!("a={pid}; same=true; local=-2")), "{stdout}");
}

#[test]
fn native_bodyless_runtime_twin_preserves_existing_c_binding() {
    let defs = "pub fn rt_getpid() -> i64:\n    -2\n";
    let ffi = "extern fn rt_getpid() -> i64\n\npub fn runtime_pid() -> i64:\n    rt_getpid()\n";
    let source = "use defs.{rt_getpid}\nuse ffi.{runtime_pid}\n\nfn main():\n    val a = runtime_pid()\n    val b = rt_getpid()\n    print \"a={a}; same={a == b}\"\n";
    let main = write_files("native_bodyless_twin", &[("defs.spl", defs), ("ffi.spl", ffi), ("main.spl", source)]);
    let (pid, stdout) = run_native_fixture(&main);
    assert!(stdout.contains(&format!("a={pid}; same=true")), "{stdout}");
}

fn run_native_fixture(main: &Path) -> (u32, String) {
    run_native_fixture_with_backend(main, "cranelift")
}

fn run_native_fixture_with_backend(main: &Path, backend: &str) -> (u32, String) {
    let binary = main.with_file_name("main");
    let build = build_native_fixture(main, backend, false);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let child = Command::new(binary).stdout(Stdio::piped()).spawn().expect("launch executable");
    let pid = child.id();
    let output = child.wait_with_output().expect("native output");
    assert!(output.status.success());
    (pid, text(&output.stdout))
}

fn build_native_fixture(main: &Path, backend: &str, strict: bool) -> Output {
    let dir = main.parent().expect("source root");
    let binary = dir.join("main");
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).expect("repo root");
    let mut command = Command::new(seed());
    command.current_dir(repo).env("SIMPLE_NATIVE_BUILD_RUST", "1")
        .env_remove("SIMPLE_BOOTSTRAP")
        .env_remove("SIMPLE_ALLOW_INTERNAL_STUBS");
    if !strict {
        command.env_remove("SIMPLE_NO_STUB_FALLBACK").env_remove("SIMPLE_STRICT_FABRICATED_STUB_RATCHET");
    } else {
        command.env("SIMPLE_NO_STUB_FALLBACK", "1").env("SIMPLE_STRICT_FABRICATED_STUB_RATCHET", "1");
    }
    command
        .args(["native-build", "--backend", backend, "--runtime-bundle", "core-c-bootstrap", "--threads", "1", "--source"])
        .arg(dir).arg("--cache-dir").arg(dir.join("cache")).args(["--entry-closure", "--entry"]).arg(main).arg("--output").arg(binary)
        .output().expect("build executable")
}

#[test]
fn native_glob_rejects_a_private_runtime_alias() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn module_pid() -> i64\n";
    for (tag, uses, facade) in [
        ("direct_private_glob", "use defs.*", ""),
        ("cached_private_glob", "use facade.{helper}\nuse defs.*", "use defs.*\n\npub fn helper() -> i64:\n    1\n"),
        ("forwarded_private_glob", "use facade.*", "export use defs.{module_pid}\n"),
    ] {
        let source = format!("{uses}\n\nfn main():\n    val a = module_pid()\n    print \"a={{a}};\"\n");
        for backend in ["cranelift", "llvm"] {
            let main = write_files(&format!("native_{tag}_{backend}"), &[
                ("defs.spl", defs), ("facade.spl", facade), ("main.spl", &source),
            ]);
            let build = build_native_fixture(&main, backend, true);
            let stderr = text(&build.stderr);
            assert!(!build.status.success(), "{tag} {backend}: private alias reached the linker");
            assert!(
                stderr.contains("extern alias 'module_pid' is outside this module's scope"),
                "{tag} {backend}: {stderr}"
            );
            assert!(!main.with_file_name("main").exists(), "{tag} {backend}: unexpected executable");
        }
    }
}

#[test]
fn native_glob_uses_the_public_runtime_alias() {
    let hidden = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn module_pid() -> i64\n";
    let exposed = "@extern(\"runtime\", \"rt_getpid\")\npub fn module_pid() -> i64\n";
    let bridge = "use hidden.{module_pid}\n\npub fn helper() -> i64:\n    module_pid()\n";
    let source = r#"use bridge.{helper}
use exposed.*
use hidden.*

fn main():
    val pid = module_pid()
    val clock = helper()
    print "pid={pid}; clock={clock > 100000000};"
"#;
    for backend in ["cranelift", "llvm"] {
        let main = write_files(&format!("native_runtime_globs_{backend}"), &[
            ("hidden.spl", hidden), ("exposed.spl", exposed), ("bridge.spl", bridge), ("main.spl", source),
        ]);
        let (pid, stdout) = run_native_fixture_with_backend(&main, backend);
        assert!(stdout.contains(&format!("pid={pid}; clock=true;")), "{backend}: {stdout}");
    }
}

#[test]
fn native_selective_imports_can_reach_the_private_runtime_alias() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn module_pid() -> i64\n";
    let bridge = "use defs.{module_pid, module_pid as renamed_pid}\n\npub fn helper() -> i64:\n    module_pid()\n";
    let source = r#"use bridge.{helper}
use defs.{module_pid, module_pid as renamed_pid}

fn main():
    val direct = module_pid()
    val renamed = renamed_pid()
    val nested = helper()
    print "pid={direct}; same={direct == renamed and direct == nested};"
"#;
    for backend in ["cranelift", "llvm"] {
        let main = write_files(&format!("native_selected_alias_{backend}"), &[
            ("defs.spl", defs), ("bridge.spl", bridge), ("main.spl", source),
        ]);
        let (pid, stdout) = run_native_fixture_with_backend(&main, backend);
        assert!(stdout.contains(&format!("pid={pid}; same=true;")), "{backend}: {stdout}");
    }
}

#[test]
fn native_selective_reexport_replays_cached_private_metadata() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\nfn module_pid() -> i64\n";
    let facade = "export use defs.{module_pid}\n";
    let first = "use defs.{module_pid}\n\npub fn one() -> i64:\n    module_pid()\n";
    let second = "use facade.{module_pid}\n\npub fn two() -> i64:\n    module_pid()\n";
    let source = r#"use first.{one}
use second.{two}
use facade.{module_pid}

fn main():
    val pid = module_pid()
    print "pid={pid}; same={pid == one() and pid == two()};"
"#;
    for backend in ["cranelift", "llvm"] {
        let main = write_files(&format!("native_recached_alias_{backend}"), &[
            ("defs.spl", defs), ("facade.spl", facade), ("first.spl", first), ("second.spl", second),
            ("main.spl", source),
        ]);
        let (pid, stdout) = run_native_fixture_with_backend(&main, backend);
        assert!(stdout.contains(&format!("pid={pid}; same=true;")), "{backend}: {stdout}");
    }
}

#[test]
fn native_reexport_glob_cannot_rename_a_private_alias_to_a_public_namesake() {
    let defs = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn module_pid() -> i64\n";
    let exposed = "@extern(\"runtime\", \"rt_getpid\")\npub fn module_pid() -> i64\n";
    let inner = "export use defs.{module_pid}\n";
    let source = "use exposed.*\nuse facade.*\n\nfn main():\n    print \"pid={hidden_pid()};\"\n";
    for provider in ["defs", "inner"] {
        let facade = format!("export use {provider}.{{module_pid as hidden_pid}}\n");
        for backend in ["cranelift", "llvm"] {
            let main = write_files(&format!("native_private_rename_{provider}_{backend}"), &[
                ("defs.spl", defs), ("inner.spl", inner), ("facade.spl", &facade),
                ("exposed.spl", exposed), ("main.spl", source),
            ]);
            let build = build_native_fixture(&main, backend, true);
            assert!(!build.status.success(), "{provider} {backend}: private alias reached the linker");
            let stderr = text(&build.stderr);
            assert!(
                stderr.contains("extern alias 'hidden_pid' is outside this module's scope"),
                "{provider} {backend}: {stderr}"
            );
        }
    }
}

#[test]
fn interpreter_only_runtime_target_wins_over_simple_namesake_in_hybrid_jit() {
    let source = r#"@extern("runtime", "rt_ast_registry_count")
fn registry() -> i64:
    -1

fn rt_ast_registry_count() -> i64:
    -2

fn main():
    val count = registry()
    val local = rt_ast_registry_count()
    print "valid={count >= 0}; local={local}"
"#;
    let main = write_files("hybrid_target_shadow", &[("main.spl", source)]);
    for interpret in [false, true] {
        let (_, output) = run(&main, interpret);
        let stderr = text(&output.stderr);
        assert!(output.status.success(), "{stderr}");
        if !interpret {
            assert!(stderr.contains("engine=cranelift-jit"), "{stderr}");
        }
        assert!(text(&output.stdout).contains("valid=true; local=-2"), "{}", text(&output.stdout));
    }
}

#[test]
fn duplicate_bodied_runtime_names_keep_their_declaring_module() {
    let add = r#"@extern("runtime", "rt_atomic_int_fetch_add")
pub fn adjust(handle: i64, delta: i64) -> i64:
    -1
"#;
    let sub = r#"@extern("runtime", "rt_atomic_int_fetch_sub")
pub fn adjust(handle: i64, delta: i64) -> i64:
    -2
"#;
    let body = r#"
@extern("runtime", "rt_atomic_int_new")
fn make(initial: i64) -> i64

@extern("runtime", "rt_atomic_int_load")
fn read(handle: i64) -> i64

fn main():
    val h = make(40)
    adjust(h, 5)
    subtract(h, 3)
    val result = read(h)
    print "result={result}"
"#;
    for (tag, imports) in [
        ("bodied_owners_glob", "use adds.*\nuse subs.{adjust as subtract}"),
        ("bodied_owners_selective", "use adds.{adjust}\nuse subs.{adjust as subtract}"),
    ] {
        let main_src = format!("{imports}\n{body}");
        let files = &[("adds.spl", add), ("subs.spl", sub), ("main.spl", main_src.as_str())];
        assert_prints(tag, files, "result=42");
        let main = write_files(&format!("native_{tag}"), files);
        let (_, stdout) = run_native_fixture(&main);
        assert!(stdout.contains("result=42"), "{tag}: {stdout}");
    }
}

#[test]
fn extern_function_value_keeps_the_target_visible_where_taken() {
    let defs = "@extern(\"runtime\", \"rt_getpid\")\npub fn q() -> i64\n";
    let inv = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\nfn q() -> i64\n\npub fn invoke(f: fn() -> i64) -> i64:\n    f()\n";
    let entry = "use defs.{q}\nuse defs.{q as renamed}\nuse inv.{invoke}\n\nfn main():\n    val pid = invoke(q)\n    val other = invoke(renamed)\n    print \"a={pid}; same={pid == other}\"\n";
    assert_prints_own_pid("bound_value", &[("defs.spl", defs), ("inv.spl", inv), ("main.spl", entry)]);
}

#[test]
fn glob_import_resolves_a_reexported_alias_with_an_unrelated_public_namesake() {
    let pid = "@extern(\"runtime\", \"rt_getpid\")\npub fn q() -> i64\n";
    let time = "@extern(\"runtime\", \"rt_time_now_unix_micros\")\npub fn q() -> i64\n\npub fn now() -> i64:\n    q()\n";
    let entry = "use facade.*\nuse clock.{now}\n\nfn main():\n    val a = q()\n    print \"a={a}; timestamp={now() > a};\"\n";
    assert_prints_own_pid("glob_facade", &[
        ("pid.spl", pid),
        ("clock.spl", time),
        ("facade.spl", "export use pid.*\n"),
        ("main.spl", entry),
    ]);
}

#[test]
fn callable_global_shadows_a_globbed_private_extern_alias() {
    let ext = "@extern(\"runtime\", \"rt_getpid\")\nfn q() -> i64\n";
    let entry = "use defs.*\n\nfn helper() -> i64:\n    42\n\nval q: fn() -> i64 = helper\n\nfn main():\n    val value = q()\n    print \"value={value};\"\n";
    assert_prints("callable_global", &[("defs.spl", ext), ("main.spl", entry)], "value=42;");
}

#[test]
fn typed_extern_function_value_forwards_its_argument() {
    let source = r#"@extern("runtime", "rt_atomic_int_new")
fn make(initial: i64) -> i64
@extern("runtime", "rt_atomic_int_load")
fn read(handle: i64) -> i64

fn invoke(f: fn(i64) -> i64, handle: i64) -> i64:
    f(handle)

fn main():
    val result = invoke(read, make(42))
    print "result={result};"
"#;
    assert_prints("typed_value", &[("main.spl", source)], "result=42;");
}

#[test]
fn strict_jit_still_rejects_a_raw_extern_function_value() {
    let source = r#"extern fn rt_getpid() -> i64

fn invoke(f: fn() -> i64) -> i64:
    f()

fn main():
    val pid = invoke(rt_getpid)
    print "pid={pid};"
"#;
    let main = write_files("raw_extern_value", &[("main.spl", source)]);
    let (_, out) = run_with_policy(&main, false, true);
    let stderr = text(&out.stderr);
    assert!(!out.status.success(), "{stderr}");
    assert!(stderr.contains("no tag-boxed representation for a bare function pointer"), "{stderr}");
}

// The bootstrap driver has a distinct in-process native path. Exercise the
// same fixture pairs as extern_unimplemented_weak_stub_fabrication_spec.spl.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod absent_extern {
    use super::*;

    fn fixture(case: &str, strict: bool) -> (tempfile::TempDir, Output) {
        let source = Path::new(env!("CARGO_MANIFEST_DIR"))
            .ancestors()
            .nth(3)
            .unwrap()
            .join("test/fixtures/extern_unimplemented_weak_stub")
            .join(case)
            .join("main.spl");
        let dir = tempfile::tempdir().unwrap();
        let main = dir.path().join("main.spl");
        std::fs::copy(source, &main).unwrap();
        let build = build_native_fixture(&main, "cranelift", strict);
        (dir, build)
    }

    #[test]
    fn implemented_symbols_return_real_values() {
        for case in ["positive", "at_positive"] {
            for strict in [false, true] {
                let (dir, build) = fixture(case, strict);
                assert!(build.status.success(), "{case} strict={strict}: {}", text(&build.stderr));
                let output = Command::new(dir.path().join("main")).output().unwrap();
                assert!(output.status.success(), "{case} strict={strict}: {:?}", output.status);
                assert_eq!(text(&output.stdout).trim(), "got 4", "{case} strict={strict}");
            }
        }
    }

    #[test]
    fn missing_symbols_fail_at_link_without_an_executable() {
        for (case, missing) in [
            ("negative", "lane_definitely_absent_probe"),
            ("at_negative", "lane_definitely_absent_at_probe"),
        ] {
            for strict in [false, true] {
                let (dir, build) = fixture(case, strict);
                let log = format!("{}\n{}", text(&build.stdout), text(&build.stderr));
                assert_eq!(build.status.code(), Some(1), "{case} strict={strict}: {log}");
                let diagnosed = log.lines().any(|line| {
                    (line.contains("undefined symbol") || line.contains("undefined reference")
                        || line.contains("internal Simple symbol(s) have no implementation and would be fabricated as weak stubs"))
                        && line.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').any(|token| token == missing)
                });
                assert!(diagnosed, "{case} strict={strict}: {log}");
                assert!(!dir.path().join("main").exists(), "{case} strict={strict}: published a stub");
            }
        }
    }
}
