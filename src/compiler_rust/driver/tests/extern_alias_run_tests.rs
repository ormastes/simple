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
    let mut command = Command::new(seed());
    command
        .arg("run")
        .arg(main)
        .current_dir(main.parent().expect("dir"))
        .env("SIMPLE_RUST_SEED_WARNING", "0")
        .env_remove("SIMPLE_EXECUTION_MODE")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if interpret {
        command.env("SIMPLE_EXECUTION_MODE", "interpret");
    }
    let child = command.spawn().expect("spawn seed");
    let pid = child.id();
    (pid, child.wait_with_output().expect("seed output"))
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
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
            assert!(!stderr.contains("hybrid-interp-splice"), "{tag} {lane}: spliced:\n{stderr}");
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
        assert!(text(&out.stdout).contains("a=42;"), "interpret={interpret}: {}\n{stderr}", text(&out.stdout));
    }
}
