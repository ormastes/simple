#![cfg(target_os = "linux")]
//! A nested `fn` with a parameter default, used as a function value. Native code
//! cannot fill the default there: the default mode runs the program on the
//! interpreter, and the strict JIT refuses it.
//! doc/08_tracking/bug/nested_fn_default_as_value_wrong_in_jit_2026-12-31.md

use assert_cmd::Command;
use std::path::PathBuf;

fn run(program: &str, strict_jit: bool) -> (Option<i32>, String, String) {
    let dir = tempfile::tempdir().expect("tempdir");
    let source = dir.path().join("main.spl");
    std::fs::write(&source, program).expect("write source");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let mut cmd = Command::new(assert_cmd::cargo::cargo_bin!("simple"));
    for (name, _) in std::env::vars().filter(|(name, _)| name.starts_with("SIMPLE_JIT")) {
        cmd.env_remove(name);
    }
    cmd.current_dir(root.parent().unwrap().parent().unwrap())
        .env_remove("SIMPLE_EXECUTION_MODE")
        .env("SIMPLE_JIT_SCRIPT_ENTRY", "1")
        .arg(&source);
    if strict_jit {
        cmd.env("SIMPLE_EXECUTION_MODE", "jit")
            .env("SIMPLE_JIT_STRICT", "1")
            .env("SIMPLE_JIT_STRICT_ALL", "1");
    }
    let out = cmd.output().expect("run simple");
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    (out.status.code(), text(&out.stdout), text(&out.stderr))
}

#[test]
fn a_nested_fn_with_a_default_is_not_a_native_function_value() {
    let one = "    fn f(x: i64 = 10) -> i64: x * 3\n";
    let main = "fn main() -> i64:\n";
    for (program, expected) in [
        (format!("fn mk() -> fn() -> i64:\n{one}    f\n{main}    val h = mk()\n    print h()\n    0\n"), "30\n"),
        (
            format!(
                "fn mk() -> fn(i64) -> i64:\n    fn f(x: i64, y: i64 = 10) -> i64: x * 3 + y\n    f\n\
                 {main}    val h = mk()\n    print h(1)\n    0\n"
            ),
            "13\n",
        ),
        (
            format!("class S:\n    h: fn() -> i64\n{main}{one}    val s = S(h: f)\n    val h = s.h\n    print h()\n    0\n"),
            "30\n",
        ),
        (
            format!("{main}{one}    val l: [fn() -> i64] = [f]\n    val h = l[0]\n    print h()\n    0\n"),
            "30\n",
        ),
    ] {
        let (code, stdout, stderr) = run(&program, false);
        assert!(code == Some(0) && stdout == expected, "{program}\n{code:?} {stdout:?} {stderr}");
        let (code, stdout, stderr) = run(&program, true);
        assert!(
            code != Some(0) && code.is_some() && stdout.is_empty() && stderr.contains("with a parameter default is used as a value"),
            "{program}\n{code:?} {stdout:?} {stderr}"
        );
    }
}

#[test]
fn a_direct_call_still_fills_the_default_in_the_jit() {
    let program = "fn main() -> i64:\n    fn f(x: i64, y: i64 = 10) -> i64: x * 3 + y\n    print f(1)\n    print f(1, 2)\n    \
                   val c = \\: f(5)\n    print c()\n    0\n";
    let (code, stdout, stderr) = run(program, true);
    assert!(code == Some(0) && stdout == "13\n5\n25\n", "{code:?} {stdout:?} {stderr}");
}
