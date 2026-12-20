#![cfg(target_os = "linux")]
//! Tuple/array destructuring with an arity mismatch, through the `simple`
//! binary on both engines.
//!
//! * Arity not statically known (untyped call result, array literal): the
//!   program stops at the destructure with exit 1 and prints nothing after
//!   it — the JIT bounds-checks the element read ("index out of bounds"), the
//!   interpreter fails on the unbound name ("variable `c` not found"). Never
//!   a garbage element.
//! * Arity statically known (tuple type): the JIT run is refused at lowering
//!   with the E1003 type mismatch, not demoted to the interpreter.
//!
//! The in-process E1003 checks and the value cases live in
//! `compiler/tests/destructure_arity_mismatch.rs`.

use assert_cmd::Command;
use std::fs;
use std::path::PathBuf;
use tempfile::tempdir;

struct Run {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn project_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest.parent().unwrap().parent().unwrap().to_path_buf()
}

fn run(mode: &str, program: &str) -> Run {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("main.spl");
    fs::write(&source, program).expect("write source");
    let mut cmd = Command::new(assert_cmd::cargo::cargo_bin!("simple"));
    cmd.current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", mode)
        .env("SIMPLE_JIT_SCRIPT_ENTRY", "1")
        .arg(&source);
    if mode == "jit" {
        cmd.env("SIMPLE_JIT_STRICT", "1").env("SIMPLE_JIT_STRICT_ALL", "1");
    }
    let output = cmd.output().expect("run simple");
    Run {
        code: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

#[test]
fn too_few_values_without_static_arity_stop_both_engines() {
    let cases = [
        "fn mk():\n    (1, 2)\nfn main():\n    val (a, b, c) = mk()\n    print c\n    print \"after\"\n",
        "fn mk():\n    [1, 2]\nfn main():\n    val (a, b, c) = mk()\n    print c\n    print \"after\"\n",
        "fn main():\n    val [a, b, c] = [1, 2]\n    print c\n    print \"after\"\n",
        "fn mk():\n    ((1, 2), 3)\nfn main():\n    val ((x, a, q), b) = mk()\n    print q\n    print \"after\"\n",
    ];
    let mut failures = Vec::new();
    for src in cases {
        let interp = run("interpret", src);
        if interp.code != Some(1) || !interp.stdout.is_empty() || !interp.stderr.contains("not found") {
            failures.push(format!(
                "[interpreter] {src:?}: code {:?} stdout {:?} stderr {:?}",
                interp.code, interp.stdout, interp.stderr
            ));
        }
        let jit = run("jit", src);
        if jit.stderr.contains("[jit-fallback]") || jit.stderr.contains("SIMPLE_JIT_STRICT:") {
            failures.push(format!("[jit] {src:?}: demoted: {}", jit.stderr));
        }
        if jit.code != Some(1) || !jit.stdout.is_empty() || !jit.stderr.contains("index out of bounds") {
            failures.push(format!(
                "[jit] {src:?}: code {:?} stdout {:?} stderr {:?}",
                jit.code, jit.stdout, jit.stderr
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn static_arity_mismatch_is_refused_by_the_jit_with_e1003() {
    let cases = [
        "fn main():\n    val (a, b, c) = (1, 2)\n    print c\n",
        "fn main():\n    val (a, b) = (1, 2, 3)\n    print a + b\n",
        "fn main():\n    val ((x, a, q), b) = ((1, 2), 3)\n    print q\n",
    ];
    let mut failures = Vec::new();
    for src in cases {
        let jit = run("jit", src);
        if jit.code == Some(0) || !jit.stdout.is_empty() || !jit.stderr.contains("error[E1003]") {
            failures.push(format!(
                "[jit] {src:?}: code {:?} stdout {:?} stderr {:?}",
                jit.code, jit.stdout, jit.stderr
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
