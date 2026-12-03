#![cfg(target_os = "linux")]
//! JIT vs interpreter parity on runtime ERROR paths.
//!
//! A failing program must stop the same way on both engines: the same exit
//! code, the same error text on stderr, and no output after the failing
//! statement. The Cranelift JIT used to print a value and exit 0 (out-of-bounds
//! read, division by a zero global, `opt!` on None), die on SIGILL (division
//! by a zero local) or abort with 134 (assert, panic).
//! Bug: doc/08_tracking/bug/jit_error_paths_diverge_from_interpreter_2026-12-03.md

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

fn run(mode: &str, name: &str, program: &str) -> Run {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join(name);
    fs::write(&source, program).expect("write source");
    let mut cmd = Command::new(assert_cmd::cargo::cargo_bin!("simple"));
    cmd.current_dir(project_root())
        .env("SIMPLE_EXECUTION_MODE", mode)
        .env("SIMPLE_JIT_SCRIPT_ENTRY", "1")
        .arg(&source);
    if mode == "jit" {
        // A JIT compile error must fail the run instead of silently handing
        // the module to the interpreter, which would make parity vacuous.
        cmd.env("SIMPLE_JIT_STRICT", "1").env("SIMPLE_JIT_STRICT_ALL", "1");
    }
    let output = cmd.output().expect("run simple");
    Run {
        code: output.status.code(),
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn assert_ran_on_jit(name: &str, jit: &Run) {
    assert!(
        !jit.stderr.contains("[jit-fallback]") && !jit.stderr.contains("SIMPLE_JIT_STRICT:"),
        "{name}: the JIT run was demoted, parity would be vacuous: {}",
        jit.stderr
    );
}

/// Both engines print `start`, stop at the failing statement with `message`
/// on stderr, and exit 1.
fn assert_error_parity(name: &str, program: &str, message: &str) {
    let interp = run("interpret", name, program);
    assert_eq!(interp.code, Some(1), "{name}: interpreter exit code; stderr: {}", interp.stderr);
    assert_eq!(interp.stdout, "start\n", "{name}: interpreter stdout");
    assert!(
        interp.stderr.contains(message),
        "{name}: interpreter stderr {:?} lacks {message:?}",
        interp.stderr
    );

    let jit = run("jit", name, program);
    assert_ran_on_jit(name, &jit);
    assert_eq!(
        jit.code, interp.code,
        "{name}: JIT exit code must match the interpreter; stdout: {:?} stderr: {:?}",
        jit.stdout, jit.stderr
    );
    assert_eq!(jit.stdout, interp.stdout, "{name}: JIT stdout must match the interpreter");
    assert!(
        jit.stderr.contains(message),
        "{name}: JIT stderr {:?} lacks {message:?}",
        jit.stderr
    );
}

/// Both engines run to the end with the same output: the new checks must not
/// fire on a program that does not fail.
fn assert_success_parity(name: &str, program: &str, expected: &str) {
    let interp = run("interpret", name, program);
    assert_eq!(interp.code, Some(0), "{name}: interpreter exit code; stderr: {}", interp.stderr);
    assert_eq!(interp.stdout, expected, "{name}: interpreter stdout");
    let jit = run("jit", name, program);
    assert_ran_on_jit(name, &jit);
    assert_eq!(jit.code, Some(0), "{name}: JIT exit code; stderr: {}", jit.stderr);
    assert_eq!(jit.stdout, interp.stdout, "{name}: JIT stdout must match the interpreter");
}

#[test]
fn out_of_bounds_array_read_is_an_error() {
    assert_error_parity(
        "oob.spl",
        "fn main():\n    val xs = [1, 2, 3]\n    val k = 7\n    print \"start\"\n    print xs[k]\n    print \"after\"\n",
        "array index out of bounds: index is 7 but length is 3",
    );
}

#[test]
fn out_of_bounds_read_in_a_loop_is_an_error() {
    assert_error_parity(
        "oob_loop.spl",
        "fn sum(xs: [i64], n: i64) -> i64:\n    var s = 0\n    var i = 0\n    while i < n:\n        s = s + xs[i]\n        i = i + 1\n    s\nfn main():\n    val xs = [1, 2, 3]\n    print \"start\"\n    print sum(xs, 4)\n    print \"after\"\n",
        "array index out of bounds: index is 3 but length is 3",
    );
}

#[test]
fn in_bounds_and_negative_reads_still_work() {
    assert_success_parity(
        "index_ok.spl",
        "fn main():\n    val xs = [1, 2, 3]\n    val k = 2\n    val n = 0 - 1\n    print xs[0]\n    print xs[k]\n    print xs[n]\n    val d = {\"a\": 1}\n    print d[\"zz\"]\n",
        "1\n3\n3\nnil\n",
    );
}

#[test]
fn division_by_zero_local_is_an_error() {
    assert_error_parity(
        "div_local.spl",
        "fn main():\n    val a = 10\n    val z = a - 10\n    print \"start\"\n    print a / z\n    print \"after\"\n",
        "division by zero",
    );
}

#[test]
fn modulo_by_zero_local_is_an_error() {
    assert_error_parity(
        "mod_local.spl",
        "fn main():\n    val a = 10\n    val z = a - 10\n    print \"start\"\n    print a % z\n    print \"after\"\n",
        "modulo by zero",
    );
}

#[test]
fn division_by_zero_module_global_is_an_error() {
    assert_error_parity(
        "div_global.spl",
        "val a = 10\nval z = a - 10\nfn main():\n    print \"start\"\n    print a / z\n    print \"after\"\n",
        "division by zero",
    );
}

#[test]
fn division_by_zero_mainless_script_is_an_error() {
    assert_error_parity(
        "div_script.spl",
        "val a = 10\nval z = a - 10\nprint \"start\"\nprint a / z\nprint \"after\"\n",
        "division by zero",
    );
}

#[test]
fn division_that_does_not_fail_is_unchanged() {
    // Float division by zero is IEEE, not an error; INT64_MIN / -1 wraps.
    assert_success_parity(
        "div_ok.spl",
        "fn main():\n    val a = 10\n    val b = a - 7\n    val m = 0 - 1\n    print a / b\n    print a % b\n    print a / m\n    val x = 1.0\n    val y = x - 1.0\n    print x / y\n",
        "3\n1\n-10\ninf\n",
    );
}

#[test]
fn force_unwrap_of_none_is_an_error() {
    assert_error_parity(
        "unwrap_none.spl",
        "fn find(n: i64) -> i64?:\n    if n > 0:\n        return Some(n)\n    None\nfn main():\n    val m = find(-1)\n    print \"start\"\n    print m!\n    print \"after\"\n",
        "force unwrap failed: expected Some or Ok",
    );
}

#[test]
fn force_unwrap_of_nil_text_is_an_error() {
    assert_error_parity(
        "unwrap_nil_text.spl",
        "fn name(n: i64) -> text?:\n    if n > 0:\n        return \"x\"\n    nil\nfn main():\n    val m = name(-1)\n    print \"start\"\n    print m!\n    print \"after\"\n",
        "force unwrap failed: expected Some or Ok",
    );
}

#[test]
fn force_unwrap_of_present_values_is_unchanged() {
    assert_success_parity(
        "unwrap_ok.spl",
        "fn find(n: i64) -> i64?:\n    if n > 0:\n        return Some(n)\n    None\nfn name(n: i64) -> text?:\n    if n > 0:\n        return \"x\"\n    nil\nfn main():\n    val m = find(4)\n    print m!\n    print m! + 1\n    val t = name(1)\n    print t!\n",
        "4\n5\nx\n",
    );
}

#[test]
fn failed_assert_exits_one() {
    assert_error_parity(
        "assert.spl",
        "fn main():\n    val x = 3\n    print \"start\"\n    assert x == 4\n    print \"after\"\n",
        "assertion failed",
    );
}

#[test]
fn panic_exits_one_with_its_message() {
    assert_error_parity(
        "panic.spl",
        "fn boom(n: i64) -> i64:\n    if n > 2:\n        panic(\"boom\")\n    n\nfn main():\n    print \"start\"\n    print boom(5)\n    print \"after\"\n",
        "panic: boom",
    );
}
