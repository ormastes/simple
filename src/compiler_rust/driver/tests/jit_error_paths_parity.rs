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
        "fn find(n: i64) -> i64?:\n    if n > 0:\n        return Some(n)\n    None\nfn name(n: i64) -> text?:\n    if n > 0:\n        return \"x\"\n    nil\nfn half(n: i64) -> f64?:\n    if n > 0:\n        return Some(0.5)\n    None\nfn main():\n    val m = find(4)\n    print m!\n    print m! + 1\n    val t = name(1)\n    print t!\n    val h = half(1)\n    print h!\n    print h! + 1.0\n",
        "4\n5\nx\n0.5\n1.5\n",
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

/// `[f64]` reads go through `rt_typed_f64_at`, a runtime call.
#[test]
fn out_of_bounds_f64_array_read_is_an_error() {
    assert_error_parity(
        "oob_f64.spl",
        "fn main():\n    val xs: [f64] = [1.5, 2.5]\n    val k = 5\n    print \"start\"\n    print xs[k]\n    print \"after\"\n",
        "array index out of bounds: index is 5 but length is 2",
    );
}

#[test]
fn out_of_bounds_text_array_read_is_an_error() {
    assert_error_parity(
        "oob_text.spl",
        "fn main():\n    val xs = [\"a\", \"b\"]\n    val k = 5\n    print \"start\"\n    print xs[k]\n    print \"after\"\n",
        "array index out of bounds: index is 5 but length is 2",
    );
}

#[test]
fn out_of_bounds_byte_array_read_is_an_error() {
    assert_error_parity(
        "oob_u8.spl",
        "fn main():\n    val xs: [u8] = [1u8, 2u8]\n    val k = 5\n    print \"start\"\n    print xs[k]\n    print \"after\"\n",
        "array index out of bounds: index is 5 but length is 2",
    );
}

/// An untyped receiver reads through `rt_index_get`.
#[test]
fn out_of_bounds_read_through_untyped_receiver_is_an_error() {
    assert_error_parity(
        "oob_any.spl",
        "fn pick(data, k: i64):\n    data[k]\nfn main():\n    val xs = [1, 2, 3]\n    print \"start\"\n    print pick(xs, 9)\n    print \"after\"\n",
        "array index out of bounds: index is 9 but length is 3",
    );
}

#[test]
fn out_of_bounds_negative_index_is_an_error() {
    assert_error_parity(
        "oob_neg.spl",
        "fn main():\n    val xs = [1, 2, 3]\n    val k = 0 - 4\n    print \"start\"\n    print xs[k]\n    print \"after\"\n",
        "array index out of bounds: index is -4 but length is 3",
    );
}

#[test]
fn force_unwrap_of_option_none_is_an_error() {
    assert_error_parity(
        "unwrap_opt.spl",
        "fn find(n: i64) -> Option<i64>:\n    if n > 0:\n        return Some(n)\n    None\nfn main():\n    val m = find(-1)\n    print \"start\"\n    print m!\n    print \"after\"\n",
        "force unwrap failed: expected Some or Ok",
    );
}

/// `!` on `Err` used to return the `Err` from the enclosing function like `?`.
#[test]
fn force_unwrap_of_result_err_is_an_error() {
    assert_error_parity(
        "unwrap_err.spl",
        "fn parse(n: i64) -> Result<i64, text>:\n    if n > 0:\n        return Ok(n)\n    Err(\"bad\")\nfn run() -> i64:\n    val v = parse(-1)!\n    v + 1\nfn main():\n    print \"start\"\n    print run()\n    print \"after\"\n",
        "force unwrap failed: expected Some or Ok",
    );
}

/// Used to SEGV on the field read.
#[test]
fn force_unwrap_of_nil_object_is_an_error() {
    assert_error_parity(
        "unwrap_struct.spl",
        "class Box:\n    n: i64\nfn find(n: i64) -> Box?:\n    if n > 0:\n        return Box(n: n)\n    nil\nfn main():\n    val m = find(-1)\n    print \"start\"\n    print m!.n\n    print \"after\"\n",
        "force unwrap failed: expected Some or Ok",
    );
}

/// Every reader and unwrap form above, on values that are present.
#[test]
fn present_values_on_every_checked_path_are_unchanged() {
    assert_success_parity(
        "ok_mix.spl",
        "class Box:\n    n: i64\nfn find(n: i64) -> Box?:\n    if n > 0:\n        return Box(n: n)\n    nil\nfn parse(n: i64) -> Result<i64, text>:\n    if n > 0:\n        return Ok(n)\n    Err(\"bad\")\nfn opt(n: i64) -> Option<i64>:\n    if n > 0:\n        return Some(n)\n    None\nfn pick(data, k: i64):\n    data[k]\nfn main():\n    val xs: [f64] = [1.5, 2.5]\n    val ts = [\"a\", \"b\"]\n    val bs: [u8] = [1u8, 2u8]\n    print xs[1]\n    print ts[1]\n    print bs[1]\n    print pick([1, 2, 3], 2)\n    print find(3)!.n\n    print parse(4)!\n    print opt(5)!\n    var s = 0\n    for x in [1, 2, 3]:\n        s = s + x\n    print s\n    val d = {\"a\": 1}\n    print d[\"a\"]\n",
        "2.5\nb\n2\n3\n3\n4\n5\n6\n1\n",
    );
}

// Boundary cases of the inlined typed word readers (`[i64]`, `[u32]`, `[u64]`),
// whose bounds test and block layout were reshaped for speed: the first index
// past either end, an empty array, a byte-packed `[u8]` reaching the `[i64]`
// reader through an untyped caller, and every slot representation in bounds.
// Bug: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 1)

#[test]
fn typed_i64_read_at_len_is_an_error() {
    assert_error_parity(
        "e_len.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    val xs: [i64] = [10, 20, 30]\n    print \"start\"\n    print at(xs, 3)\n    print \"after\"\n",
        "array index out of bounds: index is 3 but length is 3",
    );
}

#[test]
fn typed_i64_read_below_negative_len_is_an_error() {
    assert_error_parity(
        "e_neg.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    val xs: [i64] = [10, 20, 30]\n    print \"start\"\n    print at(xs, 0 - 4)\n    print \"after\"\n",
        "array index out of bounds: index is -4 but length is 3",
    );
}

#[test]
fn typed_i64_read_of_empty_array_is_an_error() {
    assert_error_parity(
        "e_empty.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    var xs: [i64] = []\n    print \"start\"\n    print at(xs, 0)\n    print \"after\"\n",
        "array index out of bounds: index is 0 but length is 0",
    );
}

#[test]
fn byte_array_through_i64_reader_at_len_is_an_error() {
    assert_error_parity(
        "e_bytes.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    val xs: [u8] = [1u8, 2u8, 3u8]\n    print \"start\"\n    print any_at(xs, 3)\n    print \"after\"\n",
        "array index out of bounds: index is 3 but length is 3",
    );
}

#[test]
fn byte_array_through_i64_reader_below_negative_len_is_an_error() {
    assert_error_parity(
        "e_bytes_neg.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    val xs: [u8] = [1u8, 2u8, 3u8]\n    print \"start\"\n    print any_at(xs, 0 - 4)\n    print \"after\"\n",
        "array index out of bounds: index is -4 but length is 3",
    );
}

#[test]
fn typed_u32_read_at_len_is_an_error() {
    assert_error_parity(
        "e_u32.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn main():\n    val xs: [u32] = [1u32, 2u32]\n    print \"start\"\n    print at32(xs, 2)\n    print \"after\"\n",
        "array index out of bounds: index is 2 but length is 2",
    );
}

#[test]
fn typed_word_reads_in_bounds_are_unchanged() {
    assert_success_parity(
        "ok_edges.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn any_at(data, k: i64) -> i64:\n    at(data, k)\nfn main():\n    val lit: [i64] = [10, 20, 30]\n    var pushed: [i64] = []\n    pushed.push(7)\n    pushed.push(0 - 8)\n    pushed.push(4611686018427387904)\n    pushed.push(0 - 4611686018427387905)\n    val n3 = 0 - 3\n    val n1 = 0 - 1\n    print at(lit, 0)\n    print at(lit, 2)\n    print at(lit, n1)\n    print at(lit, n3)\n    print at(pushed, 0)\n    print at(pushed, 1)\n    print at(pushed, 2)\n    print at(pushed, 3)\n    print at(pushed, n1)\n    val bs: [u8] = [200u8, 2u8, 3u8]\n    print any_at(bs, 0)\n    print any_at(bs, 2)\n    print any_at(bs, n1)\n    val ws: [u32] = [5u32, 4000000000u32]\n    print at32(ws, 1)\n    print at32(ws, n1)\n    val qs: [u64] = [5u64, 9u64]\n    print at64(qs, 1)\n    print at64(qs, 0 - 2)\n",
        "10\n30\n30\n10\n7\n-8\n4611686018427387904\n-4611686018427387905\n-4611686018427387905\n200\n3\n3\n4000000000\n4000000000\n9\n5\n",
    );
}

/// A typed word reader handed a value that is not an array (through an
/// untyped caller) must stop with an error and exit 1 on the JIT, never read
/// the value's words as a length and a data pointer (SIGSEGV). The interpreter
/// reports `cannot index value of type ..`; the JIT reports through its
/// out-of-bounds reporter, so only the exit code and the output are compared.
fn assert_not_an_array_stops(name: &str, program: &str, interpreter_message: Option<&str>) {
    if let Some(message) = interpreter_message {
        let interp = run("interpret", name, program);
        assert_eq!(interp.code, Some(1), "{name}: interpreter exit code; stderr: {}", interp.stderr);
        assert_eq!(interp.stdout, "start\n", "{name}: interpreter stdout");
        assert!(interp.stderr.contains(message), "{name}: interpreter stderr {:?}", interp.stderr);
    }
    let jit = run("jit", name, program);
    assert_ran_on_jit(name, &jit);
    assert_eq!(jit.code, Some(1), "{name}: JIT must exit 1, not crash; stderr: {:?}", jit.stderr);
    assert_eq!(jit.stdout, "start\n", "{name}: JIT stdout");
    assert!(jit.stderr.contains("error: semantic:"), "{name}: JIT stderr {:?}", jit.stderr);
}

#[test]
fn typed_word_readers_stop_on_a_receiver_that_is_not_an_array() {
    // (value, interpreter's type name; None where the interpreter indexes it)
    let values: [(&str, &str, Option<&str>); 6] = [
        ("big_u64", "18446744073709551615u64", Some("u64")),
        ("wide_negative", "0 - 4611686018427387905", Some("i64")),
        ("float", "0 - 2.5", Some("f64")),
        ("text", "\"hello\"", None),
        ("nil", "nil", Some("nil")),
        ("int", "7", Some("i64")),
    ];
    for (label, value, type_name) in values {
        for reader in ["r", "r32", "r64"] {
            let name = format!("not_array_{label}_{reader}.spl");
            let program = format!(
                "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val v = {value}\n    print \"start\"\n    print {reader}(v, 0)\n    print \"after\"\n"
            );
            let message = type_name.map(|t| format!("cannot index value of type {t}"));
            assert_not_an_array_stops(&name, &program, message.as_deref());
        }
    }
}

#[test]
fn typed_u32_read_below_negative_len_is_an_error() {
    assert_error_parity(
        "e_u32_neg.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [u32] = [1u32, 2u32]\n    print \"start\"\n    print at32(xs, 0 - 3)\n    print \"after\"\n",
        "array index out of bounds: index is -3 but length is 2",
    );
}

#[test]
fn typed_u64_read_at_len_is_an_error() {
    assert_error_parity(
        "e_u64.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [u64] = [1u64, 2u64]\n    print \"start\"\n    print at64(xs, 2)\n    print \"after\"\n",
        "array index out of bounds: index is 2 but length is 2",
    );
}

#[test]
fn typed_u64_read_below_negative_len_is_an_error() {
    assert_error_parity(
        "e_u64_neg.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [u64] = [1u64, 2u64]\n    print \"start\"\n    print at64(xs, 0 - 3)\n    print \"after\"\n",
        "array index out of bounds: index is -3 but length is 2",
    );
}

#[test]
fn typed_i64_read_with_unsigned_index_at_len_is_an_error() {
    assert_error_parity(
        "e_uidx.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [i64] = [10, 20, 30]\n    val k: u64 = 3u64\n    print \"start\"\n    print atu(xs, k)\n    print \"after\"\n",
        "array index out of bounds: index is 3 but length is 3",
    );
}

#[test]
fn typed_word_reads_with_unsigned_and_negative_indices_are_unchanged() {
    assert_success_parity(
        "ok_uidx.spl",
        "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn atu(xs: [i64], k: u64) -> i64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [i64] = [10, 20, 30]\n    val k: u64 = 2u64\n    print atu(xs, k)\n    val ws: [u32] = [5u32, 6u32]\n    print at32(ws, 0 - 2)\n    val qs: [u64] = [8u64, 9u64]\n    print at64(qs, 0 - 2)\n    print at64(qs, 1)\n",
        "30\n5\n8\n9\n",
    );
}

/// A native (AOT) build keeps its lane's convention: an out-of-range typed
/// read, or a typed reader handed a value that is not an array, yields 0 and
/// the program runs on. It must not read the value's words as an array
/// header: before the receiver check, the wide-integer, float, nil and text
/// receivers below crashed the native binary.
#[test]
fn native_typed_word_reads_yield_zero_out_of_range_and_on_non_arrays() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_oob.spl");
    fs::write(&source, "fn at(xs: [i64], k: i64) -> i64:\n    xs[k]\nfn at32(xs: [u32], k: i64) -> u32:\n    xs[k]\nfn at64(xs: [u64], k: i64) -> u64:\n    xs[k]\nfn r(data, k: i64) -> i64:\n    at(data, k)\nfn r32(data, k: i64) -> u32:\n    at32(data, k)\nfn r64(data, k: i64) -> u64:\n    at64(data, k)\nfn main():\n    val xs: [i64] = [10, 20, 30]\n    val ws: [u32] = [5u32, 6u32]\n    val qs: [u64] = [8u64, 9u64]\n    print at(xs, 2)\n    print at(xs, 0 - 3)\n    print at32(ws, 1)\n    print at64(qs, 0 - 2)\n    print at(xs, 3)\n    print at(xs, 0 - 4)\n    print at32(ws, 2)\n    print at32(ws, 0 - 3)\n    print at64(qs, 2)\n    print at64(qs, 0 - 3)\n    val big = 18446744073709551615u64\n    val wide = 0 - 4611686018427387905\n    val f = 0 - 2.5\n    print r(big, 0)\n    print r32(wide, 0)\n    print r64(f, 0)\n    print r(nil, 0)\n    print r32(nil, 0)\n    print r64(7, 0)\n    print r32(\"hello\", 0)\n    print \"end\"\n").expect("write source");
    let binary = dir.path().join("native_oob");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit code");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "30\n10\n6\n8\n0\n0\n0\n0\n0\n0\n0\n0\n0\n0\n0\n0\n0\nend\n"
    );
}

/// The array-ness test of an array pattern on an untyped subject
/// (`rt_value_is_array`) links and answers the same in a native build. The
/// subject is an `any` enum payload: a native build refuses a match on an
/// untyped parameter.
#[test]
fn native_array_patterns_on_untyped_subjects_match_arrays_only() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_array_pattern.spl");
    fs::write(&source, "enum W:\n    V(any)\nfn kind(w: W) -> text:\n    match w:\n        case V([]): \"empty\"\n        case V([x, y]): \"arr2\"\n        case _: \"other\"\nfn main():\n    print kind(W.V([]))\n    print kind(W.V([1, 2]))\n    print kind(W.V(\"ab\"))\n    print kind(W.V(\"\"))\n    print kind(W.V((1, 2)))\n    print kind(W.V(5))\n    print kind(W.V(nil))\n").expect("write source");
    let binary = dir.path().join("native_array_pattern");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit code");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "empty\narr2\nother\nother\nother\nother\nother\n"
    );
}

// ---------------------------------------------------------------------------
// Follow-ups: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md
// ---------------------------------------------------------------------------

/// Item 2. `for x in xs` iterates the array as it was at loop entry; a body
/// that shrinks it still sees every element. The JIT walked the live array:
/// sum 6, then (with the bounds check) `array index out of bounds`, exit 1.
#[test]
fn for_loop_over_an_array_its_body_shrinks_sees_the_entry_contents() {
    assert_success_parity(
        "for_pop.spl",
        "fn main():\n    var xs = [1, 2, 3, 4, 5, 6]\n    var s = 0\n    for x in xs:\n        s = s + x\n        xs.pop()\n    print s\n    print xs.len()\n",
        "21\n0\n",
    );
}

/// A body that appends or overwrites a later element does not change what
/// the loop yields (the JIT read the overwritten element: 53).
#[test]
fn for_loop_over_an_array_its_body_grows_or_overwrites_sees_the_entry_contents() {
    assert_success_parity(
        "for_push_over.spl",
        "fn main():\n    var xs = [1, 2, 3]\n    var s = 0\n    for x in xs:\n        s = s + x\n        if xs.len() < 10:\n            xs.push(100)\n    print s\n    print xs.len()\n    var ys = [1, 2, 3]\n    var t = 0\n    for y in ys:\n        t = t + y\n        ys[2] = 50\n    print t\n    print ys[2]\n",
        "6\n6\n6\n50\n",
    );
}

/// The entry contents are kept in the array's own layout: packed bytes,
/// `[f64]`, `[u64]` and text elements.
#[test]
fn for_loop_entry_contents_keep_the_element_layout() {
    assert_success_parity(
        "for_typed.spl",
        "fn main():\n    var bs: [u8] = [1u8, 2u8, 3u8, 4u8]\n    var s = 0\n    for b in bs:\n        s = s + b\n        bs.pop()\n    print s\n    var fs: [f64] = [1.5, 2.5, 3.0]\n    var t = 0.0\n    for f in fs:\n        t = t + f\n        fs.pop()\n    print t\n    var us: [u64] = [10u64, 20u64, 30u64]\n    var u = 0u64\n    for w in us:\n        u = u + w\n        us.pop()\n    print u\n    var ts = [\"a\", \"b\", \"c\"]\n    var cat = \"\"\n    for w in ts:\n        cat = cat + w\n        ts.pop()\n    print cat\n",
        "10\n7.0\n60\nabc\n",
    );
}

/// The iterated place is a field, and the array is handed to a callee that
/// shrinks it.
#[test]
fn for_loop_over_a_field_or_an_array_a_callee_shrinks_sees_the_entry_contents() {
    assert_success_parity(
        "for_field_callee.spl",
        "class Bag:\n    items: [i64]\n    me drain() -> i64:\n        var s = 0\n        for x in self.items:\n            s = s + x\n            self.items.pop()\n        s\nfn shrink(xs: [i64]):\n    xs.pop()\nfn main():\n    val b = Bag(items: [1, 2, 3, 4, 5, 6])\n    print b.drain()\n    print b.items.len()\n    var xs = [1, 2, 3, 4]\n    var s = 0\n    for x in xs:\n        s = s + x\n        shrink(xs)\n    print s\n    print xs.len()\n",
        "21\n0\n10\n0\n",
    );
}

/// Nested loops over the same array, `break`, and `return` out of a loop
/// whose body mutates its array.
#[test]
fn for_loop_entry_contents_hold_across_nesting_break_and_return() {
    assert_success_parity(
        "for_nested_break.spl",
        "fn first_big(xs: [i64]) -> i64:\n    var ys = xs\n    for y in ys:\n        ys.pop()\n        if y > 1:\n            return y\n    0\nfn main():\n    var xs = [1, 2, 3]\n    var s = 0\n    for x in xs:\n        for y in xs:\n            s = s + x * y\n        if xs.len() > 1:\n            xs.pop()\n    print s\n    print xs.len()\n    var zs = [1, 2, 3]\n    var t = 0\n    for z in zs:\n        zs.push(9)\n        if z == 2:\n            break\n        t = t + z\n    print t\n    print zs.len()\n    print first_big([1, 5, 7])\n",
        "15\n1\n1\n5\n5\n",
    );
}

/// A loop whose body does not name its array is unchanged.
#[test]
fn for_loop_over_an_array_its_body_does_not_touch_is_unchanged() {
    assert_success_parity(
        "for_plain.spl",
        "fn total(xs: [i64]) -> i64:\n    var s = 0\n    for x in xs:\n        s = s + x\n    s\nfn main():\n    val xs = [1, 2, 3, 4]\n    print total(xs)\n    var fs: [f64] = [0.5, 0.25]\n    var t = 0.0\n    for f in fs:\n        t = t + f\n    print t\n",
        "10\n0.75\n",
    );
}

/// Item 3. A tuple read past either end is the interpreter's error; the JIT
/// printed `nil` and ran on.
#[test]
fn out_of_bounds_tuple_read_is_an_error() {
    assert_error_parity(
        "oob_tuple.spl",
        "fn main():\n    val t = (1, 2, 3)\n    val k = 7\n    print \"start\"\n    print t[k]\n    print \"after\"\n",
        "tuple index out of bounds: index is 7 but length is 3",
    );
}

#[test]
fn out_of_bounds_negative_tuple_index_is_an_error() {
    assert_error_parity(
        "oob_tuple_neg.spl",
        "fn main():\n    val t = (1, 2, 3)\n    val k = 0 - 5\n    print \"start\"\n    print t[k]\n    print \"after\"\n",
        "tuple index out of bounds: index is -5 but length is 3",
    );
}

/// A negative tuple index in range counts from the end (the JIT gave nil),
/// and a nil element is a value, not an error.
#[test]
fn tuple_reads_in_range_are_values() {
    assert_success_parity(
        "tuple_ok.spl",
        "fn main():\n    val t = (1, 2, 3)\n    val k = 0 - 1\n    val j = 1\n    print t[k]\n    print t[j]\n    val u = (1, nil)\n    print u[j]\n",
        "3\n2\nnil\n",
    );
}

/// Item 4. `rt_bytes_u8_at` and `rt_bytes_u32_le_at` are reached only through
/// an explicit `extern fn` declaration, never through an index expression,
/// and their contract on both engines is 0 for a read outside the array
/// (`interpreter_extern/sffi_array.rs`). The inlined JIT readers keep it.
#[test]
fn extern_byte_readers_answer_zero_out_of_range_on_both_engines() {
    assert_success_parity(
        "bytes_extern.spl",
        "extern fn rt_bytes_u8_at(arr: [u8], idx: i64) -> i64\nextern fn rt_bytes_u32_le_at(arr: [u8], idx: i64) -> i64\nfn main():\n    val bs: [u8] = [1u8, 2u8, 3u8, 4u8, 5u8]\n    val k = 9\n    print rt_bytes_u8_at(bs, 1)\n    print rt_bytes_u8_at(bs, k)\n    print rt_bytes_u32_le_at(bs, 0)\n    print rt_bytes_u32_le_at(bs, 3)\n",
        "2\n0\n67305985\n0\n",
    );
}

/// Item 7. A module with 64 or more functions is translated on parallel
/// workers through a different module type. The JIT lane was recognised by
/// the module's type name, which the workers' type did not match, so their
/// code carried no bounds check: the read printed a value and exited 0.
#[test]
fn out_of_bounds_read_in_a_module_translated_on_workers_is_an_error() {
    let mut program = String::new();
    for i in 0..80 {
        program.push_str(&format!("fn pad{i}(n: i64) -> i64:\n    n + {i}\n"));
    }
    program.push_str("fn pick(xs: [i64], k: i64) -> i64:\n    xs[k]\n");
    program.push_str("fn main():\n    val xs = [1, 2, 3]\n    var t = 0\n");
    for i in 0..80 {
        program.push_str(&format!("    t = t + pad{i}(1)\n"));
    }
    program.push_str("    print \"start\"\n    print pick(xs, 7)\n    print \"after\"\n");
    assert_error_parity(
        "oob_workers.spl",
        &program,
        "array index out of bounds: index is 7 but length is 3",
    );
}

/// `t.get(i)` is not `t[i]`: outside the tuple it answers nil on both
/// engines. It shares the runtime reader `t[i]` uses and must not inherit
/// its error.
#[test]
fn tuple_get_past_the_end_stays_nil_on_both_engines() {
    assert_success_parity(
        "tuple_get.spl",
        "fn main():\n    val t = (1, 2, 3)\n    val k = 9\n    val j = 1\n    val v = t.get(k)\n    if v == nil:\n        print \"none\"\n    print t.get(j)\n",
        "none\n2\n",
    );
}

/// A tuple pattern matches a tuple of its own arity. A pattern longer than
/// the tuple read past its end: nil on the old JIT (so `(x, y, 0)` fell
/// through by luck and `(a, b, c)` was taken with nil bindings), an error
/// once the read is checked. Both engines take the arm of the right arity.
/// Bug: doc/08_tracking/bug/jit_tuple_pattern_no_arity_test_2026-12-03.md
#[test]
fn tuple_pattern_longer_than_a_typed_tuple_falls_through() {
    assert_success_parity(
        "tuple_pattern_typed.spl",
        "fn main():\n    val t = (1, 2)\n    match t:\n        case (x, y, 0): print \"triple\"\n        case (x, y): print \"pair\"\n",
        "pair\n",
    );
}

#[test]
fn tuple_pattern_longer_than_an_untyped_tuple_falls_through() {
    assert_success_parity(
        "tuple_pattern_untyped.spl",
        "fn anyt(n: i64):\n    if n > 0:\n        return (1, 2, 3)\n    (1, 2)\nfn main():\n    val t = anyt(0)\n    match t:\n        case (a, b, c): print \"three\"\n        case (a, b): print \"two\"\n        case _: print \"other\"\n    val u = anyt(1)\n    match u:\n        case (a, b): print \"two\"\n        case (a, b, c): print a + b + c\n        case _: print \"other\"\n",
        "two\n6\n",
    );
}

/// Tuple patterns of the right arity are unchanged: a literal element, a
/// destructuring `val`, a `for` over pairs and over a dict.
#[test]
fn tuple_patterns_of_the_right_arity_are_unchanged() {
    assert_success_parity(
        "tuple_pattern_ok.spl",
        "fn pair(n: i64) -> (i64, i64):\n    (n, n + 1)\nfn main():\n    val t = pair(1)\n    match t:\n        case (1, b): print b\n        case _: print \"other\"\n    val (x, y) = pair(5)\n    print x + y\n    for (i, v) in [(1, 2), (3, 4)]:\n        print i + v\n    val d = {\"a\": 1, \"b\": 2}\n    for (k, v) in d:\n        print k\n",
        "2\n11\n3\n7\na\nb\n",
    );
}

/// A body that hands its array to a function that only reads it, and leaves
/// by `break`, walks the array in place and still sees every element.
#[test]
fn for_loop_whose_body_hands_its_array_to_a_reader_is_unchanged() {
    assert_success_parity(
        "for_reader_callee.spl",
        "fn peek(xs: [i64], i: i64) -> i64:\n    xs[i]\nfn main():\n    val xs = [5, 6, 7, 8]\n    var s = 0\n    for x in xs:\n        s = s + x + peek(xs, 0)\n        if x == 7:\n            break\n    print s\n",
        "33\n",
    );
}

/// A sequence pattern on a subject that is not a sequence fails and falls to
/// the next arm; the arity test must not read a length off a non-heap value
/// (exit 139 on the JIT).
#[test]
fn tuple_pattern_on_a_scalar_subject_falls_through() {
    assert_success_parity(
        "tuple_pattern_scalar.spl",
        "fn pick(t) -> text:\n    match t:\n        case (0, y): \"tuple\"\n        case 5: \"five\"\n        case _: \"other\"\nfn main():\n    val t = 5\n    match t:\n        case (0, y): print \"tuple\"\n        case 5: print \"five\"\n        case _: print \"other\"\n    print pick(5)\n    print pick((0, 1))\n",
        "five\nfive\ntuple\n",
    );
}

#[test]
fn nested_tuple_pattern_on_a_scalar_element_falls_through() {
    assert_success_parity(
        "tuple_pattern_nested.spl",
        "fn main():\n    val t = (1, 2)\n    match t:\n        case ((0, b), c): print \"nested\"\n        case (a, _): print \"wild\"\n",
        "wild\n",
    );
}

#[test]
fn array_pattern_on_a_scalar_subject_falls_through() {
    assert_success_parity(
        "array_pattern_scalar.spl",
        "fn pick(t) -> text:\n    match t:\n        case [a, b]: \"arr\"\n        case 5: \"five\"\n        case _: \"other\"\nfn main():\n    val t = 5\n    match t:\n        case [a, b]: print \"arr\"\n        case 5: print \"five\"\n        case _: print \"other\"\n    print pick(5)\n    print pick([1, 2])\n",
        "five\nfive\narr\n",
    );
}

/// A callee that only reads its parameter can still change a global array by
/// name: the loop over that global keeps its entry contents.
#[test]
fn for_loop_over_a_global_a_reader_callee_shrinks_sees_the_entry_contents() {
    assert_success_parity(
        "for_global_sneaky.spl",
        "var g_arr: [i64] = [1, 2, 3, 4]\nfn sneaky(xs: [i64]) -> i64:\n    g_arr.pop()\n    xs.len()\nfn main():\n    var s = 0\n    for x in g_arr:\n        s = s + x\n        sneaky(g_arr)\n    print s\n",
        "10\n",
    );
}

/// `case []` matches an empty array only: a text, a tuple, a scalar and a
/// non-empty array fall to the later arms.
#[test]
fn empty_array_pattern_matches_only_an_empty_array() {
    assert_success_parity(
        "array_pattern_empty.spl",
        "fn kind(v) -> text:\n    match v:\n        case []: \"empty-list\"\n        case \"ab\": \"text-ab\"\n        case _: \"other\"\nfn main():\n    print kind([])\n    print kind(\"ab\")\n    print kind((1, 2))\n    print kind(5)\n    print kind([1])\n",
        "empty-list\ntext-ab\nother\nother\nother\n",
    );
}

/// An array pattern matches arrays only. A heap value that is not an array
/// (text, dict, tuple, object, enum) falls to the next arm even when its
/// length equals the pattern's.
#[test]
fn array_pattern_on_a_non_array_heap_value_falls_through() {
    assert_success_parity(
        "array_pattern_heap.spl",
        "class P:\n    a: i64\n    b: i64\nenum E:\n    A(i64)\nfn kind(v) -> text:\n    match v:\n        case [x]: \"arr1\"\n        case [x, y]: \"arr2\"\n        case [x, ...]: \"arr-rest\"\n        case _: \"other\"\nfn main():\n    print kind(\"a\")\n    print kind(\"ab\")\n    print kind(\"abc\")\n    print kind({\"a\": 1})\n    print kind({\"a\": 1, \"b\": 2})\n    print kind((1, 2))\n    print kind(P(a: 1, b: 2))\n    print kind(E.A(3))\n    print kind([7])\n    print kind([7, 8])\n    print kind([7, 8, 9])\n    val fs: [f64] = [1.5]\n    print kind(fs)\n",
        "other\nother\nother\nother\nother\nother\nother\nother\narr1\narr2\narr-rest\narr1\n",
    );
}

/// The same for a closure and a `Some`, and `case []` / `case [...]` on an
/// empty text or dict.
#[test]
fn empty_and_rest_array_patterns_on_non_array_heap_values_fall_through() {
    assert_success_parity(
        "array_pattern_heap_empty.spl",
        "fn kind(v) -> text:\n    match v:\n        case [x]: \"arr1\"\n        case [x, y]: \"arr2\"\n        case _: \"other\"\nfn empty(v) -> text:\n    match v:\n        case []: \"empty\"\n        case [...]: \"any-arr\"\n        case _: \"other\"\nfn main():\n    print kind(\\k: k + 1)\n    print kind(Some(1))\n    print empty(\"\")\n    print empty({})\n    print empty(\"ab\")\n    print empty(Some(1))\n    print empty([])\n    print empty([1])\n",
        "other\nother\nother\nother\nother\nother\nempty\nany-arr\n",
    );
}

/// A subject declared `text` never matches a tuple or array pattern: the arm
/// is decided at compile time, and the text literal arm is reached.
#[test]
fn sequence_patterns_on_a_text_subject_fall_through() {
    assert_success_parity(
        "sequence_pattern_text.spl",
        "fn tt(t: text) -> text:\n    match t:\n        case (x, y): \"tup2\"\n        case [x, y]: \"arr2\"\n        case []: \"empty\"\n        case \"ab\": \"ab\"\n        case _: \"other\"\nfn main():\n    print tt(\"ab\")\n    print tt(\"\")\n    print tt(\"xy\")\n",
        "ab\nother\nother\n",
    );
}

/// A nil subject of an optional tuple or array type does not match a tuple
/// or array pattern of the declared shape.
#[test]
fn sequence_pattern_on_a_nil_optional_subject_falls_through() {
    assert_success_parity(
        "sequence_pattern_nil_optional.spl",
        "fn pair(n: i64) -> (i64, i64)?:\n    if n > 0:\n        return (n, n + 1)\n    nil\nfn arr(n: i64) -> [i64]?:\n    if n > 0:\n        return [n]\n    nil\nfn show(p: (i64, i64)?) -> text:\n    match p:\n        case (a, b): \"pair\"\n        case _: \"none\"\nfn showa(p: [i64]?) -> text:\n    match p:\n        case []: \"empty\"\n        case [...]: \"any\"\n        case _: \"none\"\nfn main():\n    print show(pair(0))\n    print showa(arr(0))\n    val q = pair(0)\n    match q:\n        case (a, b): print \"pair\"\n        case _: print \"none\"\n",
        "none\nnone\nnone\n",
    );
}

/// A reader callee that is also given an object holding the same array can
/// shrink it through the object: the loop keeps its entry contents.
#[test]
fn for_loop_over_a_local_a_callee_shrinks_through_an_object_sees_the_entry_contents() {
    assert_success_parity(
        "for_object_route.spl",
        "class Holder:\n    items: [i64]\nfn hpop_then_len(ys: [i64], h: Holder) -> i64:\n    h.items.pop()\n    ys.len()\nfn main():\n    var ys = [1, 2, 3, 4, 5, 6]\n    val h = Holder(items: ys)\n    var s = 0\n    for y in ys:\n        s = s + y\n        hpop_then_len(ys, h)\n    print s\n",
        "21\n",
    );
}

/// The same through a closure that captured the array before the loop and
/// is handed to the reader callee.
#[test]
fn for_loop_over_a_local_a_callee_shrinks_through_a_closure_sees_the_entry_contents() {
    assert_success_parity(
        "for_closure_route.spl",
        "fn call_then_len(xs: [i64], f: fn(i64) -> i64) -> i64:\n    f(0)\n    xs.len()\nfn main():\n    var xs = [1, 2, 3, 4, 5, 6]\n    val f = \\k: xs.pop()\n    var s = 0\n    for x in xs:\n        s = s + x\n        call_then_len(xs, f)\n    print s\n",
        "21\n",
    );
}

/// A `for` loop inside a lambda. HIR drops the lambda's locals from the
/// enclosing function's table, and the loop's counter slot was allocated at
/// the table's end, which was the loop variable's (or a lambda parameter's)
/// index: the element overwrote the counter, the loop ran once or skipped
/// elements, and the lambda returned the wrong element. Each lambda sits in a
/// function with few locals of its own; in a larger `main` the indices did
/// not meet and the loop was right by accident.
/// Bug: doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md
#[test]
fn for_loop_in_a_lambda_returns_the_matching_element() {
    assert_success_parity(
        "lambda_for_return.spl",
        "fn closure_over_local():\n    val xs = [1, 2, 3]\n    val f = \\k:\n        for x in xs:\n            if x > k:\n                return x\n        0\n    print f(0)\n    print f(1)\n    print f(2)\n    print f(5)\nfn array_as_parameter():\n    val g = \\ys, k:\n        for y in ys:\n            if y > k:\n                return y\n        0\n    print g([10, 20, 30, 40, 50], 15)\nfn computed_return():\n    val h = \\k:\n        for x in [10, 20, 30]:\n            if x == k:\n                return x * 100\n        0\n    print h(20)\n    print h(30)\nfn summed():\n    val xs = [1, 2, 3, 4]\n    val f = \\k:\n        var s = 0\n        for x in xs:\n            s = s + x * k\n        s\n    print f(1)\n    print f(10)\nfn main():\n    closure_over_local()\n    array_as_parameter()\n    computed_return()\n    summed()\n",
        "1\n2\n3\n0\n20\n2000\n3000\n10\n100\n",
    );
}

/// Item 11. A tuple pattern matches only a tuple, as on the interpreter: a
/// length-2 array (declared `[i64]` or untyped) matched `case (a, b)` through
/// an `rt_array_len_safe` alternative.
#[test]
fn tuple_pattern_matches_only_a_tuple() {
    assert_success_parity(
        "tuple_only.spl",
        "fn kind(v) -> text:\n    match v:\n        case (a, b): \"tup2\"\n        case [a, b]: \"arr2\"\n        case _: \"other\"\nfn tk(xs: [i64]) -> text:\n    match xs:\n        case (a, b): \"tup2\"\n        case [a, b]: \"arr2\"\n        case _: \"other\"\nfn main():\n    val xs: [i64] = [1, 2]\n    print kind(xs)\n    print tk(xs)\n    print kind((1, 2))\n    print kind(\"ab\")\n    print kind([1, 2, 3])\n    print kind((1, 2, 3))\n    for p in {\"a\": 1}:\n        print kind(p)\n    for p in [5, 6].enumerate():\n        print kind(p)\n    if val (e, f) = xs:\n        print \"iflet\"\n    else:\n        print \"iflet-miss\"\n",
        "arr2\narr2\ntup2\nother\nother\nother\ntup2\ntup2\ntup2\niflet-miss\n",
    );
}

/// Item 11, native lane: the C runtime keeps a tuple as an array flagged
/// TUPLE, and its `rt_tuple_len` answers the length of any array, so
/// `V([1, 2])` matched `V((a, b))`.
#[test]
fn native_tuple_pattern_matches_only_a_tuple() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_tuple_pattern.spl");
    fs::write(&source, "enum W:\n    V(any)\nfn kind(w: W) -> text:\n    match w:\n        case V((a, b)): \"tup2\"\n        case V([a, b]): \"arr2\"\n        case _: \"other\"\nfn main():\n    print kind(W.V([1, 2]))\n    print kind(W.V((1, 2)))\n    print kind(W.V(\"ab\"))\n    print kind(W.V(5))\n    print kind(W.V(nil))\n    print kind(W.V((1, 2, 3)))\n").expect("write source");
    let binary = dir.path().join("native_tuple_pattern");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit code");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "arr2\ntup2\nother\nother\nother\nother\n"
    );
}

/// Nested lambdas on a native build (the strict JIT refuses a lambda inside a
/// lambda): an inner lambda reading its own parameter in a `for` loop, one
/// capturing an outer lambda's local, two sibling inner lambdas, a lambda
/// built inside a loop, and an `f64` accumulator. HIR used to truncate the
/// function's local table after each lambda body, so lambda locals shared
/// indices with each other, with the parent's later locals and with the `for`
/// counter (base printed `4 46 7 24` and stopped). Every lambda local now has
/// its own index. The lambdas are bound with a declared `fn(i64) -> ..` type:
/// an untyped call boundary between two lambdas is a separate native defect
/// (follow-ups item 13).
/// Bug: doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md
#[test]
fn native_nested_lambdas_with_for_loops_keep_their_locals_apart() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_nested_lambdas.spl");
    fs::write(&source, "fn own_param():\n    val xs = [1, 2, 3, 4]\n    val outer: fn(i64) -> i64 = \\k:\n        val inner: fn(i64) -> i64 = \\j:\n            var s = 0\n            for x in xs:\n                s = s + j\n            s\n        inner(k)\n    print outer(2)\nfn captures_outer_local():\n    val xs = [1, 2, 3]\n    val outer: fn(i64) -> i64 = \\k:\n        val m = k * 10\n        val inner: fn(i64) -> i64 = \\j:\n            var s = 0\n            for x in xs:\n                s = s + x + m + j\n            s\n        inner(1)\n    print outer(2)\nfn siblings():\n    val xs = [1, 2, 3]\n    val outer: fn(i64) -> i64 = \\k:\n        val a: fn(i64) -> i64 = \\j:\n            var s = 0\n            for x in xs:\n                s = s + x * j\n            s\n        val b: fn(i64) -> i64 = \\j:\n            var t = 0\n            for x in xs:\n                if x > j:\n                    return x\n            t\n        a(k) + b(k)\n    print outer(1)\nfn in_loop():\n    val xs = [1, 2, 3]\n    var total = 0\n    for y in xs:\n        val f: fn(i64) -> i64 = \\j:\n            var s = 0\n            for x in xs:\n                s = s + x * j\n            s\n        total = total + f(y)\n    print total\nfn f64_acc():\n    val xs = [1.0, 2.0, 3.0, 4.0, 5.0]\n    val f: fn(i64) -> f64 = \\k:\n        var s = 0.0\n        for x in xs:\n            s = s + x\n        s\n    print f(0)\nfn main():\n    own_param()\n    captures_outer_local()\n    siblings()\n    in_loop()\n    f64_acc()\n").expect("write source");
    let binary = dir.path().join("native_nested_lambdas");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit code; stderr: {}", String::from_utf8_lossy(&output.stderr));
    assert_eq!(String::from_utf8_lossy(&output.stdout), "8\n69\n8\n36\n15.0\n");
}

/// Item 13: an untyped call between two lambdas boxes the argument exactly once.
#[test]
fn native_untyped_lambda_call_boxes_argument_once() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_untyped_lambdas.spl");
    fs::write(&source, "fn main():\n    val xs = [1, 2, 3, 4]\n    val outer = \\k:\n        val inner = \\j:\n            var s = 0\n            for x in xs:\n                s = s + j\n            s\n        inner(k)\n    print outer(2)\n").expect("write source");
    let binary = dir.path().join("native_untyped_lambdas");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(String::from_utf8_lossy(&output.stdout), "8\n");
}

/// Item 14: the #14055 review's program (`l4_f64`). A float accumulator in a
/// lambda whose parameter is untyped adds through `rt_any_add`; the C runtime's
/// version had no float lane and printed a denormal instead of 15.0 / 7.5.
const ITEM14_PROGRAM: &str = "fn mix():\n    val fs = [1.5, 2.5, 3.5]\n    val f = \\k:\n        var s = 0.0\n        for v in fs:\n            s = s + v * k\n        s\n    val z: i64 = 42\n    val w: text = \"hi\"\n    for q in [1, 2]:\n        print q\n    print f(2.0)\n    print z\n    print w\n    val r = fs.reduce(0.0, \\acc, x: acc + x)\n    print r\nfn main():\n    mix()\n";

#[test]
fn f64_lambda_accumulator_reviewer_program_matches_on_both_engines() {
    assert_success_parity("f64_lambda_acc_l4.spl", ITEM14_PROGRAM, "1\n2\n15.0\n42\nhi\n7.5\n");
}

#[test]
fn native_f64_lambda_accumulator_adds_floats_through_any() {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("native_f64_lambda_acc.spl");
    fs::write(&source, ITEM14_PROGRAM).expect("write source");
    let binary = dir.path().join("native_f64_lambda_acc");
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(project_root())
        .arg("compile")
        .arg(&source)
        .arg("--native")
        .arg("-o")
        .arg(&binary)
        .assert()
        .success();
    let output = Command::new(&binary).output().expect("run native binary");
    assert_eq!(String::from_utf8_lossy(&output.stdout), "1\n2\n15.0\n42\nhi\n7.5\n");
}

/// Item 9: a closure created before the loop that captured and mutates the
/// iterated array, invoked in the body without naming the array (directly,
/// through a helper, or from a stored slot), still yields the entry contents.
#[test]
fn for_loop_over_an_array_mutated_by_closure_without_naming_array_sees_entry_contents() {
    assert_success_parity(
        "for_closure_no_name.spl",
        "fn apply(f: fn() -> i64) -> i64:\n    f()\nclass CbBox:\n    cb: fn() -> i64\nfn run_box(b: CbBox) -> i64:\n    val f = b.cb\n    f()\nfn main():\n    var xs = [1, 2, 3, 4, 5, 6]\n    val f = \\: xs.pop()\n    var s1 = 0\n    for x in xs:\n        s1 = s1 + x\n        f()\n    print s1\n    var ys = [1, 2, 3, 4, 5, 6]\n    val g = \\: ys.pop()\n    var s2 = 0\n    for y in ys:\n        s2 = s2 + y\n        apply(g)\n    print s2\n    var zs = [1, 2, 3, 4, 5, 6]\n    val b = CbBox(cb: \\: zs.pop())\n    var s3 = 0\n    for z in zs:\n        s3 = s3 + z\n        run_box(b)\n    print s3\n",
        "21\n21\n21\n",
    );
}

/// Item 10: `for x in self.items:` with `self.drop_last()` (or an alias /
/// helper taking `self`) walks the entry snapshot on both engines.
#[test]
fn for_loop_over_self_items_mutated_by_method_sees_entry_contents() {
    assert_success_parity(
        "for_self_items_method.spl",
        "class Bag:\n    items: [i64]\n    me drop_last():\n        self.items.pop()\n    fn sum_dropping() -> i64:\n        var s = 0\n        for x in self.items:\n            s = s + x\n            self.drop_last()\n        s\n    fn sum_via_alias() -> i64:\n        val alias = self\n        var s = 0\n        for x in self.items:\n            s = s + x\n            alias.drop_last()\n        s\nfn drop_bag(b: Bag):\n    b.drop_last()\nfn main():\n    val b1 = Bag(items: [1, 2, 3, 4, 5, 6])\n    print b1.sum_dropping()\n    val b2 = Bag(items: [1, 2, 3, 4, 5, 6])\n    print b2.sum_via_alias()\n    val b3 = Bag(items: [1, 2, 3, 4, 5, 6])\n    var s3 = 0\n    for x in b3.items:\n        s3 = s3 + x\n        drop_bag(b3)\n    print s3\n",
        "21\n21\n21\n",
    );
}

/// Item 12: `[u8]` arrays match array patterns (typed and untyped) and
/// array `val [p, q] = bs` destructuring works on both engines.
#[test]
fn u8_array_patterns_and_let_destructuring_match_on_both_engines() {
    assert_success_parity(
        "u8_array_patterns.spl",
        "fn kind(v) -> text:\n    match v:\n        case [x, y]: \"arr2\"\n        case [x, ...]: \"arr-rest\"\n        case _: \"other\"\nfn kind_typed(bs: [u8]) -> text:\n    match bs:\n        case [1, 2]: \"one-two\"\n        case [x, y]: \"arr2\"\n        case _: \"other\"\nfn main():\n    val bs: [u8] = [1, 2]\n    val bs3: [u8] = [4, 5, 6]\n    print kind(bs)\n    print kind(bs3)\n    print kind_typed(bs)\n    print kind_typed([7, 8])\n    val [p, q] = bs\n    print p + q\n",
        "arr2\narr-rest\none-two\narr2\n3\n",
    );
}

/// Item 11 note / Item 12: irrefutable `val (a, b) = arr` and `for (c, d) in [[3, 4]]`
/// bind typed array elements properly on both engines.
#[test]
fn irrefutable_tuple_destructuring_over_arrays_matches_on_both_engines() {
    assert_success_parity(
        "val_tuple_over_arr.spl",
        "fn main():\n    val xs = [3, 4]\n    val (a, b) = xs\n    print a\n    print b\n    val fs = [1.5, 2.5]\n    val (fa, fb) = fs\n    print fa + fb\n    val bs: [u8] = [5, 6]\n    val (ba, bb) = bs\n    print ba + bb\n    for (c, d) in [[3, 4], [7, 8]]:\n        print c + d\n    for [e, f] in [[9, 10]]:\n        print e + f\n",
        "3\n4\n4.0\n11\n7\n15\n19\n",
    );
}

/// Item 15: `if val (a, b) = o` and `match o: case (a, b):` over `(i64, i64)?`
/// (from an optional-return function or explicit `Some(...)`/`None`/`nil`)
/// match and bind identically on both engines.
#[test]
fn if_val_and_match_tuple_on_optional_pair_matches_on_both_engines() {
    assert_success_parity(
        "if_val_optional_pair.spl",
        "fn pair(n: i64) -> (i64, i64)?:\n    if n > 0:\n        return (n, n + 1)\n    nil\nfn arr_opt(n: i64) -> [i64]?:\n    if n > 0:\n        return [n, n + 10]\n    nil\nfn main():\n    val o = pair(3)\n    if val (a, b) = o:\n        print a + b\n    else:\n        print \"miss\"\n    val o_nil = pair(0)\n    if val (a, b) = o_nil:\n        print a + b\n    else:\n        print \"miss\"\n    val o_some: (i64, i64)? = Some((3, 4))\n    if val (a, b) = o_some:\n        print a + b\n    else:\n        print \"miss\"\n    val o_none: (i64, i64)? = None\n    if val (a, b) = o_none:\n        print a + b\n    else:\n        print \"miss\"\n    match o:\n        case (a, b): print a + b\n        case _: print \"miss\"\n    match o_some:\n        case (a, b): print a + b\n        case _: print \"miss\"\n    match o_none:\n        case (a, b): print a + b\n        case _: print \"miss\"\n    if val [x, y] = arr_opt(5):\n        print x + y\n    else:\n        print \"miss\"\n",
        "7\nmiss\n7\nmiss\n7\n7\nmiss\n20\n",
    );
}

/// Item 14 verification pin: `f64` running total in a lambda matches on both
/// the JIT and the interpreter.
#[test]
fn f64_lambda_accumulator_matches_on_both_engines() {
    assert_success_parity(
        "f64_lambda_acc.spl",
        "fn sum_in_fn() -> f64:\n    val xs = [1.0, 2.0, 3.0, 4.0, 5.0]\n    val f = \\k:\n        var s = 0.0\n        for x in xs:\n            s = s + x\n        s\n    f(0)\nfn main():\n    val xs = [1.0, 2.0, 3.0, 4.0, 5.0]\n    val f0 = \\:\n        var s = 0.0\n        for x in xs:\n            s = s + x\n        s\n    val f1 = \\k:\n        var s = 0.0\n        for x in xs:\n            s = s + x\n        s\n    print f0()\n    print f1(0)\n    print sum_in_fn()\n",
        "15.0\n15.0\n15.0\n",
    );
}

/// Owner decision 2026-12-04: text `.to_int()` returns `i64?` (like
/// `parse_int`), `Some(n)` on a valid integer and `None` otherwise, on every
/// engine. Numeric `.to_int()` stays an i64.
#[test]
fn text_to_int_is_option_on_both_engines() {
    assert_success_parity(
        "text_to_int_option.spl",
        "fn main():\n    val a = \"42\".to_int()\n    val b = \"abc\".to_int()\n    val c = \"\".to_int()\n    val d = \"-7\".to_int()\n    val e = \"  9 \".to_int()\n    val f = \"99999999999999999999\".to_int()\n    print \"{a.is_some()} {b.is_none()} {c.is_none()} {d ?? 0} {e ?? 0} {f.is_none()}\"\n    print \"{(\"x\".to_int() ?? 5) + (\"3\".to_int() ?? 5)}\"\n    val g = 2.7\n    print \"{g.to_int()}\"\n",
        "true true true -7 9 true\n8\n2\n",
    );
}

/// Erased (`any`) receivers: text parses to `Some(n)`/`None`, numbers still
/// truncate to an int, identically on the interpreter and the JIT.
#[test]
fn any_receiver_to_int_is_option_for_text_on_both_engines() {
    assert_success_parity(
        "any_to_int_option.spl",
        "fn conv(x: any) -> i64:\n    x.to_int() ?? 7\n\nfn m(x: any) -> text:\n    match x.to_int():\n        case Some(n): \"some {n}\"\n        case None: \"none\"\n\nfn main():\n    print conv(\"12\")\n    print conv(\"x1\")\n    print conv(5.9)\n    print m(\"12\")\n    print m(\"x1\")\n",
        "12\n7\n5\nsome 12\nnone\n",
    );
}

/// A struct local used twice in one array literal is two independent values.
/// The array-literal lowering stored the same pointer twice on JIT/native.
/// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
#[test]
fn array_literal_of_struct_local_twice_holds_two_values() {
    assert_success_parity(
        "array_lit_struct_twice.spl",
        "struct Memo:\n    length: i64\n\nfn pairc(x: Memo) -> [Memo]:\n    [x, x]\n\nfn main():\n    var a = Memo(length: 1)\n    var pc = pairc(a)\n    pc[0].length = 33\n    print \"c1={pc[1].length} a={a.length}\"\n    var lit = [a, a]\n    lit[0].length = 9\n    print \"l1={lit[1].length} a={a.length}\"\n",
        "c1=1 a=1\nl1=1 a=1\n",
    );
}

/// A place mentioned once in an array literal is stored as-is: it aliases the
/// original (the self-hosted compiler promotes `[self.builder]` and expects the
/// real struct block), and a transient promote through the array element must
/// leave the original live. A repeated place is still two values.
/// Bug: doc/08_tracking/bug/stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md
#[test]
fn array_literal_single_place_aliases_and_dup_copies() {
    let name = "array_lit_single_place.spl";
    let jit = run("jit", name, "struct Inner:\n    a: i64\n\nstruct Outer:\n    inner: Inner\n\nfn bump(xs: [Inner]):\n    xs[0].a = 7\n\nfn main():\n    var o = Outer(inner: Inner(a: 1))\n    bump([o.inner])\n    print \"single={o.inner.a}\"\n    var d = [o.inner, o.inner]\n    d[0].a = 99\n    print \"dup={d[1].a} o={o.inner.a}\"\n");
    assert_ran_on_jit(name, &jit);
    assert_eq!(jit.code, Some(0), "{name}: JIT exit code; stderr: {}", jit.stderr);
    // JIT-only: the interpreter still snapshots a single-mention place.
    assert_eq!(jit.stdout, "single=7\ndup=7 o=7\n");
}

/// Negatives: a class element stays shared, scalars are unchanged.
#[test]
fn array_literal_class_stays_shared_and_ints_unchanged() {
    assert_success_parity(
        "array_lit_class_int.spl",
        "class Box:\n    n: i64\n\nfn main():\n    val b = Box(n: 1)\n    val arr = [b, b]\n    arr[0].n = 5\n    print \"class={arr[1].n} b={b.n}\"\n    val i = 4\n    val xs = [i, i]\n    print \"ints={xs[0] + xs[1]}\"\n",
        "class=5 b=5\nints=8\n",
    );
}

/// A fresh `[Memo]` that dies in the caller is freed with its elements; every
/// shape that lets it (or one element) outlive the binding must still read the
/// same values as the interpreter: returned, stored in a field, a global or a
/// collection, an element bound to a local, a class array, a place literal
/// whose source is also bound.
/// Bug: doc/08_tracking/bug/native_array_drop_never_frees_2026-12-05.md
#[test]
fn fresh_struct_array_drop_and_escapes_match_interpreter() {
    let program = "struct Memo:\n    length: i64\n\nclass Node:\n    v: i64\n\nstruct Holder:\n    items: [Memo]\n\nvar KEEP: [Memo] = []\nvar ALL: [[Memo]] = []\n\nfn make(n: i64) -> Memo:\n    Memo(length: n)\n\nfn pairc(x: Memo) -> [Memo]:\n    [x, x]\n\nfn lit2(a: i64) -> [Memo]:\n    [Memo(length: a), make(a + 1)]\n\nfn k_ret(m: Memo) -> [Memo]:\n    val r = pairc(m)\n    r\n\nfn k_field(m: Memo) -> i64:\n    val r = pairc(m)\n    val h = Holder(items: r)\n    h.items[1].length\n\nfn k_elem(n: i64) -> Memo:\n    val r = lit2(n)\n    val e = r[1]\n    e\n\nfn k_place(n: i64) -> i64:\n    val m2 = Memo(length: n)\n    val r = [m2, m2]\n    r[0].length = 100\n    r[0].length + r[1].length + m2.length\n\nfn k_class(n: i64) -> i64:\n    val r = [Node(v: n), Node(v: n + 1)]\n    r[0].v + r[1].v\n\nfn main():\n    var a = Memo(length: 3)\n    var acc = 0\n    var i = 0\n    var stash: [Memo] = []\n    while i < 300:\n        val p = pairc(a)\n        p[0].length = i\n        acc = acc + p[0].length + p[1].length + p.len()\n        val q = lit2(i)\n        acc = acc + q[0].length + q[1].length\n        pairc(a)\n        stash = k_ret(a)\n        KEEP = lit2(i)\n        ALL.push(pairc(a))\n        val e = k_elem(i)\n        acc = acc + e.length + k_field(a) + k_place(i) + k_class(i)\n        val junk = [Memo(length: 9), Memo(length: 8), Memo(length: 7)]\n        acc = acc + stash[0].length + KEEP[1].length + ALL[0][1].length + junk.len()\n        i = i + 1\n    print \"acc={acc} a={a.length} all={ALL.len()}\"\n";
    let interp = run("interpret", "fresh_array_drop.spl", program);
    let jit = run("jit", "fresh_array_drop.spl", program);
    assert_ran_on_jit("fresh_array_drop.spl", &jit);
    assert_eq!(interp.code, Some(0), "interpreter: {}", interp.stderr);
    assert_eq!(jit.code, Some(0), "jit: {}", jit.stderr);
    assert!(interp.stdout.starts_with("acc="), "{}", interp.stdout);
    assert_eq!(jit.stdout, interp.stdout);
}

/// Primitive-element arrays (buffer only) and arrays built by `push` (owned only
/// when every push is a fresh block; a pushed place aliases): released shapes and
/// escapes read the interpreter's values.
/// Bug: doc/08_tracking/bug/native_array_drop_never_frees_2026-12-05.md
#[test]
fn primitive_and_pushed_array_drop_and_escapes_match_interpreter() {
    assert_success_parity(
        "prim_push_array_drop.spl",
        r#"
struct Memo:
    length: i64

var KEEP: [[Memo]] = []
var KEEPI: [[i64]] = []

fn make(n: i64) -> Memo:
    Memo(length: n)

fn ints(n: i64) -> [i64]:
    [n, n + 1, n + 2]

fn built(n: i64) -> [Memo]:
    var r: [Memo] = []
    r.push(make(n))
    r.push(Memo(length: n + 1))
    r

fn place(m: Memo) -> i64:
    var r: [Memo] = []
    r.push(m)
    r.push(m)
    r[0].length + r.len()

fn kept(n: i64) -> [Memo]:
    var r: [Memo] = []
    r.push(make(n))
    r

fn main():
    var acc = 0
    var f = 0.0
    val shared = Memo(length: 5)
    var i = 0
    while i < 50:
        val a = [i, i + 1]
        acc = acc + a[1]
        val b = ints(i)
        acc = acc + b[2] + b.len()
        ints(i)
        val fl = [1.5, 2.5]
        f = f + fl[1]
        for x in b:
            acc = acc + x
        var r: [Memo] = []
        r.push(Memo(length: i))
        r.push(make(i))
        acc = acc + r[1].length + r.len()
        val q = built(i)
        acc = acc + q[1].length
        built(i)
        acc = acc + place(shared)
        KEEP.push(kept(i))
        KEEPI.push(a)
        i = i + 1
    var s = 0
    for k in KEEP:
        s = s + k[0].length
    print "acc={acc} f={f} s={s} n={KEEP.len()} k={KEEPI[3][1]} shared={shared.length}"
"#,
        "acc=9525 f=125.0 s=1225 n=50 k=4 shared=5\n",
    );
}

/// `Option<[S]>` / `Result<[S], E>` of a fresh array literal, dropped after
/// variant tests or as a discarded call: the JIT frees the box (Rust runtime,
/// no interning) and, only for `Some` / `Ok`, the array. `None` / `Err` paths,
/// early returns and bound (kept) payloads read the interpreter's values.
/// Bug: doc/08_tracking/bug/native_array_drop_never_frees_2026-12-05.md
#[test]
fn wrapped_fresh_array_drop_matches_interpreter() {
    assert_success_parity(
        "wrapped_array_drop.spl",
        r#"
struct Memo:
    length: i64

fn make(n: i64) -> Memo:
    Memo(length: n)

fn find(n: i64) -> [Memo]?:
    if n > 0:
        return Some([Memo(length: n), make(n)])
    nil

fn load(n: i64) -> Result<[Memo], text>:
    if n < 0:
        return Err("neg")
    Ok([Memo(length: n), Memo(length: n + 1)])

fn ints(n: i64) -> [i64]?:
    if n > 0:
        return Some([n, n + 1])
    nil

fn t_find(n: i64) -> i64:
    val r = find(n)
    if n > 40:
        return 9
    if r.is_some():
        return 1
    0

fn t_load(n: i64) -> bool:
    val r = load(n)
    if n == 3:
        return r.is_ok()
    r.is_ok()

fn t_ints(n: i64) -> bool:
    val r = ints(n)
    r.is_none()

fn bound(n: i64) -> i64:
    val r = find(n)
    if val Some(a) = r:
        return a[1].length + a.len()
    0

fn main():
    var acc = 0
    var t = 0
    var i = -25
    while i < 50:
        acc = acc + t_find(i) + bound(i)
        if t_load(i):
            t = t + 1
        if t_ints(i):
            t = t + 100
        find(i)
        load(i)
        i = i + 1
    print "acc={acc} t={t}"
"#,
        "acc=1444 t=2650\n",
    );
}

/// A generic `pair<T>` called with a value struct is monomorphized per struct
/// `T`: the two elements are independent values on JIT/native, as in the
/// interpreter. `ident<T>` hands back an independent value, and a generic
/// that mutates a bound copy of its parameter leaves the caller's alone.
/// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
#[test]
fn generic_pair_of_struct_holds_two_values() {
    assert_success_parity(
        "generic_pair_struct.spl",
        "struct Memo:\n    length: i64\n\nfn pair<T>(x: T) -> [T]:\n    [x, x]\n\nfn main():\n    var a = Memo(length: 1)\n    var pr = pair(a)\n    pr[0].length = 33\n    print \"p1={pr[1].length} a={a.length}\"\n",
        "p1=1 a=1\n",
    );
}

#[test]
fn generic_ident_and_mutating_generic_leave_the_caller_alone() {
    assert_success_parity(
        "generic_ident_struct.spl",
        "struct Memo:\n    length: i64\n\nfn ident<T>(x: T) -> T:\n    x\n\nfn bumped<T>(x: T) -> T:\n    var y = x\n    y.length = 9\n    y\n\nfn main():\n    var a = Memo(length: 1)\n    var r = ident(a)\n    r.length = 7\n    print \"a={a.length} r={r.length}\"\n    var b = bumped(a)\n    print \"a={a.length} b={b.length}\"\n",
        "a=1 r=7\na=1 b=9\n",
    );
}

/// Negatives and bounds: a class `T` stays shared, i64 and text are
/// unchanged, and one generic called with two struct types is correct for
/// both (two specializations).
#[test]
fn generic_pair_class_scalar_text_and_two_structs() {
    assert_success_parity(
        "generic_pair_negatives.spl",
        "struct Memo:\n    length: i64\n\nstruct Other:\n    n: i64\n    m: i64\n\nclass Box:\n    n: i64\n\nfn pair<T>(x: T) -> [T]:\n    [x, x]\n\nfn main():\n    val b = Box(n: 1)\n    val pb = pair(b)\n    pb[0].n = 5\n    print \"class={pb[1].n} b={b.n}\"\n    val pi = pair(4)\n    print \"ints={pi[0] + pi[1]}\"\n    val pt = pair(\"hi\")\n    print \"text={pt[0]}{pt[1]}\"\n    var a = Memo(length: 1)\n    var o = Other(n: 2, m: 3)\n    var pa = pair(a)\n    var po = pair(o)\n    pa[0].length = 40\n    po[0].n = 50\n    print \"a={pa[1].length} {a.length} o={po[1].n} {o.n} {po[1].m}\"\n",
        "class=5 b=5\nints=8\ntext=hihi\na=1 1 o=2 2 3\n",
    );
}

/// Duplicating a `T` value held in a local, or one that came out of another
/// generic call, is as independent as duplicating the parameter itself.
#[test]
fn generic_pair_of_bound_and_nested_generic_values_holds_two_values() {
    assert_success_parity(
        "generic_pair_bound_nested.spl",
        "struct Memo:\n    length: i64\n\nfn ident<T>(x: T) -> T:\n    x\n\nfn pair<T>(x: T) -> [T]:\n    [x, x]\n\nfn p2<T>(x: T) -> [T]:\n    val y = x\n    [y, y]\n\nfn p3<T>(x: T) -> [T]:\n    var y: T = x\n    [y, y]\n\nfn main():\n    var a = Memo(length: 1)\n    var r2 = p2(a)\n    r2[0].length = 33\n    print \"p2={r2[1].length} a={a.length}\"\n    var r3 = p3(a)\n    r3[0].length = 34\n    print \"p3={r3[1].length} a={a.length}\"\n    var r4 = pair(ident(a))\n    r4[0].length = 35\n    print \"n1={r4[1].length} a={a.length}\"\n    val b = ident(a)\n    var r5 = pair(b)\n    r5[0].length = 36\n    print \"n2={r5[1].length} b={b.length} a={a.length}\"\n",
        "p2=1 a=1\np3=1 a=1\nn1=1 a=1\nn2=1 b=1 a=1\n",
    );
}

/// The #14275 escape matrix with the generic `pair<T>` in place of `pairc`:
/// every released and escaping shape reads the interpreter's values.
#[test]
fn generic_fresh_struct_array_drop_and_escapes_match_interpreter() {
    let program = "struct Memo:\n    length: i64\n\nclass Node:\n    v: i64\n\nstruct Holder:\n    items: [Memo]\n\nvar KEEP: [Memo] = []\nvar ALL: [[Memo]] = []\n\nfn make(n: i64) -> Memo:\n    Memo(length: n)\n\nfn pairc<T>(x: T) -> [T]:\n    [x, x]\n\nfn lit2(a: i64) -> [Memo]:\n    [Memo(length: a), make(a + 1)]\n\nfn k_ret(m: Memo) -> [Memo]:\n    val r = pairc(m)\n    r\n\nfn k_field(m: Memo) -> i64:\n    val r = pairc(m)\n    val h = Holder(items: r)\n    h.items[1].length\n\nfn k_elem(n: i64) -> Memo:\n    val r = lit2(n)\n    val e = r[1]\n    e\n\nfn k_place(n: i64) -> i64:\n    val m2 = Memo(length: n)\n    val r = [m2, m2]\n    r[0].length = 100\n    r[0].length + r[1].length + m2.length\n\nfn k_class(n: i64) -> i64:\n    val r = [Node(v: n), Node(v: n + 1)]\n    r[0].v + r[1].v\n\nfn main():\n    var a = Memo(length: 3)\n    var acc = 0\n    var i = 0\n    var stash: [Memo] = []\n    while i < 300:\n        val p = pairc(a)\n        p[0].length = i\n        acc = acc + p[0].length + p[1].length + p.len()\n        val q = lit2(i)\n        acc = acc + q[0].length + q[1].length\n        pairc(a)\n        stash = k_ret(a)\n        KEEP = lit2(i)\n        ALL.push(pairc(a))\n        val e = k_elem(i)\n        acc = acc + e.length + k_field(a) + k_place(i) + k_class(i)\n        val junk = [Memo(length: 9), Memo(length: 8), Memo(length: 7)]\n        acc = acc + stash[0].length + KEEP[1].length + ALL[0][1].length + junk.len()\n        i = i + 1\n    print \"acc={acc} a={a.length} all={ALL.len()}\"\n";
    let interp = run("interpret", "generic_fresh_array_drop.spl", program);
    let jit = run("jit", "generic_fresh_array_drop.spl", program);
    assert_ran_on_jit("generic_fresh_array_drop.spl", &jit);
    assert_eq!(interp.code, Some(0), "interpreter: {}", interp.stderr);
    assert_eq!(jit.code, Some(0), "jit: {}", jit.stderr);
    assert_eq!(interp.stdout, "acc=439950 a=3 all=300\n");
    assert_eq!(jit.stdout, interp.stdout);
}

/// An unannotated parameter is an implicit type variable: a value struct
/// passed to it is instantiated like `T`, so the entry copy applies and the
/// callee can neither alias nor mutate the caller's value on JIT/native.
/// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
#[test]
fn unannotated_param_copies_a_value_struct_like_the_interpreter() {
    assert_success_parity(
        "unannotated_struct.spl",
        "struct Memo:\n    length: i64\n\nfn ident_u(x):\n    x\n\nfn set_len_u(x):\n    x.length = 5\n    0\n\nfn main():\n    var a = Memo(length: 1)\n    var u = ident_u(a)\n    u.length = 7\n    print \"u={u.length} a={a.length}\"\n    set_len_u(a)\n    print \"a={a.length}\"\n",
        "u=7 a=1\na=1\n",
    );
}

/// A value struct handed to a closure (an indirect call whose parameter is
/// unannotated) is snapshotted at the call site, as the interpreter does at
/// bind. Class, int and text arguments stay as they were.
#[test]
fn closure_call_copies_a_value_struct_argument() {
    assert_success_parity(
        "lambda_struct.spl",
        "struct Memo:\n    length: i64\n\nclass Box:\n    n: i64\n\nfn main():\n    var b = Memo(length: 1)\n    val f = \\x: x\n    var c = f(b)\n    c.length = 9\n    print \"c={c.length} b={b.length}\"\n    val k = Box(n: 1)\n    val g = \\y: y\n    val kk = g(k)\n    kk.n = 4\n    print \"class={k.n}\"\n    print \"int={f(3) + 1}\"\n",
        "c=9 b=1\nclass=4\nint=4\n",
    );
}

/// Safe code may not hand a value struct to an `any` parameter: the erased
/// slot has no static type to copy by, so JIT/native would alias it. Inside
/// `unsafe` the old aliasing stays.
#[test]
fn value_struct_to_any_param_is_rejected_in_safe_code_only() {
    let safe = "struct Memo:\n    length: i64\n\nfn set_len(x: any):\n    x.length = 5\n\nfn main():\n    var a = Memo(length: 1)\n    set_len(a)\n    print \"a={a.length}\"\n";
    let jit = run("jit", "any_struct_safe.spl", safe);
    assert_ne!(jit.code, Some(0), "safe code must be rejected; stdout: {}", jit.stdout);
    assert!(
        jit.stderr.contains("value struct") && jit.stderr.contains("`any`"),
        "diagnostic missing: {}",
        jit.stderr
    );
    let in_unsafe = "struct Memo:\n    length: i64\n\nfn set_len(x: any):\n    x.length = 5\n\nfn main():\n    var a = Memo(length: 1)\n    unsafe:\n        set_len(a)\n    print \"a={a.length}\"\n";
    let jit = run("jit", "any_struct_unsafe.spl", in_unsafe);
    assert_eq!(jit.code, Some(0), "unsafe keeps the old aliasing: {}", jit.stderr);
    assert_eq!(jit.stdout, "a=5\n");
}

/// A closure that only reads scalars from its parameter lets the call-site
/// snapshot be freed after the call; every closure that returns, stores,
/// captures or passes the parameter (or is itself reassigned or passed) keeps
/// the snapshot, and the caller's value is never aliased either way.
/// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
#[test]
fn closure_snapshot_free_keeps_value_semantics() {
    let prelude = "struct Memo:\n    length: i64\n\nvar STASH: [Memo] = []\n\nfn take(f) -> i64:\n    0\n\n";
    let cases: &[(&str, &str, &str)] = &[
        (
            "closure_free_pos.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x.length\n    var acc = 0\n    var i = 0\n    while i < 5:\n        acc = acc + f(b)\n        i = i + 1\n    b.length = 4\n    print \"acc={acc} b={b.length} f={f(b)}\"\n",
            "acc=15 b=4 f=4\n",
        ),
        (
            "closure_free_returns.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x\n    var c = f(b)\n    c.length = 9\n    print \"c={c.length} b={b.length}\"\n",
            "c=9 b=3\n",
        ),
        (
            "closure_free_stores.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: STASH.push(x)\n    f(b)\n    b.length = 8\n    print \"s={STASH[0].length} b={b.length}\"\n",
            "s=3 b=8\n",
        ),
        (
            "closure_free_captured.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: (\\: x.length)()\n    b.length = 6\n    print \"r={f(b)}\"\n",
            "r=6\n",
        ),
        (
            "closure_free_reassigned.spl",
            "fn main():\n    var b = Memo(length: 3)\n    var f = \\x: x.length\n    f = \\y: y.length + 1\n    print \"r={f(b)} b={b.length}\"\n",
            "r=4 b=3\n",
        ),
        (
            "closure_free_passed.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x.length\n    val g = f\n    print \"r={f(b)} g={g(b)} b={b.length}\"\n",
            "r=3 g=3 b=3\n",
        ),
    ];
    for (name, main, expected) in cases {
        assert_success_parity(name, &format!("{prelude}{main}"), expected);
    }
}

/// A closure that returns its parameter hands the call-site snapshot to the
/// result, which the caller releases (`val` read through scalar chains, or a
/// discarded call); a non-scalar result built only from scalar reads frees the
/// snapshot after the call. Neither may alias the caller's value, and a result
/// that escapes (returned, stored, closure passed on) keeps the snapshot.
/// Bug: doc/08_tracking/bug/generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md
#[test]
fn closure_snapshot_free_result_and_nonscalar_keep_value_semantics() {
    let prelude = "struct Memo:\n    length: i64\n\nvar STASH: [Memo] = []\n\nfn take(f) -> i64:\n    0\n\n";
    let cases: &[(&str, &str, &str)] = &[
        (
            "closure_result_bound.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x\n    var acc = 0\n    var i = 0\n    while i < 5:\n        val c = f(b)\n        acc = acc + c.length\n        b.length = b.length + 1\n        i = i + 1\n    print \"acc={acc} b={b.length}\"\n",
            "acc=25 b=8\n",
        ),
        (
            "closure_result_discarded.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x\n    var i = 0\n    while i < 5:\n        f(b)\n        i = i + 1\n    b.length = 4\n    print \"b={b.length}\"\n",
            "b=4\n",
        ),
        (
            "closure_result_stored.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x\n    val c = f(b)\n    STASH.push(c)\n    b.length = 8\n    print \"s={STASH[0].length} b={b.length}\"\n",
            "s=3 b=8\n",
        ),
        (
            "closure_result_passed_callee.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x\n    take(f)\n    val c = f(b)\n    b.length = 6\n    print \"c={c.length} b={b.length}\"\n",
            "c=3 b=6\n",
        ),
        (
            "closure_nonscalar_result.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: Memo(length: x.length + 1)\n    val c = f(b)\n    b.length = 10\n    print \"c={c.length} b={b.length}\"\n",
            "c=4 b=10\n",
        ),
        (
            "closure_literal_arg_used_after.spl",
            "fn main():\n    var b = Memo(length: 3)\n    val f = \\x: x.length\n    var acc = 0\n    var i = 0\n    while i < 3:\n        acc = acc + f(b)\n        b.length = b.length + 1\n        i = i + 1\n    print \"acc={acc} b={b.length}\"\n",
            "acc=12 b=6\n",
        ),
        (
            "closure_param_entry_copy.spl",
            "fn use_ro(b: Memo) -> i64:\n    val f = \\x: x.length\n    f(b)\n\nfn use_id(b: Memo) -> i64:\n    val f = \\x: x\n    val c = f(b)\n    c.length\n\nfn main():\n    var b = Memo(length: 3)\n    var s = 0\n    var i = 0\n    while i < 3:\n        s = s + use_ro(b) + use_id(b)\n        b.length = b.length + 1\n        i = i + 1\n    print \"s={s} b={b.length}\"\n",
            "s=24 b=6\n",
        ),
    ];
    for (name, main, expected) in cases {
        assert_success_parity(name, &format!("{prelude}{main}"), expected);
    }
}

/// Method-syntax (UFCS) calls to a local free function (`r.is_ok()` on `[Memo]?`,
/// `r.my_check(1)`, forward-declared `r.fwd_count(5)`) inherit the free
/// function's declared return type instead of `ANY`, so Cranelift JIT boxes
/// `bool`/`i64` identically to the interpreter (todo 898 b, #14501 p5).
#[test]
fn ufcs_free_function_return_type_matches_interpreter() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "ufcs_optional_is_ok_p5.spl",
            "struct Memo:\n    length: i64\n\nvar KEEP: [Memo]? = nil\n\nfn find(n: i64) -> [Memo]?:\n    if n > 0:\n        return Some([Memo(length: n), Memo(length: n + 1)])\n    nil\n\nfn is_ok(o: [Memo]?) -> bool:\n    KEEP = o\n    true\n\nfn main():\n    val r = find(3)\n    val a = r.is_ok()\n    val k = KEEP.unwrap()\n    print \"a={a} len={k.len()} first={k[0].length}\"\n",
            "a=true len=2 first=3\n",
        ),
        (
            "ufcs_free_fn_multi_arg_and_forward.spl",
            "struct Memo:\n    length: i64\n\nfn find(n: i64) -> [Memo]?:\n    if n > 0:\n        return Some([Memo(length: n)])\n    nil\n\nfn my_check(o: [Memo]?, k: i64) -> bool:\n    k > 0\n\nfn main():\n    val r = find(3)\n    val b = r.my_check(1)\n    val c = r.fwd_count(5)\n    print \"b={b} c={c}\"\n\nfn fwd_count(o: [Memo]?, k: i64) -> i64:\n    k + 10\n",
            "b=true c=15\n",
        ),
        (
            "ufcs_builtin_result_is_ok_still_wins.spl",
            "fn load(ok: bool) -> Result<i64, text>:\n    if ok:\n        return Ok(7)\n    Err(\"no\")\n\nfn is_ok(x: i64) -> bool:\n    false\n\nfn main():\n    val r = load(true)\n    val e = load(false)\n    print \"r={r.is_ok()} e={e.is_ok()}\"\n",
            "r=true e=false\n",
        ),
    ];
    for (name, program, expected) in cases {
        assert_success_parity(name, program, expected);
    }
}

/// Value-type `struct` parameters passed to lambdas preserve by-value semantics
/// on both interpreter and strict Cranelift JIT: scalar/nested-struct field
/// mutations stay local to the lambda, shared collection fields (`[i64]`) remain
/// visible to the caller, while `class` parameters retain reference semantics
/// (todo 900).
#[test]
fn lambda_value_struct_param_byval_matches_interpreter() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "lambda_byval_mutates_struct_direct_and_indirect.spl",
            "struct Memo:\n    v: i64\n\nfn apply(f: fn(Memo) -> i64, m: Memo) -> i64:\n    f(m)\n\nfn main():\n    var m = Memo(v: 3)\n    val f = \\x:\n        x.v = 9\n        x.v\n    val a = f(m)\n    val g: fn(Memo) -> i64 = \\x:\n        x.v = 11\n        x.v\n    val b = apply(g, m)\n    val c = apply(\\x:\n        x.v = 13\n        x.v\n    , m)\n    print \"a={a} b={b} c={c} m={m.v}\"\n",
            "a=9 b=11 c=13 m=3\n",
        ),
        (
            "lambda_byval_shared_collection_and_obj_field.spl",
            "struct Memo:\n    v: i64\n    items: [i64]\n\nclass Holder:\n    m: Memo\n\nfn main():\n    var m = Memo(v: 3, items: [1, 2])\n    val f = \\x:\n        x.v = 9\n        x.items.push(4)\n        x.v\n    val a = f(m)\n    var h = Holder(m: Memo(v: 5, items: [10]))\n    val g: fn(Memo) -> i64 = \\x:\n        x.v = 99\n        x.items.push(20)\n        x.v\n    val b = g(h.m)\n    print \"a={a} m={m.v}:{m.items.len()} b={b} h={h.m.v}:{h.m.items.len()}\"\n",
            "a=9 m=3:3 b=99 h=5:2\n",
        ),
        (
            "lambda_class_param_retains_reference_semantics.spl",
            "class Box:\n    v: i64\n\nfn main():\n    var b = Box(v: 3)\n    val f: fn(Box) -> i64 = \\x:\n        x.v = 9\n        x.v\n    val r = f(b)\n    print \"r={r} b={b.v}\"\n",
            "r=9 b=9\n",
        ),
        (
            "lambda_typed_readonly_and_identity.spl",
            "struct Memo:\n    v: i64\n\nfn main():\n    var m = Memo(v: 4)\n    val ro: fn(Memo) -> i64 = \\x: x.v + 1\n    val id: fn(Memo) -> Memo = \\x: x\n    val r = ro(m)\n    var c = id(m)\n    c.v = 8\n    print \"r={r} c={c.v} m={m.v}\"\n",
            "r=5 c=8 m=4\n",
        ),
    ];
    for (name, program, expected) in cases {
        assert_success_parity(name, program, expected);
    }
}

/// `r.push(x)` on a builtin array returns the receiver's own buffer. A local
/// bound to that result is a value of its own on the interpreter; the JIT
/// used to alias the two (`let 2:2`, `chain 5:5`, `selffield 44 4`). It now
/// binds a private copy wherever its block-end release frees the copy and
/// the two arrays can be told apart (todo 898 a). Shapes where the JIT still
/// aliases (escaping results, `[text]`, stores into other slots, unbound
/// chains) are todo 1001 and are not asserted here.
#[test]
fn bound_push_result_is_a_private_copy_on_both_engines() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "push_result_let_bound.spl",
            r#"fn main():
    var r: [i64] = []
    var s = r.push(1)
    s.push(2)
    print "let {r.len()}:{s.len()}"
    var q: [i64] = [1]
    var u = q.push(2).push(3)
    u.push(4)
    u.push(5)
    print "chain {q.len()}:{u.len()}"
    val v = r.push(9)
    r.push(10)
    print "val {r.len()}:{v.len()}"
    var m: [[i64]] = [[1], [2]]
    var row = m[0].push(5)
    row.push(6)
    print "index {m[0].len()}:{row.len()}"
    var bytes: [u8] = [1u8]
    var b2 = bytes.push(2u8)
    b2.push(3u8)
    print "bytes {bytes.len()}:{b2.len()}"
main()
"#,
            "let 1:2\nchain 2:5\nval 3:2\nindex 2:3\nbytes 2:3\n",
        ),
        (
            "push_result_field_bound.spl",
            r#"class Box:
    items: [i64]
    me addm(x: i64) -> i64:
        var r = self.items.push(x)
        r.push(x)
        r.len() * 10 + self.items.len()
struct SB:
    items: [i64]
fn main():
    var bx = Box(items: [1, 2])
    print "selffield {bx.addm(6)} {bx.items.len()}"
    var sb = SB(items: [1])
    var t = sb.items.push(2)
    t.push(3)
    print "structfield {sb.items.len()}:{t.len()}"
main()
"#,
            "selffield 43 3\nstructfield 2:3\n",
        ),
        (
            // No copy is made for any of these; the engines agree because the
            // alias is never observed.
            "push_result_uncopied_shapes_agree.spl",
            r#"class Row:
    items: [i64]
fn hp(heap: [i64], value: i64) -> [i64]:
    var result = heap.push(value)
    result
fn fill(n: i64) -> [i64]:
    var e: [i64] = []
    var i = 0
    while i < n:
        e = e.push(i)
        val _ = e.push(i)
        e.push(i)
        e = e.push(i).push(i)
        i = i + 1
    e
fn main():
    val e = fill(4)
    print "self {e.len()} {e[19]}"
    var xs: [Row] = [Row(items: []), Row(items: [])]
    var h: [i64] = []
    var i = 0
    while i < 6:
        xs[i % 2].items = xs[i % 2].items.push(i)
        xs[xs.len() - 1].items = xs[xs.len() - 1].items.push(i).push(i)
        h = hp(h, i)
        i = i + 1
    print "index {xs[0].items.len()} {xs[1].items.len()} heap {h.len()} {h[5]}"
    val ro = h.push(7)
    print "readonly {ro.len()}:{h.len()}"
main()
"#,
            "self 20 3\nindex 3 15 heap 6 5\nreadonly 7:7\n",
        ),
    ];
    for (name, program, expected) in cases {
        assert_success_parity(name, program, expected);
    }
}

#[test]
fn narrow_integer_literal_range_parity_1147() {
    for mode in ["interpret", "jit"] {
        for (name, source) in [
            ("local.spl", "fn main() -> i32:\n    val n: u8 = 300\n    print n\n    0\n"),
            ("call.spl", "fn take(n: u8) -> i64:\n    7\nfn main() -> i32:\n    print take(300)\n    0\n"),
            ("array.spl", "fn main() -> i32:\n    val a: [u8] = [300]\n    print a[0]\n    0\n"),
        ] {
            let outcome = run(mode, name, source);
            assert_eq!(outcome.code, Some(1), "{mode} {name}: {}", outcome.stderr);
            assert!(outcome.stderr.contains("E1003") && outcome.stderr.contains("out of range for"),
                "{mode} {name}: {}", outcome.stderr);
            assert!(outcome.stdout.is_empty(), "{mode} {name} continued after the invalid literal");
        }
    }
    assert_success_parity("bounds.spl",
        "fn take(n: u8) -> i64:\n    n as i64\nfn main() -> i32:\n    print take(255)\n    0\n",
        "255\n");
}

#[test]
fn concrete_callback_results_are_checked_before_interpreting() {
    let named = "fn wrong(x: f64):\n    \"text\"\n\nfn main() -> i64:\n    val g: fn(f64) -> f64 = wrong\n    print(g(3.0))\n    0\n";
    let mixed = "fn apply(g: fn(f64) -> [f64], x: f64) -> f64:\n    g(x)[0]\n\nfn main() -> i64:\n    print(apply(\\x: [x, \"text\"], 2.5))\n    0\n";
    let projected = "fn main() -> i64:\n    val g: fn(f64) -> f64 = \\x: [x, \"bad\"][1]\n    print(g(3.0))\n    0\n";
    for (name, source, detail) in [
        ("projected.spl", projected, "projected from an array with unproven element types"),
        ("named.spl", named, "does not return `f64` on every value path"),
        ("mixed.spl", mixed, "not every element of the returned array fits"),
    ] {
        for mode in ["interpret", "jit"] {
            let result = run(mode, name, source);
            assert_eq!(result.code, Some(1), "{mode} {name}: {}", result.stderr);
            assert!(result.stdout.is_empty(), "{mode} {name}: {}", result.stdout);
            assert!(
                result.stderr.contains("error[E1003]") && result.stderr.contains(detail),
                "{mode} {name}: {}", result.stderr
            );
        }
    }
}

#[test]
fn named_function_with_unconstrained_result_remains_callable() {
    assert_success_parity(
        "unconstrained.spl",
        "fn identity(value):\n    value\n\nfn main() -> i64:\n    val alias = identity\n    print(alias(\"ctx\"))\n    0\n",
        "ctx\n",
    );
}

#[test]
fn callable_result_errors_are_collected_across_functions() {
    let source = "fn wrong(x: f64):\n    \"text\"\n\nfn first():\n    val a: fn(f64) -> f64 = wrong\n\nfn second():\n    val b: fn(f64) -> f64 = wrong\n\nfn main() -> i64:\n    0\n";
    let result = run("jit", "multiple.spl", source);
    assert_eq!(result.code, Some(1), "{}", result.stderr);
    for binding in ["`a` holds a function", "`b` holds a function"] {
        assert!(result.stderr.contains(binding), "{}", result.stderr);
    }
}
