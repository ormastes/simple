//! Integration tests for bug `seed_native_interp_call_switch_returns_nil_2026-12-23`.
//!
//! Verifies that single-file standalone native compilation (`compile_file_to_native_binary`):
//! 1. Refuses functions requiring interpreter fallback by default.
//! 2. Also refuses them under `SIMPLE_BOOTSTRAP=1` (no bootstrap exception).
//! 3. When explicitly forced with `SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1`, the linked
//!    native binary aborts with exit code 70 and a clear diagnostic to stderr instead
//!    of silently returning nil and exiting 0.
//! 4. Still compiles and runs valid single-file native programs under `SIMPLE_BOOTSTRAP=1`
//!    (including pruning unreachable interpreter-only helpers).

use simple_compiler::pipeline::CompilerPipeline;
use std::path::PathBuf;
use std::process::Command;

const REPRO_SOURCE: &str = "\
fn slow(v: i64?) -> text:
    if v.?:
        return \"some\"
    \"none\"

fn main() -> i32:
    val s = slow(1)
    print \"got {s}\"
    0
";

const CLEAN_WITH_DEAD_INTERP_HELPER: &str = "\
fn unused_slow(v: i64?) -> text:
    if v.?:
        return \"some\"
    \"none\"

fn add(a: i64, b: i64) -> i64:
    a + b

fn main() -> i32:
    val n = add(20, 22)
    print \"ok {n}\"
    0
";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn run_case_in_subprocess(case_name: &str, test_fn_name: &str, envs: &[(&str, Option<&str>)]) {
    let exe = std::env::current_exe().expect("current test exe");
    let mut cmd = Command::new(exe);
    cmd.args(["--exact", test_fn_name, "--nocapture"])
        .current_dir(repo_root())
        .env("SIMPLE_TEST_INTERP_CALL_CASE", case_name);
    for (k, v) in envs {
        match v {
            Some(val) => {
                cmd.env(k, val);
            }
            None => {
                cmd.env_remove(k);
            }
        }
    }
    let output = cmd.output().expect("spawn test subprocess");
    assert!(
        output.status.success(),
        "case {case_name} failed with {:?}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn default_native_compile_refuses_interp_fallback_function() {
    if std::env::var("SIMPLE_TEST_INTERP_CALL_CASE").as_deref() == Ok("default") {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("repro.spl");
        let out = dir.path().join("repro_bin");
        std::fs::write(&src, REPRO_SOURCE).unwrap();

        let err = CompilerPipeline::new()
            .unwrap()
            .compile_file_to_native_binary(&src, &out, None)
            .expect_err("default single-file native compile must refuse interp-fallback function");
        let msg = err.to_string();
        assert!(
            msg.contains("cannot compile to standalone native binary") && msg.contains("slow"),
            "unexpected error: {msg}"
        );
        assert!(!out.exists(), "output binary must not be emitted on refusal");
        return;
    }

    run_case_in_subprocess(
        "default",
        "default_native_compile_refuses_interp_fallback_function",
        &[
            ("SIMPLE_BOOTSTRAP", None),
            ("SIMPLE_NATIVE_ALLOW_INTERP_CALLS", None),
        ],
    );
}

#[test]
fn bootstrap_mode_native_compile_also_refuses_interp_fallback_function() {
    if std::env::var("SIMPLE_TEST_INTERP_CALL_CASE").as_deref() == Ok("bootstrap") {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("repro.spl");
        let out = dir.path().join("repro_bin");
        std::fs::write(&src, REPRO_SOURCE).unwrap();

        let err = CompilerPipeline::new()
            .unwrap()
            .compile_file_to_native_binary(&src, &out, None)
            .expect_err("SIMPLE_BOOTSTRAP=1 single-file native compile must refuse interp-fallback function");
        let msg = err.to_string();
        assert!(
            msg.contains("cannot compile to standalone native binary") && msg.contains("slow"),
            "unexpected error under SIMPLE_BOOTSTRAP=1: {msg}"
        );
        assert!(!out.exists(), "output binary must not be emitted on refusal");
        return;
    }

    run_case_in_subprocess(
        "bootstrap",
        "bootstrap_mode_native_compile_also_refuses_interp_fallback_function",
        &[
            ("SIMPLE_BOOTSTRAP", Some("1")),
            ("SIMPLE_NATIVE_ALLOW_INTERP_CALLS", None),
        ],
    );
}

#[test]
fn allow_interp_calls_switch_builds_binary_that_aborts_nonzero_instead_of_nil_exit_zero() {
    if std::env::var("SIMPLE_TEST_INTERP_CALL_CASE").as_deref() == Ok("allow_switch") {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("repro.spl");
        let out = dir.path().join("repro_bin");
        std::fs::write(&src, REPRO_SOURCE).unwrap();

        CompilerPipeline::new()
            .unwrap()
            .compile_file_to_native_binary(&src, &out, None)
            .expect("explicit SIMPLE_NATIVE_ALLOW_INTERP_CALLS=1 should still build");
        assert!(out.exists(), "expected compiled binary at {}", out.display());

        let run = Command::new(&out).output().expect("execute compiled binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(
            run.status.code(),
            Some(70),
            "forced native binary must exit 70 instead of nil + exit 0; status={:?}, stdout={stdout:?}, stderr={stderr:?}",
            run.status
        );
        assert!(
            !stdout.contains("got "),
            "binary must terminate before printing a bogus value from nil; stdout={stdout:?}"
        );
        assert!(
            stderr.contains("interpreter call 'slow' is unavailable"),
            "stderr must explain missing embedded interpreter for 'slow'; stderr={stderr:?}"
        );
        return;
    }

    run_case_in_subprocess(
        "allow_switch",
        "allow_interp_calls_switch_builds_binary_that_aborts_nonzero_instead_of_nil_exit_zero",
        &[
            ("SIMPLE_BOOTSTRAP", None),
            ("SIMPLE_NATIVE_ALLOW_INTERP_CALLS", Some("1")),
        ],
    );
}

#[test]
fn bootstrap_mode_still_compiles_valid_native_program_and_prunes_unreachable_interp_helper() {
    if std::env::var("SIMPLE_TEST_INTERP_CALL_CASE").as_deref() == Ok("bootstrap_valid") {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("valid.spl");
        let out = dir.path().join("valid_bin");
        std::fs::write(&src, CLEAN_WITH_DEAD_INTERP_HELPER).unwrap();

        CompilerPipeline::new()
            .unwrap()
            .compile_file_to_native_binary(&src, &out, None)
            .expect("valid single-file native program must compile under SIMPLE_BOOTSTRAP=1");

        let run = Command::new(&out).output().expect("execute compiled valid binary");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert_eq!(
            run.status.code(),
            Some(0),
            "valid native binary must exit 0; status={:?}, stdout={stdout:?}, stderr={stderr:?}",
            run.status
        );
        assert_eq!(stdout.trim(), "ok 42");
        return;
    }

    run_case_in_subprocess(
        "bootstrap_valid",
        "bootstrap_mode_still_compiles_valid_native_program_and_prunes_unreachable_interp_helper",
        &[
            ("SIMPLE_BOOTSTRAP", Some("1")),
            ("SIMPLE_NATIVE_ALLOW_INTERP_CALLS", None),
        ],
    );
}
