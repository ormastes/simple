#![cfg(target_os = "linux")]
//! A mainless script runs on the JIT by default; `SIMPLE_JIT_SCRIPT_ENTRY=0`
//! opts out and runs it on the interpreter (owner decision 2026-12-04).
//! Plan: doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md

use assert_cmd::Command;
use std::fs;
use std::path::PathBuf;
use tempfile::tempdir;

fn run(entry: Option<&str>, program: &str) -> (Option<i32>, String, String) {
    let dir = tempdir().expect("tempdir");
    let source = dir.path().join("script.spl");
    fs::write(&source, program).expect("write source");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).parent().unwrap().parent().unwrap().to_path_buf();
    let mut cmd = Command::new(assert_cmd::cargo::cargo_bin!("simple"));
    cmd.current_dir(root)
        .env_remove("SIMPLE_EXECUTION_MODE")
        .env_remove("SIMPLE_NO_JIT")
        .env_remove("SIMPLE_JIT_SCRIPT_ENTRY")
        .arg(&source);
    if let Some(v) = entry {
        cmd.env("SIMPLE_JIT_SCRIPT_ENTRY", v);
    }
    let o = cmd.output().expect("run simple");
    (
        o.status.code(),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

const PROG: &str = "var t = 0\nvar i = 0\nwhile i < 10:\n    t = t + i\n    i = i + 1\nprint(t)\n";

#[test]
fn mainless_script_runs_on_jit_by_default() {
    for entry in [None, Some("1")] {
        let (code, out, err) = run(entry, PROG);
        assert_eq!(code, Some(0), "{entry:?}: {err}");
        assert_eq!(out, "45\n");
        assert!(!err.contains("[jit-fallback]") && !err.contains("[engine-demotion]"), "{entry:?}: not on the JIT: {err}");
    }
}

#[test]
fn opt_out_runs_the_interpreter() {
    for off in ["0", "false", "off"] {
        let (code, out, err) = run(Some(off), PROG);
        assert_eq!(code, Some(0), "{off}: {err}");
        assert_eq!(out, "45\n");
        assert!(err.contains("[jit-fallback] jit-bail:no-main-fn"), "{off}: {err}");
    }
}

const FAILED_ASSERT_PROG: &str = "print \"start\"\nassert 1 == 2\nprint \"end\"\n";

#[test]
fn mainless_failed_assert_runs_once_and_exits_one_on_default_jit() {
    let (code, out, err) = run(None, FAILED_ASSERT_PROG);
    assert_eq!(code, Some(1), "stderr: {err}");
    assert_eq!(out, "start\n", "expected single start line; stdout: {out:?}, stderr: {err}");
    assert!(err.contains("assertion failed"), "stderr: {err}");
    assert!(
        !err.contains("[jit-fallback]") && !err.contains("[engine-demotion]") && !err.contains("interpreter crashed"),
        "expected direct JIT exit(1) without fallback or crash: {err}"
    );
}
