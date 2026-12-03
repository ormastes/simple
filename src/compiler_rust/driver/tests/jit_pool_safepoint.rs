#![cfg(target_os = "linux")]
//! The JIT's loop back-edge safepoint still fires on a pool worker.
//!
//! Compiled code reads the pool-worker flag once per function activation and
//! calls `rt_pool_safepoint` on a back edge only when it is set. Two workers
//! that spin without ever blocking saturate a pool of two; the only way a
//! third, quick task can finish while they spin is the safepoint in their
//! loop, which lets the pool start a compensation worker.
//! Record: doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md (item 1a)

use assert_cmd::Command;
use std::path::PathBuf;

fn repo_root() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest.parent().unwrap().parent().unwrap().parent().unwrap().to_path_buf()
}

#[test]
fn spinning_pool_workers_still_reach_the_safepoint() {
    let root = repo_root();
    let fixture = root.join("test/fixtures/concurrency/multicore_green_spin_safepoint_fixture.spl");
    let output = Command::new(assert_cmd::cargo::cargo_bin!("simple"))
        .current_dir(&root)
        .env("SIMPLE_EXECUTION_MODE", "jit")
        // A JIT compile error must fail the run, not hand it to the interpreter.
        .env("SIMPLE_JIT_STRICT", "1")
        .env("SIMPLE_JIT_STRICT_ALL", "1")
        .arg(&fixture)
        .output()
        .expect("run simple");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        !stderr.contains("[jit-fallback]") && !stderr.contains("SIMPLE_JIT_STRICT:"),
        "the run was demoted from the JIT: {stderr}"
    );
    assert_eq!(output.status.code(), Some(0), "stdout: {stdout} stderr: {stderr}");
    assert!(stdout.contains("spinners_still_running=true"), "stdout: {stdout}");
    assert!(stdout.contains("quick_done_while_spinning=true"), "stdout: {stdout}");
    assert!(stdout.contains("quick=7 spun=true"), "stdout: {stdout}");
}
