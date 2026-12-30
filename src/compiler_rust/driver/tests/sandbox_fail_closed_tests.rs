//! Regression tests for `seed_continues_unrestricted_after_sandbox_setup_error_2026-12-24`.
//!
//! Verifies that when a sandbox restriction option is requested and
//! `apply_sandbox` fails, the Rust seed prints an error and exits non-zero
//! before running any program code, while unsandboxed runs continue normally.

use assert_cmd::Command;
use predicates::prelude::*;
use std::fs;

fn seed_cmd() -> Command {
    Command::new(assert_cmd::cargo::cargo_bin!("simple"))
}

#[test]
fn sandbox_setup_error_fails_closed_for_dash_c() {
    let mut cmd = seed_cmd();
    cmd.env("SIMPLE_RUST_SEED_WARNING", "0")
        .args(["-c", "print \"PROGRAM_RAN\"", "--network-allow", "example.com"]);

    cmd.assert()
        .failure()
        .stdout(predicate::str::contains("PROGRAM_RAN").not())
        .stderr(predicate::str::contains("error: Failed to apply sandbox:"))
        .stderr(predicate::str::contains("Refusing to run without requested sandboxing."))
        .stderr(predicate::str::contains("Continuing without full sandboxing").not());
}

#[test]
fn sandbox_setup_error_fails_closed_for_file_execution() {
    let dir = tempfile::tempdir().expect("create tempdir");
    let script = dir.path().join("sandbox_probe.spl");
    fs::write(&script, "fn main():\n    print \"FILE_PROGRAM_RAN\"\n").expect("write probe script");

    let mut cmd = seed_cmd();
    cmd.env("SIMPLE_RUST_SEED_WARNING", "0")
        .arg(&script)
        .args(["--network-allow", "example.com"]);

    cmd.assert()
        .failure()
        .stdout(predicate::str::contains("FILE_PROGRAM_RAN").not())
        .stderr(predicate::str::contains("error: Failed to apply sandbox:"))
        .stderr(predicate::str::contains("Refusing to run without requested sandboxing."))
        .stderr(predicate::str::contains("Continuing without full sandboxing").not());
}

#[test]
fn no_sandbox_option_runs_program_normally() {
    let mut cmd = seed_cmd();
    cmd.env("SIMPLE_RUST_SEED_WARNING", "0")
        .args(["-c", "print \"NO_SANDBOX_OK\""]);

    cmd.assert()
        .success()
        .stdout(predicate::str::contains("NO_SANDBOX_OK"))
        .stderr(predicate::str::contains("Failed to apply sandbox").not());
}

#[test]
fn equals_form_restriction_option_parses_and_fails_closed() {
    let mut cmd = seed_cmd();
    cmd.env("SIMPLE_RUST_SEED_WARNING", "0")
        .args(["-c", "print \"PROGRAM_RAN\"", "--network-allow=example.com"]);

    cmd.assert()
        .failure()
        .stdout(predicate::str::contains("PROGRAM_RAN").not())
        .stderr(predicate::str::contains("error: Failed to apply sandbox:"))
        .stderr(predicate::str::contains("Refusing to run without requested sandboxing."));
}

#[test]
fn longer_prefix_option_name_does_not_enable_sandbox() {
    let mut cmd = seed_cmd();
    cmd.env("SIMPLE_RUST_SEED_WARNING", "0")
        .args(["-c", "print \"LONG_OPT_OK\"", "--memory-limit-bytes=1048576"]);

    cmd.assert()
        .success()
        .stdout(predicate::str::contains("LONG_OPT_OK"))
        .stderr(predicate::str::contains("Failed to apply sandbox").not());
}
