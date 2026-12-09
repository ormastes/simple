//! Explicit float -> integer conversion (`.to_int()`, `.to_i64()`,
//! `.to_i32()`, `as i64`, `as i32`, `as u8`) over an f64 local, field,
//! parameter, array element, an f32 and an expression result must print the
//! interpreter's answer on every compiled lane: truncate toward zero, saturate,
//! NaN -> 0. `expected.txt` is the interpreter's stdout for the fixture.
//!
//! Pre-fix the LLVM native lane printed the f64's IEEE-754 bits
//! (`8.7.to_int()` = 4621087282649523814) on every 64-bit form and on
//! `as i32` / `as u8`; Cranelift was already right.
//! doc/08_tracking/bug/llvm_f64_to_int_returns_ieee_bits_2026-12-09.md

use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use std::path::PathBuf;

const EXPECTED: &str = include_str!("../../../../test/fixtures/native/f64_to_int_matrix/expected.txt");

fn native_stdout(backend: &str) -> String {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let source = repo.join("test/fixtures/native/f64_to_int_matrix");
    let temporary = tempfile::tempdir().unwrap();
    let executable = temporary.path().join(if cfg!(windows) { "probe.exe" } else { "probe" });
    std::env::set_var("SIMPLE_BOOTSTRAP", "1");
    std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");
    let result = NativeProjectBuilder::new(repo, executable.clone())
        .config(NativeBuildConfig {
            backend: backend.to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            parallel: false,
            num_threads: Some(1),
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .unwrap_or_else(|e| panic!("{backend} native build must succeed: {e:?}"));
    assert_eq!(result.failed, 0, "{backend}: failed units");
    let run = std::process::Command::new(executable).output().unwrap();
    assert!(run.status.success(), "{backend} probe exit status {}", run.status);
    String::from_utf8_lossy(&run.stdout).into_owned()
}

#[test]
fn f64_to_int_matrix_native_cranelift() {
    assert_eq!(native_stdout("cranelift"), EXPECTED);
}

#[cfg(feature = "llvm")]
#[test]
fn f64_to_int_matrix_native_llvm() {
    assert_eq!(native_stdout("llvm"), EXPECTED);
}
