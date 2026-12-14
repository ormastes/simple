//! Integer and float `**`, and `f32` values crossing a call, a field, a
//! return, an array element, a method and a lambda, must print the
//! interpreter's answer on every compiled lane. `expected.txt` is the
//! interpreter's stdout for the fixture.
//!
//! Pre-fix the LLVM native lane printed the base for integer `**`
//! (`3 ** 2` = 3), dropped the low 3 mantissa bits of every boxed float
//! (`0.1 + 0.2` = 0.2999999999999998) and read `f32` parameters, returns and
//! fields as garbage (`P(f: 1.5).f * 2` = 0.0); Cranelift was already right.
//! doc/08_tracking/bug/llvm_integer_pow_returns_base_2026-12-09.md
//! doc/08_tracking/bug/llvm_f32_param_field_garbage_2026-12-09.md

use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use std::path::PathBuf;

const EXPECTED: &str = include_str!("../../../../test/fixtures/native/pow_f32_matrix/expected.txt");

fn native_stdout(backend: &str) -> String {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let source = repo.join("test/fixtures/native/pow_f32_matrix");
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
fn pow_f32_matrix_native_cranelift() {
    assert_eq!(native_stdout("cranelift"), EXPECTED);
}

#[cfg(feature = "llvm")]
#[test]
fn pow_f32_matrix_native_llvm() {
    assert_eq!(native_stdout("llvm"), EXPECTED);
}
