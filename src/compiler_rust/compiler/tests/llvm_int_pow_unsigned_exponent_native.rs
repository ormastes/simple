//! LLVM integer `**` with unsigned exponents (u64 with bit 63 set, u8 >= 128).
//! Pre-fix, `build_int_pow` unconditionally ran a signed `SLT` negative-exponent
//! check and `SGT` loop condition, so `u64` exponents >= `1 << 63` trapped with
//! `negative exponent not supported for integers`.
//! See doc/08_tracking/bug/db/seed_llvm_int_pow_refuses_large_u64_exponent_2026-12-24.sdn
#![cfg(feature = "llvm")]

use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};
use std::path::PathBuf;

struct BootstrapEnvironment(Vec<(&'static str, Option<std::ffi::OsString>)>);

impl BootstrapEnvironment {
    fn enter() -> Self {
        let previous = ["SIMPLE_BOOTSTRAP", "SIMPLE_NO_STUB_FALLBACK"]
            .into_iter()
            .map(|name| {
                let value = std::env::var_os(name);
                std::env::set_var(name, "1");
                (name, value)
            })
            .collect();
        Self(previous)
    }
}

impl Drop for BootstrapEnvironment {
    fn drop(&mut self) {
        for (name, previous) in &self.0 {
            match previous {
                Some(value) => std::env::set_var(name, value),
                None => std::env::remove_var(name),
            }
        }
    }
}

#[test]
fn unsigned_u64_and_u8_exponents_work_on_llvm_core_c() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let temporary = tempfile::tempdir().unwrap();
    let source = temporary.path().join("src");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::copy(
        repo.join("test/fixtures/compiler/int_pow_jit_unsigned_exponent.spl"),
        source.join("main.spl"),
    )
    .unwrap();
    let executable = temporary.path().join("int_pow_u64_probe");
    let _environment = BootstrapEnvironment::enter();
    let result = NativeProjectBuilder::new(repo.clone(), executable.clone())
        .config(NativeBuildConfig {
            backend: "llvm".to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(source.clone())
        .entry_file(source.join("main.spl"))
        .build()
        .expect("native LLVM/core-C build with unsigned integer pow must succeed");
    assert_eq!(result.failed, 0);
    let run = std::process::Command::new(executable)
        .current_dir(temporary.path())
        .output()
        .unwrap();
    assert!(
        run.status.success(),
        "status={} stdout={} stderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "true true true\n161 255 128 0"
    );
}
