//! LLVM unsigned integer ordering (<, <=, >, >=) across u8, u16, u32, u64,
//! and mixed signed/unsigned pairs.
//! Pre-fix, `codegen/llvm/instructions.rs` used only signed predicates
//! (`SLT`/`SLE`/`SGT`/`SGE`), so `u64` values >= `2^63` compared less than `0`.
//! See doc/08_tracking/bug/db/seed_llvm_compares_unsigned_integers_signed_2026-12-24.sdn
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
fn unsigned_operations_fixture_matches_expected_output_on_llvm() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let fixture = repo.join("test/fixtures/compiler/unsigned_operations");
    let expected = std::fs::read_to_string(fixture.join("main.txt")).unwrap();
    let temporary = tempfile::tempdir().unwrap();
    let executable = temporary.path().join("unsigned_ops_llvm_probe");
    let _environment = BootstrapEnvironment::enter();
    let result = NativeProjectBuilder::new(repo.clone(), executable.clone())
        .config(NativeBuildConfig {
            backend: "llvm".to_string(),
            runtime_bundle: "core-c-bootstrap".to_string(),
            entry_closure: true,
            cache_dir: Some(temporary.path().join("native-cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(fixture.clone())
        .entry_file(fixture.join("main.spl"))
        .build()
        .expect("native LLVM build of unsigned_operations must succeed");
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
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
}

#[test]
fn high_bit_u64_and_narrow_unsigned_orderings_succeed_on_llvm() {
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let temporary = tempfile::tempdir().unwrap();
    let source = temporary.path().join("src");
    std::fs::create_dir_all(&source).unwrap();
    std::fs::write(
        source.join("main.spl"),
        r#"fn while_steps(start: u64, bound: u64) -> i64:
    var i = start
    var steps = 0
    while i < bound:
        steps = steps + 1
        i = i + 1u64
        if steps > 4:
            return steps
    steps

fn main():
    val zero: u64 = 0u64
    val hi: u64 = 1u64 << 63
    val top: u64 = zero - 1u64
    print "u64 {top < zero} {top <= zero} {top > zero} {top >= zero} {hi < zero} {hi > 10u64} {while_steps(top, 3u64)}"
    val hi32: u32 = 4294967295u32
    val hi16: u16 = 65535u16
    val hi8: u8 = 255u8
    print "narrow {hi32 < 0u32} {hi32 > 10u32} {hi16 < 0u16} {hi16 > 10u16} {hi8 < 0u8} {hi8 > 10u8}"
    val neg: i64 = 0 - 1
    print "mixed {neg < top} {neg <= top} {neg > top} {neg >= top} {top > neg} {top < neg} {neg == top} {neg != top}"
"#,
    )
    .unwrap();
    let executable = temporary.path().join("high_bit_unsigned_cmp_probe");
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
        .expect("native LLVM build of high-bit unsigned comparison probe must succeed");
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
        "u64 false false true true false true 0\nnarrow false true false true false true\nmixed true true false false true false false true"
    );
}
