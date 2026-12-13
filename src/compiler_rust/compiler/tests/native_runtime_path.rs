//! Single-file host builds must bind a supplied core-C capsule before codegen.
#![cfg(target_os = "linux")]

use simple_common::target::NativeCodegenBackend;
use simple_compiler::linker::NativeBinaryOptions;
use simple_compiler::pipeline::CompilerPipeline;
use std::path::PathBuf;
use std::process::Command;

#[test]
fn runtime_path_capsule() {
    let workspace = tempfile::tempdir().unwrap();
    let root = workspace.path();
    let repo = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    if let Some(case) = std::env::var_os("SIMPLE_TEST_RUNTIME_PATH_CASE") {
        let source = repo.join("test/02_integration/compiler/hosted_simple_core_arithmetic/main.spl");
        let executable = root.join("probe");
        let mut options = NativeBinaryOptions::new()
            .output(&executable)
            .backend(NativeCodegenBackend::Cranelift);
        if case == "explicit" {
            let selected = PathBuf::from(std::env::var_os("SIMPLE_TEST_SELECTED_CAPSULE").unwrap());
            options.select_core_c_capsule(&selected).unwrap();
        }
        let result =
            CompilerPipeline::new()
                .unwrap()
                .compile_file_to_native_binary(&source, &executable, Some(options));
        if case == "invalid" || case == "unmanifested" {
            let error = result.unwrap_err().to_string();
            assert!(
                error.contains("SIMPLE_RUNTIME_PATH") && (case == "unmanifested" || error.contains("checksum mismatch")),
                "{error}"
            );
            assert!(!executable.exists());
        } else {
            result.unwrap();
            assert!(Command::new("sh")
                .arg(source.with_file_name("check.shs"))
                .arg(executable)
                .status()
                .unwrap()
                .success());
        }
        return;
    }
    let good = match std::env::var_os("SIMPLE_REVERSE_TEST_CAPSULE") {
        Some(path) => PathBuf::from(path).canonicalize().unwrap(),
        None => {
            assert!(Command::new("sh")
                .arg(repo.join("scripts/check/build-core-c-bootstrap-runtime-capsule.shs"))
                .arg("--output")
                .arg(root)
                .status()
                .unwrap()
                .success());
            root.join("core-c-bootstrap")
        }
    };
    let staged = root.join("valid/core-c-bootstrap");
    std::fs::create_dir_all(staged.parent().unwrap()).unwrap();
    std::os::unix::fs::symlink(&good, &staged).unwrap();
    let bad = root.join("invalid/core-c-bootstrap");
    std::fs::create_dir_all(&bad).unwrap();
    std::fs::copy(good.join("capsule.manifest"), bad.join("capsule.manifest")).unwrap();
    std::fs::write(bad.join("libsimple_runtime.a"), b"wrong archive").unwrap();
    let old = root.join("old/core-c-bootstrap");
    std::fs::create_dir_all(&old).unwrap();
    std::fs::copy(good.join("libsimple_runtime.a"), old.join("libsimple_runtime.a")).unwrap();
    for (case, path) in [
        ("invalid", bad.parent().unwrap()),
        ("unmanifested", old.parent().unwrap()),
        ("explicit", bad.parent().unwrap()),
        ("direct", staged.as_path()),
        ("nested", staged.parent().unwrap()),
    ] {
        let status = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "runtime_path_capsule", "--nocapture"])
            .env("SIMPLE_TEST_RUNTIME_PATH_CASE", case)
            .env("SIMPLE_RUNTIME_PATH", path)
            .env("SIMPLE_TEST_SELECTED_CAPSULE", &staged)
            .env_remove("SIMPLE_NATIVE_RUNTIME_BUNDLE")
            .status()
            .unwrap();
        assert!(status.success(), "{case}: {status}");
    }
}
