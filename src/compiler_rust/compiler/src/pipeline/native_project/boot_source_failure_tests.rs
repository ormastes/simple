//! A freestanding build must not go on without one of its boot sources.

use std::fs;

use super::*;
use crate::pipeline::execution::runtime_bundle_env_lock_for_tests as runtime_bundle_env_lock;

#[test]
fn freestanding_build_stops_when_a_boot_source_does_not_compile() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    for arch in [
        simple_common::target::TargetArch::X86_64,
        simple_common::target::TargetArch::Aarch64,
        simple_common::target::TargetArch::Riscv64,
    ] {
        for (name, source) in [("broken.c", "missing_type value;\n"), ("broken.S", "not_an_instruction\n")] {
            let temp = tempfile::tempdir().unwrap();
            let src = temp.path().join("src");
            let boot = src.join("boot");
            fs::create_dir_all(&boot).unwrap();
            fs::write(boot.join("good.c"), "void _start(void) { for (;;) {} }\n").unwrap();
            fs::write(src.join("entry.spl"), "fn kernel_main() -> i64:\n    return 0\n").unwrap();
            let kernel = temp.path().join("kernel.elf");
            let build = || {
                NativeProjectBuilder::new(temp.path().to_path_buf(), kernel.clone())
                    .source_dir(src.clone())
                    .entry_file(src.join("entry.spl"))
                    .config(NativeBuildConfig {
                        target: Some(simple_common::target::Target::new(
                            arch,
                            simple_common::target::TargetOS::None,
                        )),
                        ..Default::default()
                    })
                    .build()
            };
            // Without the broken file nothing refuses the boot directory.
            if let Err(error) = build() {
                assert!(!error.contains("boot source"), "{arch:?}: {error}");
            }
            let _ = fs::remove_file(&kernel);
            fs::write(boot.join(name), source).unwrap();
            let error = build().expect_err("a kernel without one of its boot sources");
            assert!(error.contains("1 boot source file(s) failed to compile"), "{arch:?}: {error}");
            assert!(error.contains(name), "{arch:?}: {error}");
            assert!(!kernel.exists());
        }
    }
}
