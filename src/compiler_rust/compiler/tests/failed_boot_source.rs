//! A freestanding build must not go on without one of its boot sources: a stub
//! that returns 0 would stand in for each function of the missing file.
//!
//! Own test binary: `set_target_override` is process-global, and without it the
//! build takes the hosted link, which has no boot sources.

use std::fs;

use simple_common::target::Target;
use simple_compiler::pipeline::native_project::set_target_override;
use simple_compiler::pipeline::{NativeBuildConfig, NativeProjectBuilder};

#[test]
fn freestanding_build_stops_when_a_boot_source_does_not_compile() {
    std::env::remove_var("SIMPLE_BOOT_MINIMAL");
    let target = Target::parse("aarch64-unknown-none").expect("triple");
    set_target_override(target);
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
                    target: Some(target),
                    ..Default::default()
                })
                .build()
        };
        // Without the broken file nothing refuses the boot directory.
        if let Err(error) = build() {
            assert!(!error.contains("boot source"), "{error}");
        }
        let _ = fs::remove_file(&kernel);
        fs::write(boot.join(name), source).unwrap();
        let error = build().expect_err("a kernel without one of its boot sources");
        assert!(
            error.contains("1 boot source file(s) failed to compile") && error.contains(name),
            "{error}"
        );
        assert!(!kernel.exists());
    }
}
