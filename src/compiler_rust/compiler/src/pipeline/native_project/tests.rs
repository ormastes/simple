//! Tests for native project builder.

use std::fs;
use std::path::PathBuf;
use std::path::Path;
use std::sync::{Mutex, OnceLock};

use crate::codegen::common_backend::{enum_runtime_module_name_from_path, module_init_symbol, module_prefix_from_path};
use crate::incremental::SourceInfo;
use crate::pipeline::execution::runtime_bundle_env_lock_for_tests as runtime_bundle_env_lock;
use super::linker::{
    add_extra_link_objects, boot_c_optimisation_flags, freestanding_boot_dir, is_boot_c_translation_unit,
    minimal_boot_asm_source_allowed, minimal_boot_source_allowed, split_extra_link_objects,
    validate_extra_link_objects,
};
use super::tools::{find_compiler_rt_builtins, find_hosted_runtime_rlib};
use simple_simd::{host_cpu_config, reset_host_cpu_config_cache_for_tests, HostCpuConfig, SimdTier};
use super::*;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn native_cross_module_text_call_result_parses_float() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        src.join("provider.spl"),
        concat!(
            "fn returned_text() -> text:\n    return \"1.25\"\n",
            "fn returned_float() -> f64:\n    return 1.25\n",
        ),
    )
    .unwrap();
    fs::write(
        src.join("consumer.spl"),
        concat!(
            "use provider.{returned_text as remote_text, returned_float}\n",
            "fn cross_result() -> f64:\n    return remote_text().to_float()\n",
            "fn local_result() -> f64:\n    val value: text = \"1.25\"\n    return value.to_float()\n",
            "fn cross_float() -> f64:\n    return returned_float() + 1.0\n",
            "fn returned_text() -> i64:\n    return 7\n",
            "fn local_override() -> f64:\n    return returned_text().to_float()\n",
        ),
    )
    .unwrap();
    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "cranelift".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("two-module production native-project compilation");
    assert_eq!(result.failed, 0);
    let runtime = build_core_c_runtime_library(temp.path()).expect("real core-C runtime");
    let runner = temp.path().join("runner.c");
    fs::write(
        &runner,
        r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include "runtime.h"
extern int64_t consumer__cross_result(void);
extern int64_t consumer__local_result(void);
extern int64_t consumer__cross_float(void);
extern int64_t consumer__local_override(void);
static double decoded(int64_t bits) { double value; memcpy(&value, &bits, 8); return value; }
int main(void) {
    double expected = rt_value_as_float(rt_string_to_float(rt_string_new((const uint8_t*)"1.25", 4)));
    double local = decoded(consumer__local_result());
    double cross = decoded(consumer__cross_result());
    double cross_float = decoded(consumer__cross_float());
    double local_override = decoded(consumer__local_override());
    printf("oracle=%.17g local=%.17g cross=%.17g float=%.17g override=%.17g\n",
        expected, local, cross, cross_float, local_override);
    return expected != 1.25 || local != expected || cross != expected
        || cross_float != expected + 1.0 || local_override != 7.0;
}
"#,
    )
    .unwrap();
    let executable = temp.path().join("probe");
    let link = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root_for_native_project_tests().join("src/runtime"))
        .arg(runner)
        .arg(archive)
        .arg(runtime)
        .args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let output = std::process::Command::new(executable).output().unwrap();
    eprintln!("{}", String::from_utf8_lossy(&output.stdout));
    assert!(
        output.status.success(),
        "native float conversion failed: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn bootstrap_native_all_rejects_provider_only_authority() {
    use super::config::bootstrap_native_all_has_runtime_owners;
    let mut symbols = ["rt_dir_is_real_no_follow", "rt_shared_parse_cell_read_v1", "spl_thread_current_id"]
        .iter().map(|s| s.to_string()).collect::<std::collections::HashSet<_>>();
    assert!(!bootstrap_native_all_has_runtime_owners(&symbols));
    // Reproduces the second failed helper archive: adding the string constructor
    // still does not make the supplement a complete authority.
    symbols.insert("rt_string_new".to_string());
    assert!(!bootstrap_native_all_has_runtime_owners(&symbols));
    symbols.extend(["rt_native_build", "rt_set_args", "rt_alloc", "rt_free",
        "rt_string_free", "rt_array_new", "rt_string_new_literal"].iter().map(|s| s.to_string()));
    assert!(bootstrap_native_all_has_runtime_owners(&symbols));
    for required in ["rt_native_build", "rt_alloc", "rt_free", "rt_string_free"] {
        let mut incomplete = symbols.clone();
        incomplete.remove(required);
        assert!(!bootstrap_native_all_has_runtime_owners(&incomplete));
    }
}

fn repo_root_for_native_project_tests() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn source_defines_callable(path: &Path, name: &str) -> bool {
    let source = std::fs::read_to_string(path).unwrap();
    let mut parser = simple_parser::Parser::new(&source);
    let module = parser.parse().unwrap();
    module.items.iter().any(|item| {
        matches!(item, simple_parser::ast::Node::Function(def)
            if def.name == name && !def.body.statements.is_empty())
    })
}

#[test]
fn x86_64_boot_c_is_optimised_without_trusting_undefined_behaviour() {
    use simple_common::target::TargetArch;
    let flags = boot_c_optimisation_flags(TargetArch::X86_64);
    assert_eq!(
        flags,
        [
            "-O2",
            "-fno-builtin",
            "-fno-strict-aliasing",
            "-fwrapv",
            "-fno-delete-null-pointer-checks"
        ]
    );
    // The other kernels' boot C has not been checked at any other level.
    for arch in [TargetArch::Aarch64, TargetArch::Riscv64, TargetArch::Riscv32, TargetArch::X86] {
        assert!(boot_c_optimisation_flags(arch).is_empty());
    }
}

#[test]
fn boot_source_discovery_keeps_required_core_and_skips_fragments() {
    assert!(is_boot_c_translation_unit(Path::new("boot_entry.c")));
    // This legacy file is intentionally still a standalone TU: it owns unique
    // runtime definitions until it is wrapped by a real .c source.
    assert!(is_boot_c_translation_unit(Path::new("baremetal_runtime_core.inc.c")));
    assert!(!is_boot_c_translation_unit(Path::new("runtime_tail.inc.c")));
    assert!(!is_boot_c_translation_unit(Path::new("crt0.S")));
    assert!(!is_boot_c_translation_unit(Path::new("up2_dci_uefi_loader.c")));
}

#[test]
fn boot_source_discovery_falls_back_to_source_root_and_prefers_entry() {
    let temp = tempfile::tempdir().unwrap();
    let entry = temp.path().join("test/regression/probe.spl");
    let entry_boot = temp.path().join("test/regression/boot");
    let source_root = temp.path().join("arch/x86_64");
    let source_boot = source_root.join("boot");
    fs::create_dir_all(entry.parent().unwrap()).unwrap();
    fs::create_dir_all(&source_boot).unwrap();
    fs::write(&entry, "").unwrap();

    assert_eq!(freestanding_boot_dir(&entry, &[source_root.clone()]), Some(source_boot));
    fs::create_dir_all(&entry_boot).unwrap();
    assert_eq!(freestanding_boot_dir(&entry, &[source_root]), Some(entry_boot));
}

#[test]
fn minimal_rv64_boot_keeps_entry_and_required_runtime_owners() {
    assert!(minimal_boot_source_allowed("boot_entry", false));
    assert!(minimal_boot_source_allowed("baremetal_runtime_core.inc", false));
    assert!(minimal_boot_source_allowed("freestanding_runtime", false));
    assert!(minimal_boot_source_allowed("baremetal_stubs", false));
    assert!(minimal_boot_source_allowed("rv64_display_backend", false));
    // S-mode primitives TU (rt_memcpy/rt_riscv64_sbi_call/unsafe_addr_of...);
    // omitting it left 8 symbols undefined in the riscv64 fs-exec kernel link.
    assert!(minimal_boot_source_allowed("rv64_kernel_primitives", false));
    assert!(!minimal_boot_source_allowed("full_networking_runtime", false));
    assert!(minimal_boot_source_allowed("full_networking_runtime", true));
    assert!(!minimal_boot_source_allowed("unrelated_service", false));
    assert!(minimal_boot_asm_source_allowed("crt0"));
    assert!(minimal_boot_asm_source_allowed("context_switch"));
    assert!(!minimal_boot_asm_source_allowed("multiboot2_elf64_loader"));
    assert!(!minimal_boot_asm_source_allowed("up2_dci_uefi_transition"));
}

#[test]
fn terminal_facade_routes_name_physical_callable_owners() {
    let repo_root = repo_root_for_native_project_tests();
    let cli_facade = std::fs::read_to_string(repo_root.join("src/app/io/cli_compile.spl")).unwrap();
    let qemu_facade = std::fs::read_to_string(repo_root.join("src/os/qemu_runner.spl")).unwrap();

    let routes = [
        (
            "app.io._CliCompile.compile_targets",
            "src/app/io/_CliCompile/compile_targets.spl",
            &["cli_native_build"][..],
        ),
        (
            "os._QemuRunner.scenario_catalog",
            "src/os/_QemuRunner/scenario_catalog.spl",
            &["test_os", "test_all_architectures", "scenario_by_name_direct"][..],
        ),
        (
            "os._QemuRunner.scenario_exec",
            "src/os/_QemuRunner/scenario_exec.spl",
            &[
                "build_scenario",
                "run_scenario",
                "test_scenario",
                "scenario_test_timeout_ms",
            ][..],
        ),
        (
            "os._QemuRunner.scenario_disks",
            "src/os/_QemuRunner/scenario_disks.spl",
            &[
                "_is_arm_fs_exec_scenario_name",
                "_is_arm_fs_exec_scenario",
                "_is_riscv_fs_exec_scenario_name",
                "_is_riscv_fs_exec_scenario",
                "_catalog_platform_name_for_scenario",
                "_catalog_lane_for_scenario",
                "_catalog_has_lane_for_scenario",
                "_catalog_lane_for_scenario_direct",
            ][..],
        ),
    ];

    for (module, relative, callables) in routes {
        let facade = if module.starts_with("app.") {
            &cli_facade
        } else {
            &qemu_facade
        };
        assert!(
            facade.contains(&format!("export use {module}.{{")),
            "missing physical route {module}"
        );
        let owner = repo_root.join(relative);
        assert!(owner.is_file(), "physical owner does not exist: {}", owner.display());
        for callable in callables {
            assert!(
                source_defines_callable(&owner, callable),
                "terminal {module}.{callable} is absent or has no body"
            );
        }
    }

    for part in 1..=9 {
        let module = format!("os.qemu_runner_part{part}");
        let physical = repo_root.join(format!("src/os/qemu_runner_part{part}.spl"));
        assert!(
            physical.exists() || !qemu_facade.contains(&module),
            "facade references absent qemu_runner_part{part}"
        );
    }
    assert!(!cli_facade.contains("app.io._CliCompile.native_build"));
    assert!(!cli_facade.contains("play_cli_main"));
    assert!(!qemu_facade.contains("bootstrap_authorization_receipt_v2"));
}

#[test]
fn qemu_facade_preserves_exact_historical_public_surface_on_physical_owners() {
    fn explicit_names(source: &str, marker: &str) -> std::collections::BTreeSet<String> {
        let tail = source.split_once(marker).unwrap().1;
        let body = tail.split_once('{').unwrap().1.split_once('}').unwrap().0;
        body.split(',')
            .map(str::trim)
            .filter(|name| !name.is_empty())
            .map(str::to_owned)
            .collect()
    }

    fn names(surface: &str) -> std::collections::BTreeSet<String> {
        surface.split_whitespace().map(str::to_owned).collect()
    }

    let repo_root = repo_root_for_native_project_tests();
    let facade = std::fs::read_to_string(repo_root.join("src/os/qemu_runner.spl")).unwrap();
    let expected = [
        ("os._QemuRunner.runner_targets.", "qemu_default_arch qemu_default_arch_from_facts_v1 _MULTIARCH_RESULT_ROOT _OS_BUILD_DEFAULT_TIMEOUT_MS _OS_BUILD_DEFAULT_LOG_MODE _parse_timeout_ms _os_build_timeout_ms _normalize_os_log_mode _os_build_log_mode _os_build_backend_for_target default_os_build_backend_for_target _now_ms _result_arch_slug _result_arch_dir _smoke_result_path _smoke_serial_log_path _smoke_serial_sample_path _bootstrap_result_path _native_build_failure_log_path _json_bool _escape_json _status_text _loader_name_for_arch _backend_title_case _platform_name_for_arch _image_path_for_target _ensure_result_dir _smoke_result_body _bootstrap_result_body _write_smoke_result _write_bootstrap_result _write_native_build_failure_log _tail_lines native_build_prerequisite_hint _print_native_build_failure_hint is_qemu_success OsTarget QemuRunOptions qemu_run_options_default qemu_run_options_debug_gui qemu_run_options_headless _qemu_command_binary _lane_to_target catalog_os_target simpleos_platform_arch get_target get_qemu_target get_gui_target get_gpu_test_target get_tools_test_target get_fs_test_target get_browser_soft_target get_browser_probe_target get_desktop_browser_target get_desktop_gui_target get_ssh_live_target get_toolchain_vfs_probe_target get_ssh_x25519_probe_target get_desktop_probe_target get_wm_simple_web_check_target get_arm64_wm_qemu_target get_riscv64_ssh_live_target"),
        ("os._QemuRunner.scenario_catalog.", "test_os run_all_architectures test_all_architectures QemuScenario scenario_lane_kind _acceptance_lane_scenario _scenario_from_target _arm_fs_exec_platform_name _riscv_fs_exec_platform_name _arm_fs_exec_scenario _riscv_fs_exec_target _riscv_fs_exec_scenario _desktop_disk_scenario_target _is_desktop_disk_scenario_name _desktop_disk_scenario_target_direct _desktop_scenario_timeout_ms _ensure_desktop_scenario_media scenario_rv64_base scenario_rv64_dtb_pci scenario_rv64_ssh scenario_rv64_x25519_probe scenario_x64_pci_lab scenario_x64_nvme scenario_x64_net_user scenario_x64_ssh scenario_x64_toolchain_vfs_probe scenario_x64_q35_pure_nvme_perf scenario_x64_gpu_2d scenario_x64_gui scenario_x64_gui_tablet scenario_x64_wm_input_test scenario_x64_wm_simple_web_check scenario_x64_nvme_fat32 scenario_arm64_virtio_fat32_smf scenario_arm64_wm_ramfb scenario_arm32_virtio_fat32_smf scenario_riscv64_virtio_fat32_smf scenario_riscv32_virtio_fat32_smf scenario_riscv64_hosted scenario_x64_full_stack scenario_x64_desktop_test arm_fs_exec_disk_image_path arm_fs_exec_kernel_bin_path _arm_virtio_blk_exec_disk_args riscv_fs_exec_disk_image_path _riscv_virtio_blk_exec_disk_args ovmf_code_candidates ovmf_code_path desktop_uefi_bootloader_candidates desktop_uefi_bootloader_path desktop_uefi_disk_image_path desktop_uefi_esp_dir_path desktop_uefi_boot_media_ready _x64_desktop_uefi_args scenario_x64_desktop_uefi get_all_scenarios get_scenario scenario_exists scenario_by_name_direct _arm_fs_exec_scenario_name _riscv_fs_exec_scenario_name"),
        ("os._QemuRunner.scenario_disks.", "_is_arm_fs_exec_scenario_name _is_arm_fs_exec_scenario _is_riscv_fs_exec_scenario_name _is_riscv_fs_exec_scenario _catalog_platform_name_for_scenario _catalog_lane_for_scenario _catalog_has_lane_for_scenario _catalog_lane_for_scenario_direct _ensure_catalog_scenario_media scenario_target get_arm64_fs_exec_target get_arm32_fs_exec_target get_riscv64_fs_exec_target get_riscv32_fs_exec_target get_riscv64_hosted_target get_riscv64_ssh_live_target get_riscv64_x25519_probe_target _desktop_release_version desktop_release_disk_image_path_in desktop_release_disk_image_path desktop_release_installer_iso_path_in desktop_release_installer_iso_path desktop_disk_image_candidates_in desktop_disk_image_candidates desktop_installer_iso_candidates_in desktop_installer_iso_candidates desktop_disk_image_path_in desktop_disk_image_path desktop_disk_make_script_args desktop_uefi_disk_make_script_args fs_test_disk_image_path _x64_nvme_fs_test_disk_args desktop_installer_iso_path_in desktop_installer_iso_path _x64_nvme_disk_args scenario_x64_desktop_disk scenario_x64_desktop_gui ensure_desktop_disk_image ensure_removable_disk_image desktop_uefi_disk_image_tool_app_validation_command _desktop_uefi_disk_image_has_required_tool_apps ensure_desktop_uefi_boot_image board_bundle_command _board_bundle_expected_artifact _board_bundle_output_path _board_qemu_linked_scenario_name board_lane_test_command ensure_board_bundle test_board_lane test_board ensure_fs_test_disk_image ensure_arm_fs_exec_disk_image"),
        ("os._QemuRunner.scenario_disks.", "_is_arm_fs_exec_scenario_name _is_arm_fs_exec_scenario _is_riscv_fs_exec_scenario_name _is_riscv_fs_exec_scenario _catalog_platform_name_for_scenario _catalog_lane_for_scenario _catalog_has_lane_for_scenario _catalog_lane_for_scenario_direct _ensure_catalog_scenario_media scenario_target get_arm64_fs_exec_target get_arm32_fs_exec_target get_riscv64_fs_exec_target get_riscv32_fs_exec_target get_riscv64_hosted_target get_riscv64_ssh_live_target get_riscv64_x25519_probe_target _desktop_release_version desktop_release_disk_image_path_in desktop_release_disk_image_path desktop_release_installer_iso_path_in desktop_release_installer_iso_path desktop_disk_image_candidates_in desktop_disk_image_candidates desktop_installer_iso_candidates_in desktop_installer_iso_candidates desktop_disk_image_path_in desktop_disk_image_path desktop_disk_make_script_args desktop_uefi_disk_make_script_args fs_test_disk_image_path _x64_nvme_fs_test_disk_args desktop_installer_iso_path_in desktop_installer_iso_path _x64_nvme_disk_args scenario_x64_desktop_disk scenario_x64_desktop_gui ensure_desktop_disk_image ensure_removable_disk_image desktop_uefi_disk_image_tool_app_validation_command _desktop_uefi_disk_image_has_required_tool_apps ensure_desktop_uefi_boot_image board_bundle_command _board_bundle_expected_artifact _board_bundle_output_path _board_qemu_linked_scenario_name board_lane_test_command ensure_board_bundle test_board_lane test_board ensure_fs_test_disk_image ensure_arm_fs_exec_disk_image"),
        ("os._QemuRunner.scenario_exec.", "run_scenario_sealed_v1 scenario_sealed_run_supported_v1 ensure_riscv_fs_exec_disk_image _fs_test_disk_image_has_required_fixtures _ensure_catalog_fs_exec_disk_image _catalog_fs_exec_disk_image_has_required_smf _staged_tool_app_smf_name _native_tool_version_path _native_tool_version_pattern _native_tool_pipeline_path _native_tool_pipeline_pattern _catalog_lane_disk_image_has_required_staged_apps _arm_fs_exec_disk_image_has_required_smf _riscv_fs_exec_disk_image_has_required_smf ensure_arm_fs_exec_kernel_binary scenario_kernel_path _desktop_disk_image_has_required_manifests build_scenario_command build_scenario_command_headless _build_scenario_command_impl build_scenario run_scenario run_scenario_headless _run_scenario_impl test_scenario scenario_qemu_exit_success arm64_wm_ramfb_serial_log_path arm_fs_exec_required_marker_fragments riscv64_hosted_required_marker_fragments arm64_wm_ramfb_required_marker_fragments _scenario_required_marker_fragments _scenario_uses_catalog_completion_contract _scenario_serial_accepts_completion _scenario_serial_accepts_completion_with_optional_protection fs_exec_lane_name_rejects_resident_fallback qemu_scenario_serial_acceptance_reason qemu_scenario_serial_accepts_completion _print_scenario_missing_markers qemu_protection_serial_reason qemu_protection_serial_accepts_hardening qemu_scenario_protection_board_id qemu_scenario_protection_serial_reason qemu_scenario_protection_serial_accepts_hardening scenario_test_timeout_ms ensure_scenario_media boot_disk_image_serial"),
    ];
    for (owner, historical_surface) in expected {
        assert_eq!(
            explicit_names(&facade, owner),
            names(historical_surface),
            "public facade parity changed for {owner}"
        );
    }
}

#[test]
fn terminal_facades_use_canonical_cli_contract_and_explicit_qemu_owner_scc() {
    let repo_root = repo_root_for_native_project_tests();
    let cli = std::fs::read_to_string(repo_root.join("src/app/io/cli_compile.spl")).unwrap();
    let canonical = std::fs::read_to_string(repo_root.join("src/app/io/_CliCompile/compile_targets.spl")).unwrap();
    assert!(cli.contains("export use app.io._CliCompile.compile_targets.{cli_native_build}"));
    assert!(!cli.contains("app.io._CliCompile.native_build"));
    for contract_marker in [
        "cli_native_build_option_error(args)",
        "--emit-archive",
        "--parse-shard=",
        "cli_native_build_resolve_output",
    ] {
        assert!(
            canonical.contains(contract_marker),
            "canonical CLI owner lost {contract_marker}"
        );
    }

    // These five files are one real ownership SCC: target constructors use
    // disk helpers, catalog selection prepares media, and media preparation
    // can invoke scenario execution. Spell the SCC with physical imports so
    // entry closure never needs the public facade as an internal back-edge.
    let owners = [
        "runner_targets",
        "os_build_run",
        "scenario_catalog",
        "scenario_disks",
        "scenario_exec",
    ];
    for owner in owners {
        let source = std::fs::read_to_string(repo_root.join(format!("src/os/_QemuRunner/{owner}.spl"))).unwrap();
        assert!(!source.contains("use os.qemu_runner"), "{owner} imports its facade");
        for dependency in owners.into_iter().filter(|dependency| *dependency != owner) {
            assert!(
                source.contains(&format!("use os._QemuRunner.{dependency}.*")),
                "QEMU owner SCC edge {owner} -> {dependency} is implicit or missing"
            );
        }
    }
}

#[test]
fn entry_closure_resolver_reaches_terminal_facade_owners_only_when_routed() {
    let repo_root = repo_root_for_native_project_tests();
    let source_root = repo_root.join("src");
    let resolved = |entry: &str| {
        NativeProjectBuilder::new(repo_root.clone(), repo_root.join("build/test-terminal-facade"))
            .config(NativeBuildConfig {
                entry_closure: true,
                ..NativeBuildConfig::default()
            })
            .source_dir(source_root.clone())
            .entry_file(repo_root.join(entry))
            .discover_files()
            .unwrap()
    };

    let cli_files = resolved("src/app/io/cli_compile.spl");
    assert!(cli_files
        .iter()
        .any(|path| { path.ends_with("src/app/io/_CliCompile/compile_targets.spl") }));
    assert!(!cli_files
        .iter()
        .any(|path| path.ends_with("src/app/io/_CliCompile/native_build.spl")));

    let qemu_files = resolved("src/os/qemu_runner.spl");
    for relative in [
        "src/os/_QemuRunner/scenario_catalog.spl",
        "src/os/_QemuRunner/scenario_exec.spl",
        "src/os/_QemuRunner/scenario_disks.spl",
    ] {
        assert!(
            qemu_files.iter().any(|path| path.ends_with(relative)),
            "resolver missed {relative}"
        );
    }
    assert!(!qemu_files
        .iter()
        .any(|path| path.ends_with("src/os/qemu_runner_part4.spl")));
}

#[test]
fn simpleos_entry_closure_compatibility_owners_are_explicit() {
    fn explicit_names(source: &str, marker: &str) -> std::collections::BTreeSet<String> {
        let tail = source.split_once(marker).unwrap().1;
        let body = tail.split_once('{').unwrap().1.split_once('}').unwrap().0;
        body.split(',')
            .map(str::trim)
            .filter(|name| !name.is_empty())
            .map(str::to_owned)
            .collect()
    }
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let facade = std::fs::read_to_string(repo_root.join("src/os/port/simpleos_multiplatform_build.spl")).unwrap();
    let part1 = std::fs::read_to_string(repo_root.join("src/os/port/simpleos_multiplatform_build_part1.spl")).unwrap();
    let part2 = std::fs::read_to_string(repo_root.join("src/os/port/simpleos_multiplatform_build_part2.spl")).unwrap();
    let part3 = std::fs::read_to_string(repo_root.join("src/os/port/simpleos_multiplatform_build_part3.spl")).unwrap();
    let catalog =
        std::fs::read_to_string(repo_root.join("src/os/port/_SimpleosMultiplatformBuild/platform_target_catalog.spl"))
            .unwrap();
    let contracts =
        std::fs::read_to_string(repo_root.join("src/os/port/_SimpleosMultiplatformBuild/build_target_contracts.spl"))
            .unwrap();
    let accessors = std::fs::read_to_string(
        repo_root.join("src/os/port/_SimpleosMultiplatformBuild/platform_target_accessors.spl"),
    )
    .unwrap();
    assert!(part1.contains("build_target_contracts.{") && !part1.contains("build_target_contracts.*"));
    assert!(
        part2.contains("platform_target_catalog.{simpleos_platform_targets}")
            && !part2.contains("platform_target_catalog.*")
    );
    assert!(part3.contains("platform_target_accessors.{") && !part3.contains("platform_target_accessors.*"));
    assert!(!part2.contains("_simpleos_x86_64_platform_target"));
    assert!(!part3.contains("_simpleos_platform_target_index"));
    assert!(catalog.contains("_simpleos_x86_64_platform_target, _simpleos_i686_platform_target"));
    for implementation in [&contracts, &catalog, &accessors] {
        assert!(!implementation.contains("use os.port.simpleos_multiplatform_build.*"));
    }
    assert!(catalog.contains("build_target_contracts.{"));
    assert!(accessors.contains("build_target_contracts.{"));
    assert!(accessors.contains("platform_target_catalog.{simpleos_platform_targets}"));
    assert!(part1.contains("intentionally compatibility-public"));
    assert_eq!(
        explicit_names(&facade, "build_target_contracts."),
        explicit_names(&part1, "build_target_contracts.")
    );
    assert_eq!(
        explicit_names(&facade, "platform_target_catalog."),
        explicit_names(&part2, "platform_target_catalog.")
    );
    assert_eq!(
        explicit_names(&facade, "platform_target_accessors."),
        explicit_names(&part3, "platform_target_accessors.")
    );
}

#[test]
fn pure_simple_lambda_inline_helper_has_both_callers() {
    let lowering = include_str!("../../../../../compiler/50.mir/_MirLoweringExpr/calls_lambda_capture_v1.spl");
    let methods = include_str!("../../../../../compiler/50.mir/_MirLoweringExpr/method_calls_option_result_v1.spl");
    assert!(lowering.contains("me lower_inline_lambda_with_locals("));
    assert!(lowering.contains("self.lower_inline_lambda_with_locals(params, body, arg_locals)"));
    assert!(methods.contains("self.lower_inline_lambda_with_locals(map_params, map_body, [some_val_map])"));
}

#[test]
fn folded_global_scalar_type_calls_keep_mir_lowering_receiver_ownership() {
    let dispatch = include_str!("../../../../../compiler/50.mir/_MirLoweringExpr/expr_field_provenance_v1.spl");
    assert!(dispatch.contains("fn folded_global_scalar_type(constant: MirConstant) -> MirType:"));
    // The helper is module-level (8e84e2fa086): callers resolve it directly,
    // and a `self.` call would look for a method that does not exist.
    assert!(dispatch.contains("= folded_global_scalar_type(constant)"));
    assert!(dispatch.contains("= folded_global_scalar_type(mir_const)"));
    assert!(!dispatch.contains("self.folded_global_scalar_type("));
}

#[test]
fn flattened_decl_env_helper_keeps_a_matching_mir_definition_and_call_target() {
    use crate::codegen::JitCompiler;
    use crate::mir::{lower_to_mir, MirInst};

    let root = repo_root_for_native_project_tests();
    let path = root.join("src/compiler/10.frontend/core/_Ast/decl_nodes.spl");
    let source = std::fs::read_to_string(&path).expect("read declaration owner");
    let mut declaration_parser = simple_parser::Parser::new(&source);
    let declaration_ast = declaration_parser.parse().expect("parse declaration owner");
    assert!(
        declaration_ast.items.iter().any(|item| matches!(item,
            simple_parser::ast::Node::Function(function)
                if function.name == "_env_get_i64" && !function.body.statements.is_empty()
        )),
        "the source declaration owner must retain its private helper spelling"
    );

    // Use the same lenient, project-aware lowering route as `run_file_jit`.
    // Plain `hir::lower` is intentionally stricter and rejects an unrelated
    // list-comprehension in this large owner graph before it reaches the
    // declaration map we are attributing here.
    let mut visited = std::collections::HashSet::new();
    let flattened_ast = crate::pipeline::module_loader::load_module_with_imports(&path, &mut visited)
        .expect("load flattened declaration owner");
    let project_hint = crate::pipeline::native_single_file_project_hint(&path);
    let flattened_hir =
        crate::hir::lower_with_context_lenient_and_project_hint(&flattened_ast, &path, project_hint.as_deref())
            .expect("JIT-compatible HIR lower flattened declaration owner");
    let flattened_mir = lower_to_mir(&flattened_hir).expect("JIT-compatible MIR lower flattened declaration owner");
    assert!(
        flattened_mir
            .functions
            .iter()
            .any(|function| { function.name == "_env_get_i64" && !function.blocks.is_empty() }),
        "flattened JIT MIR must retain the private helper body under its exact spelling"
    );
    let flattened_caller = flattened_mir
        .functions
        .iter()
        .find(|function| function.name == "ast_decl_arena_default")
        .expect("flattened arena-default caller");
    assert!(
        flattened_caller
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|instruction| {
                matches!(instruction, MirInst::Call { target, .. } if target.name() == "_env_get_i64")
            }),
        "flattened caller must target the retained helper by its exact MIR definition name"
    );

    // Pair the actual flattened-map inspection with a small executable fixture
    // that compares the private free helper with an ordinary free helper and
    // proves that its real `rt_env_get_i64` provider resolves in the JIT.
    let source = r#"
@unsafe(reason: "test runtime ABI", capabilities: [ffi])
extern fn rt_env_get_i64(key: text, default_value: i64) -> i64

fn _sffi_env_get_i64(key: text, default_value: i64) -> i64:
    unsafe(capabilities: [ffi]):
        rt_env_get_i64(key, default_value)

fn known_good_free_helper(value: i64) -> i64:
    value + 1

fn probe_private_env_helper() -> i64:
    _sffi_env_get_i64("SIMPLE_JIT_PRIVATE_HELPER_TEST_ABSENT", 41) + known_good_free_helper(0)
"#;
    let mut parser = simple_parser::Parser::new(source);
    let ast = parser.parse().expect("parse helper resolution fixture");
    let hir = crate::hir::lower(&ast).expect("HIR lower helper resolution fixture");
    let mir = lower_to_mir(&hir).expect("MIR lower flattened declaration module");

    assert!(
        mir.functions
            .iter()
            .any(|function| function.name == "_sffi_env_get_i64" && !function.blocks.is_empty()),
        "MIR must retain the private helper body under its exact spelling"
    );
    let caller = mir
        .functions
        .iter()
        .find(|function| function.name == "probe_private_env_helper")
        .expect("private helper caller");
    assert!(
        caller
            .blocks
            .iter()
            .flat_map(|block| &block.instructions)
            .any(|instruction| {
                matches!(instruction, MirInst::Call { target, .. } if target.name() == "_sffi_env_get_i64")
            }),
        "the caller must target the retained helper by its exact MIR definition name"
    );
    assert!(
        mir.extern_fn_names.iter().any(|name| name == "rt_env_get_i64"),
        "the helper's real runtime provider must remain the registered rt_env_get_i64 extern"
    );
    assert!(
        !mir.extern_fn_names.iter().any(|name| name == "sffi_env_get_i64"),
        "the helper itself must not become a bare external import"
    );

    let mut jit = JitCompiler::new_static().expect("create static JIT");
    jit.compile_module(&mir)
        .expect("private helper must resolve locally while rt_env_get_i64 resolves through runtime provider");
    let result = unsafe { jit.call_i64_void("probe_private_env_helper") }.expect("call private helper fixture");
    assert_eq!(result, 42, "private helper and known-good helper must both execute");
}

#[test]
fn enum_runtime_identity_qualification_preserves_builtins_and_custom_shadows() {
    use crate::hir::{HirType, TypeId};
    use crate::mir::{BlockId, MirFunction, MirInst, MirModule, MirPattern};
    use simple_parser::Visibility;

    let mut mir = MirModule::new();
    mir.type_registry.register_named(
        "Result".to_string(),
        HirType::Enum {
            name: "Result".to_string(),
            variants: vec![("Same".to_string(), None)],
            generic_params: vec![],
            is_generic_template: false,
            type_bindings: std::collections::HashMap::new(),
        },
    );
    mir.local_globals.insert("Result".to_string());
    let mut function = MirFunction::new("probe".to_string(), TypeId::I64, Visibility::Private);
    let unit = function.new_vreg();
    let matched = function.new_vreg();
    let block = function.block_mut(BlockId(0)).unwrap();
    block.instructions.push(MirInst::EnumUnit {
        dest: unit,
        enum_name: "Result".to_string(),
        variant_name: "Same".to_string(),
        discriminant: simple_runtime::value::hash_variant_discriminant("Same"),
    });
    block.instructions.push(MirInst::PatternTest {
        dest: matched,
        subject: unit,
        pattern: MirPattern::Variant {
            enum_name: "Option".to_string(),
            variant_name: "None".to_string(),
            discriminant: simple_runtime::value::hash_variant_discriminant("None"),
            payload: None,
        },
    });
    mir.functions.push(function);

    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();

    let block = &mir.functions[0].blocks[0];
    assert!(matches!(
        &block.instructions[0],
        MirInst::EnumUnit { enum_name, .. } if enum_name == "pkg.owner.Result"
    ));
    assert!(matches!(
        &block.instructions[1],
        MirInst::PatternTest { pattern: MirPattern::Variant { enum_name, .. }, .. }
            if enum_name == "Option"
    ));
}

#[test]
fn enum_runtime_identity_uses_unique_global_enum_suffix() {
    use crate::hir::TypeId;
    use crate::mir::{BlockId, MirFunction, MirInst, MirModule};
    use simple_parser::Visibility;

    let mut mir = MirModule::new();
    let mut function = MirFunction::new("probe".to_string(), TypeId::I64, Visibility::Private);
    let dest = function.new_vreg();
    function
        .block_mut(BlockId(0))
        .unwrap()
        .instructions
        .push(MirInst::EnumUnit {
            dest,
            enum_name: "FixConfidence".to_string(),
            variant_name: "Safe".to_string(),
            discriminant: simple_runtime::value::hash_variant_discriminant("Safe"),
        });
    mir.functions.push(function);

    let runtime_names = std::collections::HashMap::from([(
        "compiler__common__diagnostics__diagnostic_v1__FixConfidence".to_string(),
        "compiler.common.diagnostics.diagnostic_v1.FixConfidence".to_string(),
    )]);
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "consumer",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &runtime_names,
    )
    .unwrap();

    assert!(matches!(
        &mir.functions[0].blocks[0].instructions[0],
        MirInst::EnumUnit { enum_name, .. }
            if enum_name == "compiler.common.diagnostics.diagnostic_v1.FixConfidence"
    ));
}

#[test]
fn enum_runtime_identity_preserves_unlisted_external_owner() {
    use crate::hir::TypeId;
    use crate::mir::{BlockId, MirFunction, MirInst, MirModule};
    use simple_parser::Visibility;

    let mut mir = MirModule::new();
    let mut function = MirFunction::new("probe".to_string(), TypeId::I64, Visibility::Private);
    let dest = function.new_vreg();
    function
        .block_mut(BlockId(0))
        .unwrap()
        .instructions
        .push(MirInst::EnumUnit {
            dest,
            enum_name: "ByteOrder".to_string(),
            variant_name: "LittleEndian".to_string(),
            discriminant: simple_runtime::value::hash_variant_discriminant("LittleEndian"),
        });
    mir.functions.push(function);

    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "consumer",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();

    assert!(matches!(
        &mir.functions[0].blocks[0].instructions[0],
        MirInst::EnumUnit { enum_name, .. } if enum_name == "ByteOrder"
    ));
}

/// Site 18 (macOS Stage 2, 2026-09-13): HIR folds the enum-id argument of
/// `rt_enum_check_variant` into an integer from the BARE enum name, while the
/// constructor's `EnumUnit` name is qualified by `qualify_enum_runtime_names`.
/// The check therefore expected `hash("Mixed")` against a value stamped
/// `hash("pkg.owner.Mixed")`, every arm failed and the match fell to its last
/// arm -- `BackendKind.to_text()` returned the wrong text and the K1 backend
/// table validator refused the Stage 2 composition. Both sides must agree.
fn enum_match_check_ids_after_qualify(module_name: &str) -> (Vec<i64>, Vec<String>) {
    use crate::mir::MirInst;

    let source = "enum Mixed:\n    A\n    B\n    Custom(text)\n\nfn pick(m: Mixed) -> i64:\n    match m:\n        case A: 10\n        case B: 20\n        case Custom(_): 30\n\nfn build() -> Mixed:\n    Mixed.B\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let lowered = crate::hir::Lowerer::new().lower_module(&ast).expect("enum match module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("enum match module should reach MIR");
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        module_name,
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();

    let mut check_ids = Vec::new();
    let mut ctor_names = Vec::new();
    for func in &mir.functions {
        let mut const_ints = std::collections::HashMap::new();
        for block in &func.blocks {
            for inst in &block.instructions {
                if let MirInst::ConstInt { dest, value } = inst {
                    const_ints.insert(*dest, *value);
                }
            }
        }
        for block in &func.blocks {
            for inst in &block.instructions {
                match inst {
                    MirInst::Call { target, args, .. } if target.name() == "rt_enum_check_variant" => {
                        check_ids.push(const_ints[&args[1]]);
                    }
                    MirInst::EnumUnit { enum_name, .. } => ctor_names.push(enum_name.clone()),
                    _ => {}
                }
            }
        }
    }
    assert!(!check_ids.is_empty(), "expected rt_enum_check_variant calls in the lowered match");
    assert!(!ctor_names.is_empty(), "expected an EnumUnit constructor");
    (check_ids, ctor_names)
}

#[test]
fn enum_match_check_id_is_qualified_like_its_constructor() {
    let qualified = crate::codegen::shared::enum_runtime_type_id("pkg.owner.Mixed");
    let (check_ids, ctor_names) = enum_match_check_ids_after_qualify("pkg.owner");
    assert!(ctor_names.iter().all(|name| name == "pkg.owner.Mixed"), "{ctor_names:?}");
    assert!(
        check_ids.iter().all(|&id| id == i64::from(qualified)),
        "check ids {check_ids:?} must equal the qualified ctor id {qualified}"
    );
}

#[test]
fn enum_match_check_id_stays_bare_without_a_module_name() {
    let bare = crate::codegen::shared::enum_runtime_type_id("Mixed");
    let (check_ids, ctor_names) = enum_match_check_ids_after_qualify("");
    assert!(ctor_names.iter().all(|name| name == "Mixed"), "{ctor_names:?}");
    assert!(check_ids.iter().all(|&id| id == i64::from(bare)), "{check_ids:?} vs {bare}");
}

#[test]
fn enum_runtime_identity_collision_is_reported_before_codegen() {
    let root = std::path::PathBuf::from("/tmp/enum-runtime-identity/src");
    let file_sources = vec![(
        root.join("collision.spl"),
        "enum Type175882:\n    Same\n\nenum Type255081:\n    Same\n".to_string(),
    )];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&root), &root);
    assert_eq!(
        result.enum_runtime_collision.as_deref(),
        Some("enum runtime ID collision: 'collision.Type175882' and 'collision.Type255081'")
    );

    use crate::hir::HirType;
    let mut mir = crate::mir::MirModule::new();
    for name in ["Type175882", "Type255081"] {
        mir.type_registry.register_named(
            name.to_string(),
            HirType::Enum {
                name: name.to_string(),
                variants: vec![],
                generic_params: vec![],
                is_generic_template: false,
                type_bindings: std::collections::HashMap::new(),
            },
        );
        mir.local_globals.insert(name.to_string());
    }
    let collision = super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "collision",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap_err();
    assert_eq!(
        collision,
        "enum runtime ID collision: 'collision.Type175882' and 'collision.Type255081'"
    );

    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();
    std::fs::write(source_dir.join("collision.spl"), &file_sources[0].1).unwrap();
    let error = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("out"))
        .config(NativeBuildConfig {
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(source_dir)
        .build()
        .unwrap_err();
    assert_eq!(
        error,
        "enum runtime ID collision: 'collision.Type175882' and 'collision.Type255081'"
    );
}

#[test]
fn dim_solver_unit_result_constructor_has_unit_payload() {
    let source = include_str!("../../../../../compiler/30.types/dim_constraints.spl");
    assert!(!source.lines().any(|line| line.trim() == "Ok()"));
}

#[test]
fn test_llvm_project_path_propagates_import_function_arities() {
    let compiler = include_str!("compiler.rs");
    assert!(
        compiler.contains(
            "llvm.set_import_map(imports.import_map.clone());\n            llvm.set_fn_arities(imports.fn_arities.clone());"
        ),
        "LLVM project compilation must install discovered function arities before codegen"
    );
}

fn simd_tier_env_lock() -> &'static Mutex<()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
}

fn process_dir_lock() -> &'static Mutex<()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
}

#[test]
fn native_project_extra_link_objects_use_platform_path_list_semantics() {
    let joined = std::env::join_paths(["provider-a", "provider-b"]).expect("join provider paths");
    assert_eq!(
        split_extra_link_objects(&joined),
        vec![PathBuf::from("provider-a"), PathBuf::from("provider-b")]
    );
}

#[test]
fn native_project_extra_link_objects_reject_missing_provider() {
    let missing = PathBuf::from("/definitely/missing/simple-provider");
    let error = validate_extra_link_objects(vec![missing]).expect_err("missing provider must fail closed");
    assert!(error.contains("missing or not a file"));
}

#[cfg(not(target_os = "windows"))]
#[test]
fn native_project_extra_provider_resolves_symbol_and_suppresses_stub() {
    let temp = tempfile::tempdir().unwrap();
    let provider_c = temp.path().join("provider.c");
    let provider = temp.path().join(if cfg!(target_os = "macos") {
        "libprovider.dylib"
    } else {
        "libprovider.so"
    });
    let consumer_c = temp.path().join("consumer.c");
    let consumer_o = temp.path().join("consumer.o");
    let output = temp.path().join("provider-probe");
    std::fs::write(&provider_c, "long external_provider_value(void) { return 42; }\n").unwrap();
    std::fs::write(
        &consumer_c,
        "extern long external_provider_value(void);\nint main(void) { return external_provider_value() == 42 ? 0 : 1; }\n",
    )
    .unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let mut provider_build = std::process::Command::new(&cc);
    if cfg!(target_os = "macos") {
        provider_build
            .arg("-dynamiclib")
            .arg("-Wl,-install_name,@rpath/libprovider.dylib");
    } else {
        provider_build
            .args(["-shared", "-fPIC"])
            .arg("-Wl,-soname,libprovider.so");
    }
    assert!(provider_build
        .arg(&provider_c)
        .arg("-o")
        .arg(&provider)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-fPIC"])
        .arg(&consumer_c)
        .arg("-o")
        .arg(&consumer_o)
        .status()
        .unwrap()
        .success());

    let mut link = std::process::Command::new(&cc);
    link.arg(&consumer_o).arg("-o").arg(&output);
    add_extra_link_objects(&mut link, std::slice::from_ref(&provider));
    assert!(link.status().unwrap().success());
    assert!(std::process::Command::new(&output).status().unwrap().success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };
    let stub = super::stubs::generate_stub_object(temp.path(), &[consumer_o], &output, &[provider.as_path()], &imports)
        .unwrap();
    let symbols = std::process::Command::new("nm").arg("-g").arg(stub).output().unwrap();
    assert!(symbols.status.success());
    assert!(!String::from_utf8_lossy(&symbols.stdout).contains("external_provider_value"));
}

fn archive_members(path: &Path) -> Option<Vec<String>> {
    let tool = find_archive_tool().ok()?;
    let output = archive_list_command(&tool, path).output().ok()?;
    if !output.status.success() {
        return None;
    }
    Some(
        String::from_utf8_lossy(&output.stdout)
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .map(ToOwned::to_owned)
            .collect(),
    )
}

fn command_args(command: &std::process::Command) -> Vec<String> {
    command
        .get_args()
        .map(|arg| arg.to_string_lossy().into_owned())
        .collect()
}

#[test]
fn native_object_staging_survives_cache_clean() {
    let root = tempfile::tempdir().unwrap();
    let cache_base_dir = root.path().join("native-cache");
    let cache_dir = cache_base_dir.join("aarch64-unknown-linux-gnu");
    fs::create_dir_all(&cache_dir).unwrap();
    fs::write(cache_dir.join("stale"), b"stale").unwrap();
    fs::remove_dir_all(&cache_base_dir).unwrap();

    let staging = native_object_staging_dir(&cache_base_dir, &cache_dir).unwrap();
    let object = staging.path().join("mod_0.o");
    fs::write(&object, b"object").unwrap();
    assert!(cache_dir.is_dir());
    fs::remove_dir_all(&cache_base_dir).unwrap();

    assert!(!staging.path().starts_with(&cache_base_dir));
    assert_eq!(staging.path().parent(), Some(root.path()));
    assert_eq!(fs::read(object).unwrap(), b"object");
}

#[test]
fn msvc_lib_archive_commands_use_native_argument_forms() {
    let archive = PathBuf::from("out.lib");
    let objects = vec![PathBuf::from("one.obj"), PathBuf::from("two.obj")];

    let create = archive_create_command("/opt/msvc/lib.exe", &archive, &objects, false, true);
    assert_eq!(command_args(&create), ["/NOLOGO", "/OUT:out.lib", "one.obj", "two.obj"]);

    let append = archive_create_command("lib", &archive, &objects[..1], true, false);
    assert_eq!(command_args(&append), ["/NOLOGO", "/OUT:out.lib", "out.lib", "one.obj"]);

    let list = archive_list_command("lib.exe", &archive);
    assert_eq!(command_args(&list), ["/NOLOGO", "/LIST", "out.lib"]);
}

#[test]
fn llvm_ar_archive_commands_keep_gnu_argument_forms() {
    let archive = PathBuf::from("libout.a");
    let objects = vec![PathBuf::from("one.o")];

    let create = archive_create_command("llvm-ar", &archive, &objects, false, true);
    assert_eq!(command_args(&create), ["rcsD", "libout.a", "one.o"]);

    let append = archive_create_command("llvm-ar", &archive, &objects, true, false);
    assert_eq!(command_args(&append), ["rs", "libout.a", "one.o"]);

    let list = archive_list_command("llvm-ar", &archive);
    assert_eq!(command_args(&list), ["t", "libout.a"]);
}

#[test]
fn archive_batches_keep_long_windows_object_paths_within_command_line_limit() {
    let archive = PathBuf::from("D:/cache/native-objects/output/libspl_objects.a");
    let objects: Vec<PathBuf> = (0..430)
        .map(|index| PathBuf::from(format!(
            "D:/cache/compiler-tools/stage2/very-long-producer-sha/very-long-closure-sha/native-objects/object_{index:04}_{}.obj",
            "segment".repeat(14)
        )))
        .collect();
    let batches = super::linker::archive_object_batches("lib.exe", &archive, &objects).unwrap();
    assert!(batches.len() > 3, "long absolute paths must be split by length");
    assert_eq!(batches.iter().map(|batch| batch.len()).sum::<usize>(), objects.len());
    for (index, batch) in batches.iter().enumerate() {
        assert!(!batch.is_empty());
        let command = archive_create_command("lib.exe", &archive, batch, index > 0, false);
        let budget = super::linker::archive_arg_budget(command.get_program())
            + command.get_args().map(super::linker::archive_arg_budget).sum::<usize>();
        assert!(budget <= super::linker::ARCHIVE_BATCH_ARG_LIMIT);
    }
}

#[test]
fn archive_batch_rejects_an_object_path_too_long_for_one_command() {
    let object = PathBuf::from("x".repeat(super::linker::ARCHIVE_BATCH_ARG_LIMIT));
    let error = super::linker::archive_object_batches("lib.exe", Path::new("out.lib"), &[object])
        .unwrap_err();
    assert!(error.contains("archive object path exceeds Windows command-line budget"));
}

fn test_host_object_extension() -> &'static str {
    #[cfg(target_os = "windows")]
    {
        "obj"
    }
    #[cfg(not(target_os = "windows"))]
    {
        "o"
    }
}

#[test]
fn hosted_freebsd_cross_target_build_fails_closed() {
    use simple_common::target::{Target, TargetArch, TargetOS};

    let arch = if TargetArch::host() == TargetArch::X86_64 {
        TargetArch::Aarch64
    } else {
        TargetArch::X86_64
    };
    for emit_archive in [false, true] {
        let config = NativeBuildConfig {
            target: Some(Target::new(arch, TargetOS::FreeBSD)),
            emit_archive,
            ..Default::default()
        };
        let error = NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/tool"))
            .config(config)
            .build()
            .unwrap_err();

        assert_eq!(
            error,
            "cross-target FreeBSD executable and archive builds are unsupported without a FreeBSD toolchain and sysroot; build on FreeBSD or emit an object instead"
        );
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn build_compiler_backfill_test_archive_with_sections(
    root: &Path,
    name: &str,
    sources: &[&str],
    split_sections: bool,
) -> PathBuf {
    let mut objects = Vec::new();
    for (index, source) in sources.iter().enumerate() {
        let source_path = root.join(format!("{name}_{index}.c"));
        let object_path = root.join(format!("{name}_{index}.o"));
        std::fs::write(&source_path, source).unwrap();
        let mut cmd = std::process::Command::new(find_c_compiler());
        cmd.arg("-c");
        if split_sections {
            cmd.args(["-ffunction-sections", "-fdata-sections"]);
        }
        assert!(cmd
            .arg(&source_path)
            .arg("-o")
            .arg(&object_path)
            .status()
            .unwrap()
            .success());
        objects.push(object_path);
    }
    let archive = root.join(format!("lib{name}.a"));
    let tool = find_archive_tool().unwrap();
    assert!(archive_create_command(&tool, &archive, &objects, false, false)
        .status()
        .unwrap()
        .success());
    archive
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn build_compiler_backfill_test_archive(root: &Path, name: &str, sources: &[&str]) -> PathBuf {
    build_compiler_backfill_test_archive_with_sections(root, name, sources, true)
}

#[cfg(target_os = "linux")]
fn build_host_gpu_runtime_authority(root: &Path) -> (PathBuf, PathBuf) {
    std::fs::create_dir_all(root).unwrap();
    let definitions = simple_common::RUNTIME_SYMBOL_NAMES
        .iter()
        .filter(|symbol| symbol.starts_with("rt_host_gpu_queue_"))
        .map(|symbol| format!("void {symbol}(void) {{}}\n"))
        .collect::<String>();
    let archive = build_compiler_backfill_test_archive(root, "simple_runtime", &[definitions.as_str()]);
    let hosted = root.join("libspl_hosted_runtime-contract.rlib");
    std::fs::write(&hosted, b"hosted-runtime-contract").unwrap();
    (archive, hosted)
}

/// LIM-010: every stripping failure must explain itself, tagged, in Display.
/// The link path formats this error into a user-facing message; the old `{:?}`
/// form printed bare variant names and never mentioned the Stage 3 segfault.
#[test]
fn strip_error_display_is_tagged_and_actionable() {
    use super::tools::StripError;

    let cases = [
        StripError::ObjcopyNotFound,
        StripError::ObjcopyFailed {
            exit_code: Some(1),
            stderr: "objcopy: bad archive".to_string(),
        },
        StripError::VerificationFailed {
            sections: vec![".init_array".to_string()],
        },
    ];
    for err in &cases {
        let rendered = err.to_string();
        assert!(rendered.contains("LIM-010"), "untagged diagnostic: {rendered}");
        // Not merely the debug form: Display must add prose beyond the variant name.
        assert!(
            rendered.len() > format!("{err:?}").len(),
            "Display adds no explanation over Debug: {rendered}"
        );
    }
    assert!(StripError::ObjcopyNotFound.to_string().contains("objcopy"));
    assert!(StripError::VerificationFailed {
        sections: vec![".init_array".to_string()],
    }
    .to_string()
    .contains(".init_array"));
}

/// LIM-010 post-condition, driven for real: an archive that still carries
/// `.init_array` must be REJECTED, and a stripped one must come back
/// `Verified` — not `Unverifiable`, which is the "we did not actually check"
/// value that used to be indistinguishable from success.
#[cfg(target_os = "linux")]
#[test]
fn verify_stripped_archive_rejects_remaining_constructor_sections() {
    use super::tools::{strip_llvm_constructors, verify_stripped_archive, StripError, VerifyOutcome};

    let temp = tempfile::tempdir().unwrap();
    let archive = build_compiler_backfill_test_archive(
        temp.path(),
        "verify_post_condition",
        &[r#"
__attribute__((constructor)) static void llvm_style_ctor(void) {}
"#],
    );

    // Pre-strip: the post-condition must FAIL, and say which section survived.
    match verify_stripped_archive(&archive) {
        Err(StripError::VerificationFailed { sections }) => {
            assert!(
                sections.iter().any(|s| s == ".init_array"),
                "expected .init_array among {sections:?}"
            );
            assert!(
                StripError::VerificationFailed { sections }
                    .to_string()
                    .contains("LIM-010"),
                "post-condition failure is untagged"
            );
        }
        other => panic!("unstripped archive must fail the LIM-010 post-condition, got {other:?}"),
    }

    // Post-strip: genuinely verified, not merely "assumed".
    let stripped = strip_llvm_constructors(&archive, temp.path()).unwrap();
    assert_eq!(
        verify_stripped_archive(&stripped).unwrap(),
        VerifyOutcome::Verified,
        "a stripped archive on a host with readelf must be VERIFIED, not assumed"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn strip_llvm_constructors_preserves_priority_non_llvm_constructor() {
    let temp = tempfile::tempdir().unwrap();
    let archive = build_compiler_backfill_test_archive(
        temp.path(),
        "constructor_sections",
        &[r#"
__attribute__((constructor)) static void llvm_style_ctor(void) {}
__attribute__((constructor(101))) static void non_llvm_ctor(void) {}
"#],
    );

    let stripped = strip_llvm_constructors(&archive, temp.path()).unwrap();
    let sections = std::process::Command::new("readelf")
        .args(["-SW"])
        .arg(stripped)
        .output()
        .unwrap();
    assert!(sections.status.success());
    let sections = String::from_utf8_lossy(&sections.stdout);
    let names: Vec<&str> = sections.split_whitespace().collect();
    assert!(!names.contains(&".init_array"));
    assert!(names.iter().any(|name| name.starts_with(".init_array.")));
}

#[test]
fn canonical_bootstrap_does_not_force_diagnostic_whole_archive_mode() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap().parent().unwrap().parent().unwrap();
    let script = std::fs::read_to_string(repo_root.join("scripts/bootstrap/bootstrap-from-scratch.sh")).unwrap();

    assert!(!script.contains("SIMPLE_NATIVE_FORCE_WHOLE_ARCHIVE=1"));
}

#[test]
fn simpleos_freestanding_linker_script_defaults_and_overrides() {
    use simple_common::target::{Target, TargetArch, TargetOS};

    let sysroot = Path::new("/tmp/simpleos-sysroot");
    let simpleos = Target::new(TargetArch::X86_64, TargetOS::SimpleOS);
    let linux = Target::new(TargetArch::X86_64, TargetOS::Linux);
    assert_eq!(
        NativeProjectBuilder::resolve_freestanding_linker_script(None, simpleos, sysroot),
        Some(sysroot.join("share/simpleos/simpleos.ld"))
    );
    assert_eq!(
        NativeProjectBuilder::resolve_freestanding_linker_script(Some(Path::new("custom.ld")), simpleos, sysroot),
        Some(PathBuf::from("custom.ld"))
    );
    assert_eq!(
        NativeProjectBuilder::resolve_freestanding_linker_script(None, linux, sysroot),
        None
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_native_all_link_args_include_terminfo() {
    let args = super::tools::terminfo_link_args(simple_common::target::Target::host());
    assert!(args.iter().any(|arg| arg == "-ltinfo"), "terminfo args: {args:?}");
}

fn with_core_c_https_openssl_env<T>(value: Option<&str>, f: impl FnOnce() -> T) -> T {
    let previous = std::env::var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL").ok();
    match value {
        Some(value) => std::env::set_var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL", value),
        None => std::env::remove_var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL"),
    }
    let result = f();
    match previous.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL", value),
        None => std::env::remove_var("SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL"),
    }
    result
}

fn no_stub_fallback_env_lock() -> &'static Mutex<()> {
    static LOCK: OnceLock<Mutex<()>> = OnceLock::new();
    LOCK.get_or_init(|| Mutex::new(()))
}

fn with_simd_tier_env<T>(value: &str, f: impl FnOnce() -> T) -> T {
    let _guard = simd_tier_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let previous = std::env::var("SIMPLE_SIMD_TIER").ok();
    std::env::set_var("SIMPLE_SIMD_TIER", value);
    reset_host_cpu_config_cache_for_tests();
    let result = f();
    reset_host_cpu_config_cache_for_tests();
    match previous.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
        None => std::env::remove_var("SIMPLE_SIMD_TIER"),
    }
    reset_host_cpu_config_cache_for_tests();
    result
}

fn with_simd_envs<T>(simd_tier: Option<&str>, cpu_config_path: Option<&Path>, f: impl FnOnce() -> T) -> T {
    let _guard = simd_tier_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let previous_simd_tier = std::env::var("SIMPLE_SIMD_TIER").ok();
    let previous_cpu_config_path = std::env::var("SIMPLE_CPU_CONFIG_PATH").ok();

    match simd_tier {
        Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
        None => std::env::remove_var("SIMPLE_SIMD_TIER"),
    }

    match cpu_config_path {
        Some(path) => std::env::set_var("SIMPLE_CPU_CONFIG_PATH", path),
        None => std::env::remove_var("SIMPLE_CPU_CONFIG_PATH"),
    }

    reset_host_cpu_config_cache_for_tests();
    let result = f();
    reset_host_cpu_config_cache_for_tests();

    match previous_simd_tier.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_SIMD_TIER", value),
        None => std::env::remove_var("SIMPLE_SIMD_TIER"),
    }

    match previous_cpu_config_path.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_CPU_CONFIG_PATH", value),
        None => std::env::remove_var("SIMPLE_CPU_CONFIG_PATH"),
    }
    reset_host_cpu_config_cache_for_tests();

    result
}

fn render_string_list(values: &[String]) -> String {
    format!(
        "[{}]",
        values
            .iter()
            .map(|value| format!("\"{value}\""))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn render_tier_list(values: &[SimdTier]) -> String {
    format!(
        "[{}]",
        values
            .iter()
            .map(|value| format!("\"{}\"", value.as_str()))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn instruction_sets_for_tier(tier: SimdTier) -> &'static [&'static str] {
    match tier {
        SimdTier::Scalar => &[],
        SimdTier::X86_64Sse2 => &["sse2"],
        SimdTier::X86_64Avx2 => &["sse2", "avx2"],
        SimdTier::X86_64Avx512 => &["sse2", "avx2", "avx512f"],
        SimdTier::Aarch64Neon => &["neon"],
        SimdTier::Aarch64Sve => &["neon", "sve"],
        SimdTier::Aarch64Sve2 => &["neon", "sve", "sve2"],
        SimdTier::Riscv64Rvv => &["rvv"],
        SimdTier::Wasm128 => &["wasm128"],
    }
}

fn config_document(base: &HostCpuConfig, enabled_tier: SimdTier) -> String {
    let enabled_instruction_sets = instruction_sets_for_tier(enabled_tier)
        .iter()
        .filter(|instruction_set| {
            base.simple_support
                .instruction_sets
                .iter()
                .any(|supported| supported == **instruction_set)
        })
        .map(|instruction_set| (*instruction_set).to_string())
        .collect::<Vec<_>>();

    format!(
        concat!(
            "version: 1\n",
            "target_triple: \"{}\"\n",
            "generated_by: \"test\"\n",
            "support:\n",
            "    simd_tier: \"{}\"\n",
            "    instruction_sets: {}\n",
            "simple_support:\n",
            "    simd_tier_fallbacks: {}\n",
            "    instruction_sets: {}\n",
            "enabled:\n",
            "    simd_tier: \"{}\"\n",
            "    instruction_sets: {}\n"
        ),
        base.target_triple,
        base.support.simd_tier.as_str(),
        render_string_list(&base.support.instruction_sets),
        render_tier_list(&base.simple_support.simd_tier_fallbacks),
        render_string_list(&base.simple_support.instruction_sets),
        enabled_tier.as_str(),
        render_string_list(&enabled_instruction_sets),
    )
}

fn with_current_dir<T>(dir: &std::path::Path, f: impl FnOnce() -> T) -> T {
    let _guard = process_dir_lock().lock().unwrap_or_else(|e| e.into_inner());
    let previous = std::env::current_dir().unwrap();
    std::env::set_current_dir(dir).unwrap();
    let result = f();
    std::env::set_current_dir(previous).unwrap();
    result
}

#[test]
#[ignore = "debug-only closure probe; not a stable regression test"]
fn debug_os_entry_closure() {
    // Navigate from CARGO_MANIFEST_DIR (compiler/) up to repo root
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    // manifest_dir = .../src/compiler_rust/compiler
    let project_root = manifest_dir
        .parent()
        .unwrap() // src/compiler_rust
        .parent()
        .unwrap() // src
        .parent()
        .unwrap() // repo root
        .to_path_buf();

    let entry = project_root.join("examples/simple_os/arch/x86_64/os_entry.spl");
    if !entry.exists() {
        eprintln!("entry not found at {}", entry.display());
        return;
    }

    let builder = NativeProjectBuilder::new(project_root.clone(), PathBuf::from("/tmp/x"))
        .source_dir(project_root.join("src/os"))
        .entry_file(entry.clone());

    let files = builder.discover_reachable_files_with_sources(&entry).unwrap();
    eprintln!("=== {} files discovered ===", files.len());
    for (p, _) in &files {
        let ps = p.to_string_lossy();
        if ps.contains("shell_app")
            || ps.contains("/vfs")
            || ps.contains("terminal")
            || ps.contains("hello_world")
            || ps.contains("fs_types")
        {
            eprintln!("  {}", p.display());
        }
    }
    panic!("see stderr above");
}

#[test]
fn repo_native_discovery_sources_parse() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    for relative in [
        "src/app/io/_CliCompile/compile_targets.spl",
        "src/lib/common/encoding/sfnt.spl",
        "src/lib/common/encoding/sfnt_glyf.spl",
        "src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font.spl",
    ] {
        let path = repo_root.join(relative);
        let source = std::fs::read_to_string(&path).unwrap();
        simple_parser::Parser::new(&source)
            .parse()
            .unwrap_or_else(|error| panic!("{} {:?}: {error}", path.display(), error.span()));
    }
}

#[test]
fn test_module_prefix_from_path() {
    let source_root = PathBuf::from("/project/src");

    assert_eq!(
        module_prefix_from_path(
            &PathBuf::from("/project/src/compiler/10.frontend/core/lexer.spl"),
            &source_root
        ),
        "compiler__frontend__core__lexer"
    );
    assert_eq!(
        enum_runtime_module_name_from_path(
            &PathBuf::from("/project/src/compiler/10.frontend/core/lexer.spl"),
            &source_root
        ),
        "compiler.10.frontend.core.lexer"
    );

    assert_eq!(
        module_prefix_from_path(&PathBuf::from("/project/src/app/cli/main.spl"), &source_root),
        "app__cli__main"
    );

    assert_eq!(
        module_prefix_from_path(&PathBuf::from("/project/src/lib/common/text.spl"), &source_root),
        "lib__common__text"
    );

    assert_eq!(
        module_prefix_from_path(&PathBuf::from("/project/src/app/ui.render/ansi.spl"), &source_root),
        "app__ui.render__ansi"
    );

    assert_eq!(
        module_prefix_from_path(
            &PathBuf::from("/project/test/01_unit/lib/nogc_async_mut/concurrent_wrappers_spec.spl"),
            &PathBuf::from("/project/test")
        ),
        "m_01_unit__lib__nogc_async_mut__concurrent_wrappers_spec"
    );

    let punctuation_prefix = module_prefix_from_path(
        &PathBuf::from("/private/tmp/simple-main-bootstrap/src/app/heap-global.spl"),
        &PathBuf::from("/unrelated/root"),
    );
    assert_eq!(punctuation_prefix, "app__heap_global");
    assert_eq!(
        module_prefix_from_path(
            &PathBuf::from("/private/tmp/simple-main-bootstrap/examples/tool+kit/naïve@entry.spl"),
            &PathBuf::from("/unrelated/root"),
        ),
        "examples__tool_kit__na_ve_entry"
    );
    assert!(module_init_symbol(Some(&punctuation_prefix))
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || c == '_'));
}

#[test]
fn enum_runtime_names_keep_explicit_source_dir_namespace() {
    let source_root = PathBuf::from("/project/src");
    let source_dirs = vec![
        source_root.join("compiler"),
        source_root.join("app"),
        source_root.join("lib"),
    ];
    let file_sources = vec![
        (
            source_root.join("compiler/10.frontend/probe.spl"),
            "enum CompilerProbe:\n    Ready\n".to_string(),
        ),
        (
            source_root.join("app/tool/probe.spl"),
            "enum AppProbe:\n    Ready\n".to_string(),
        ),
        (
            source_root.join("lib/common/probe.spl"),
            "enum LibProbe:\n    Ready\n".to_string(),
        ),
    ];

    let result = super::imports::build_import_map(&file_sources, &source_dirs, &source_root);
    let names = result
        .enum_runtime_names
        .values()
        .collect::<std::collections::HashSet<_>>();
    for expected in [
        "compiler.10.frontend.probe.CompilerProbe",
        "app.tool.probe.AppProbe",
        "lib.common.probe.LibProbe",
    ] {
        assert!(names.iter().any(|name| name.as_str() == expected), "missing {expected}");
    }
}

#[test]
fn test_native_build_rejects_module_prefix_collision_before_codegen() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src = project_root.join("src");
    let cache = project_root.join("cache");
    std::fs::create_dir_all(&src).unwrap();
    std::fs::create_dir_all(&cache).unwrap();
    let cache_marker = cache.join("must-survive");
    std::fs::write(&cache_marker, "owned cache state").unwrap();
    let dashed = src.join("my-tool.spl");
    let underscored = src.join("my_tool.spl");
    std::fs::write(&dashed, "fn dashed() -> i64: 1\n").unwrap();
    std::fs::write(&underscored, "fn underscored() -> i64: 2\n").unwrap();

    let error = NativeProjectBuilder::new(project_root.clone(), project_root.join("out"))
        .config(NativeBuildConfig {
            cache_dir: Some(cache),
            clean: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src)
        .build()
        .expect_err("sanitized module names must not silently alias");

    assert!(error.contains("native module name collision after path sanitization"));
    assert!(error.contains("my-tool.spl"));
    assert!(error.contains("my_tool.spl"));
    assert!(error.contains("my_tool"));
    assert!(!project_root.join("out").exists());
    assert!(cache_marker.exists(), "collision rejection must precede cache cleanup");
}

/// Regression test: two sibling `--source` roots (e.g. `src/app` and
/// `src/compiler`) must NOT collapse same-named files (`__init__.spl` in each)
/// to the same sanitized module name. Before the fix, `effective_source_root_for`
/// picked the deepest matching source dir as the relativization root, which for a
/// directly-configured root IS the file's own dir -- discarding the very segment
/// (`app` vs `compiler`) that distinguishes the two roots. A single combined root
/// (`src`) covering both subdirectories must keep working exactly as before.
#[test]
fn test_multi_root_sibling_dirs_do_not_collide_on_module_prefix() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src = project_root.join("src");
    let app_dir = src.join("app");
    let compiler_dir = src.join("compiler");
    std::fs::create_dir_all(&app_dir).unwrap();
    std::fs::create_dir_all(&compiler_dir).unwrap();
    let app_init = app_dir.join("__init__.spl");
    let compiler_init = compiler_dir.join("__init__.spl");
    std::fs::write(&app_init, "fn main():\n    pass\n").unwrap();
    std::fs::write(&compiler_init, "fn helper() -> i64:\n    return 1\n").unwrap();

    // Single combined root: unaffected by this fix (only one valid source dir).
    let single_root_builder =
        NativeProjectBuilder::new(project_root.clone(), project_root.join("out")).source_dir(src.clone());
    assert_eq!(single_root_builder.effective_source_root_for(&app_init), src);
    assert_eq!(single_root_builder.effective_source_root_for(&compiler_init), src);
    assert_eq!(
        module_prefix_from_path(&app_init, &single_root_builder.effective_source_root_for(&app_init)),
        "app____init__"
    );
    assert_eq!(
        module_prefix_from_path(
            &compiler_init,
            &single_root_builder.effective_source_root_for(&compiler_init)
        ),
        "compiler____init__"
    );

    // Two sibling directory roots: must resolve to the shared `src` ancestor so
    // the `app`/`compiler` segment survives instead of both roots stripping their
    // own name and colliding on `__init__`.
    let multi_root_builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("out2"))
        .source_dir(app_dir.clone())
        .source_dir(compiler_dir.clone());
    let app_root = multi_root_builder.effective_source_root_for(&app_init);
    let compiler_root = multi_root_builder.effective_source_root_for(&compiler_init);
    assert_eq!(app_root, src, "multi-root naming must use the shared ancestor");
    assert_eq!(compiler_root, src, "multi-root naming must use the shared ancestor");
    let app_prefix = module_prefix_from_path(&app_init, &app_root);
    let compiler_prefix = module_prefix_from_path(&compiler_init, &compiler_root);
    assert_ne!(
        app_prefix, compiler_prefix,
        "sibling roots must not collide after sanitization"
    );
    assert_eq!(app_prefix, "app____init__");
    assert_eq!(compiler_prefix, "compiler____init__");

    // The actual native-build entry point must succeed end-to-end (this is the
    // guard at build() time, not just the naming helper in isolation).
    let result = NativeProjectBuilder::new(project_root.clone(), project_root.join("out.a"))
        .config(NativeBuildConfig {
            emit_archive: true,
            entry_closure: false,
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(app_dir)
        .source_dir(compiler_dir)
        .build();
    assert!(
        result.is_ok(),
        "multi-root build must no longer collide on module prefix: {:?}",
        result.err()
    );
}

#[test]
fn test_explicit_source_files_do_not_become_empty_module_roots() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src = project_root.join("src");
    let draw_ir = src.join("lib/common/ui/draw_ir.spl");
    let main = src.join("app/simpleos_gpu_host/main.spl");
    std::fs::create_dir_all(draw_ir.parent().unwrap()).unwrap();
    std::fs::create_dir_all(main.parent().unwrap()).unwrap();
    std::fs::write(&draw_ir, "struct DrawIr:\n    batch_id: text\n").unwrap();
    std::fs::write(&main, "fn main():\n    pass\n").unwrap();

    let source_files = vec![draw_ir.clone(), main.clone()];
    let builder = NativeProjectBuilder::new(project_root, temp.path().join("out"))
        .source_dir(draw_ir.clone())
        .source_dir(main.clone());

    assert_eq!(builder.effective_source_root_for(&draw_ir), src);
    assert_eq!(builder.effective_source_root_for(&main), src);
    assert_eq!(source_root_for_file(&draw_ir, &source_files, &src), src);
    assert_eq!(source_root_for_file(&main, &source_files, &src), src);

    let draw_prefix = module_prefix_from_path(&draw_ir, &src);
    let main_prefix = module_prefix_from_path(&main, &src);
    assert_eq!(draw_prefix, "lib__common__ui__draw_ir");
    assert_eq!(main_prefix, "app__simpleos_gpu_host__main");
    assert_ne!(draw_prefix, main_prefix);
}

#[test]
fn test_dotted_module_init_symbol_matches_portable_c_reference() {
    assert_eq!(
        module_init_symbol(Some("app__ui.render__ansi")),
        "__module_init_app__ui_dot_render__ansi"
    );
    assert_eq!(module_init_symbol(None), "__module_init");
}

#[test]
fn test_collect_spl_files() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    std::fs::write(dir.join("a.spl"), "# test").unwrap();
    std::fs::write(dir.join("b.txt"), "not spl").unwrap();
    std::fs::create_dir(dir.join("sub")).unwrap();
    std::fs::write(dir.join("sub/c.spl"), "# test").unwrap();
    std::fs::create_dir_all(dir.join("cli")).unwrap();
    std::fs::write(dir.join("cli/check.spl"), "# production check command").unwrap();
    std::fs::write(dir.join("cli/arch_check.spl"), "# production check command").unwrap();
    std::fs::create_dir_all(dir.join("check.spl.assets")).unwrap();
    std::fs::write(dir.join("check.spl.assets/ordinary.spl"), "# nested production module").unwrap();

    let mut files = Vec::new();
    collect_spl_files_recursive(dir, &mut files);
    assert_eq!(files.len(), 5);
    assert!(files.contains(&dir.join("a.spl")));
    assert!(files.contains(&dir.join("sub/c.spl")));
    assert!(files.contains(&dir.join("cli/check.spl")));
    assert!(files.contains(&dir.join("cli/arch_check.spl")));
    assert!(files.contains(&dir.join("check.spl.assets/ordinary.spl")));
    assert!(!files.contains(&dir.join("b.txt")));
}

#[test]
fn test_content_hash_consistency() {
    let h1 = content_hash("fn main(): return 42");
    let h2 = content_hash("fn main(): return 42");
    assert_eq!(h1, h2);

    let h3 = content_hash("fn main(): return 0");
    assert_ne!(h1, h3);
}

#[test]
fn test_content_hash_matches_source_info() {
    let content = "fn main(): return 42";
    let hash = content_hash(content);

    let mut info = SourceInfo::new(PathBuf::from("test.spl"));
    info.update_from_content(content);

    assert_eq!(hash, info.content_hash);
}

#[test]
fn test_security_registry_init_source_filters_and_escapes() {
    assert!(source_may_declare_security(
        "security gate UserAdminGate:\n    from feature user\n"
    ));
    assert!(source_may_declare_security("security:\n    default deny\n"));
    assert!(source_may_declare_security("security AppSecurity:\n    default deny\n"));
    assert!(source_may_declare_security(
        "capability ReadReports:\n    resource Dir\n"
    ));
    assert!(!source_may_declare_security(
        "# security note\nclass UserService:\n    pass\n"
    ));
    assert!(!source_may_declare_security("class UserService:\n    pass\n"));
    assert!(!source_may_declare_security(
        "if capability != \"engine2d-cpu-composited-material-v1\":\n    pass\n"
    ));
    assert!(!source_may_declare_security(
        "capability == \"engine2d-composited-glass-material-v1\" or ready\n"
    ));

    let escaped = c_string_literal("before \\ and \"quote\"\n after");
    assert_eq!(escaped, "before \\\\ and \\\"quote\\\"\\n\"\n\" after");
}

#[test]
fn test_security_registry_embeds_sandbox_lowering_metadata() {
    let source = r#"security gate PluginGate:
    sandbox plugin_sandbox
    grant:
        ReadDir["/reports"]

sandbox plugin_sandbox:
    backend simple_os
    net deny all
"#;
    let file_sources = vec![(PathBuf::from("src/security/gate/plugin_gate.spl"), source.to_string())];
    let registry = security_registry_sdn_from_sources(&file_sources, None)
        .expect("security registry generation should parse")
        .expect("security source should produce a registry");
    assert!(registry.contains("security_aop_lowering:"));
    assert!(registry.contains("sandbox_lowering:"));
    assert!(registry.contains("plugin_sandbox:"));
    assert!(registry.contains("lowered_backend: simple_os_native_object_capability_handles"));
    assert!(registry.contains("- ReadDir[\"/reports\"]"));
}

#[test]
fn test_object_cache_key_separates_simd_tiers() {
    let scalar = with_simd_tier_env("scalar", || {
        object_cache_key(
            "fn main(): return 42",
            true,
            "cranelift",
            false,
            "app__main",
            NativeOptimizationLevel::Standard,
        )
    });
    let avx2 = with_simd_tier_env("x86_64_avx2", || {
        object_cache_key(
            "fn main(): return 42",
            true,
            "cranelift",
            false,
            "app__main",
            NativeOptimizationLevel::Standard,
        )
    });

    assert_ne!(scalar, avx2);
}

#[test]
fn test_object_cache_key_separates_optimization_levels() {
    let standard = object_cache_key(
        "fn main(): return 42",
        true,
        "cranelift",
        false,
        "app__main",
        NativeOptimizationLevel::Standard,
    );
    let aggressive = object_cache_key(
        "fn main(): return 42",
        true,
        "cranelift",
        false,
        "app__main",
        NativeOptimizationLevel::Aggressive,
    );

    assert_ne!(standard, aggressive);
}

#[test]
fn test_object_cache_key_separates_backends() {
    let cranelift = object_cache_key(
        "fn main(): return 42",
        true,
        "cranelift",
        false,
        "app__main",
        NativeOptimizationLevel::Standard,
    );
    let llvm = object_cache_key(
        "fn main(): return 42",
        true,
        "llvm",
        false,
        "app__main",
        NativeOptimizationLevel::Standard,
    );

    assert_ne!(cranelift, llvm);
}

#[test]
fn test_object_cache_key_separates_configured_active_tiers_without_override() {
    let temp = tempfile::tempdir().unwrap();
    let base_path = temp.path().join("cpu_config.sdn");
    let detected = with_simd_envs(None, Some(&base_path), || host_cpu_config().unwrap());
    let configured_tiers = &detected.simple_support.simd_tier_fallbacks;
    let Some(high_tier) = configured_tiers.first().copied() else {
        panic!("host config did not expose any supported SIMD tiers");
    };
    let Some(low_tier) = configured_tiers.iter().rev().copied().find(|tier| *tier != high_tier) else {
        return;
    };

    let high_path = temp.path().join("high_cpu_config.sdn");
    let low_path = temp.path().join("low_cpu_config.sdn");
    fs::write(&high_path, config_document(&detected, high_tier)).unwrap();
    fs::write(&low_path, config_document(&detected, low_tier)).unwrap();

    let high_active = with_simd_envs(None, Some(&high_path), crate::stdlib_variant::active_simd_tier_name);
    let low_active = with_simd_envs(None, Some(&low_path), crate::stdlib_variant::active_simd_tier_name);

    assert_ne!(high_tier, low_tier);
    if high_active == low_active {
        return;
    }

    let high = with_simd_envs(None, Some(&high_path), || {
        object_cache_key(
            "fn main(): return 42",
            true,
            "cranelift",
            false,
            "app__main",
            NativeOptimizationLevel::Standard,
        )
    });
    let low = with_simd_envs(None, Some(&low_path), || {
        object_cache_key(
            "fn main(): return 42",
            true,
            "cranelift",
            false,
            "app__main",
            NativeOptimizationLevel::Standard,
        )
    });

    assert_ne!(high, low);
}

#[test]
fn test_compiler_fingerprint_is_stable_within_process() {
    // The fingerprint is cached in a OnceLock, so repeated calls in the same
    // process (same running exe) must return the exact same value -- this is
    // what keeps cache hits working across repeated builds with an unchanged
    // compiler binary.
    let a = compiler_fingerprint();
    let b = compiler_fingerprint();
    assert_eq!(a, b);
}

#[test]
fn test_native_cpu_policy_cache_identity_isolates_tuning() {
    let baseline = native_cpu_policy_cache_identity_for_inputs("", "");
    let explicit_default = native_cpu_policy_cache_identity_for_inputs("default", "");
    let tuned_tier = native_cpu_policy_cache_identity_for_inputs("x86-64-v4", "");
    let tuned_features = native_cpu_policy_cache_identity_for_inputs("", "+avx512f,+avx512vl");
    let narrowed_features = native_cpu_policy_cache_identity_for_inputs("", "-avx512f");
    for identity in [explicit_default, tuned_tier, tuned_features, narrowed_features] {
        assert_ne!(baseline, identity);
    }
    assert_ne!(tuned_tier, tuned_features);
    assert_ne!(tuned_features, narrowed_features);
    assert_eq!(baseline, native_cpu_policy_cache_identity_for_inputs("", ""));
}

#[test]
fn test_object_cache_key_includes_compiler_fingerprint() {
    // Reproduce the pre-fix key formula (content, is_entry, backend, no_mangle,
    // module_prefix, CPU tier/feature policy, simd tier -- no compiler fingerprint)
    // and confirm the real key differs because the fingerprint is folded in.
    // Without this, a seed codegen fix that doesn't touch any .spl source text
    // would silently keep reusing objects built by the old binary.
    use std::hash::{Hash, Hasher};
    let content = "fn main(): return 42";
    let is_entry = true;
    let backend = "cranelift";
    let no_mangle = false;
    let module_prefix = "app__main";

    let mut legacy_hasher = std::collections::hash_map::DefaultHasher::new();
    content.hash(&mut legacy_hasher);
    is_entry.hash(&mut legacy_hasher);
    backend.hash(&mut legacy_hasher);
    no_mangle.hash(&mut legacy_hasher);
    module_prefix.hash(&mut legacy_hasher);
    NativeOptimizationLevel::Standard.as_str().hash(&mut legacy_hasher);
    native_cpu_policy_cache_identity().hash(&mut legacy_hasher);
    active_simd_tier_name().hash(&mut legacy_hasher);
    let legacy_key = legacy_hasher.finish();

    let real_key = object_cache_key(
        content,
        is_entry,
        backend,
        no_mangle,
        module_prefix,
        NativeOptimizationLevel::Standard,
    );

    // A real process's compiler_fingerprint() is a SipHash over actual exe
    // bytes (or exe metadata), astronomically unlikely to be exactly zero,
    // so folding it in must change the key relative to the legacy formula.
    assert_ne!(
        real_key, legacy_key,
        "object_cache_key must differ from the pre-fingerprint formula, or a \
         rebuilt compiler binary would silently reuse stale cached objects"
    );

    // Cache hits for an unchanged binary must still work: identical inputs in
    // the same process produce identical keys.
    let real_key_again = object_cache_key(
        content,
        is_entry,
        backend,
        no_mangle,
        module_prefix,
        NativeOptimizationLevel::Standard,
    );
    assert_eq!(real_key, real_key_again);
}

#[test]
fn test_incremental_cache_dir_default() {
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/simple"));
    let cache_dir = builder.cache_dir().to_string_lossy().replace('\\', "/");
    // Entries are partitioned by a per-lane scope subdirectory (see
    // doc/05_design/compiler/incremental_build/per_lane_private_caches.md).
    let parent = builder
        .cache_dir()
        .parent()
        .unwrap()
        .to_string_lossy()
        .replace('\\', "/");
    assert!(
        parent.ends_with("/project/.simple/native_cache"),
        "unexpected cache dir {cache_dir}"
    );
    assert!(
        builder
            .cache_dir()
            .file_name()
            .unwrap()
            .to_string_lossy()
            .starts_with("scope-"),
        "unexpected cache dir {cache_dir}"
    );
}

#[test]
fn test_source_dir_preserves_logical_path() {
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/simple"))
        .source_dir(PathBuf::from("src/app/mcp_t32"));
    let source_dir = builder.source_dirs[0].to_string_lossy().replace('\\', "/");
    assert!(source_dir.ends_with("/project/src/app/mcp_t32"));
}

#[test]
fn test_inline_asm_cache_guard_ignores_compiler_metadata_mentions() {
    let source = r#"
# inline asm in comments is not an emitted sidecar
fn lower_inline_asm_name() -> text:
    "InlineAsm"
"#;
    assert!(!source_may_emit_inline_asm_sidecar(source));
}

#[test]
fn test_inline_asm_cache_guard_detects_real_inline_asm_syntax() {
    assert!(source_may_emit_inline_asm_sidecar("fn f():\n    asm { nop }\n"));
    assert!(source_may_emit_inline_asm_sidecar("fn f():\n    asm(\"nop\")\n"));
    assert!(source_may_emit_inline_asm_sidecar(
        "fn f():\n    asm volatile { nop }\n"
    ));
}

#[test]
fn test_native_hir_resolver_roots_include_project_src_for_narrow_sources() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    std::fs::create_dir_all(project_root.join("src/os/kernel/types")).unwrap();
    std::fs::create_dir_all(project_root.join("src/lib")).unwrap();
    std::fs::create_dir_all(project_root.join("examples/simple_os")).unwrap();

    let roots = native_hir_resolver_roots(
        &project_root,
        &[
            project_root.join("src/os"),
            project_root.join("src/lib"),
            project_root.join("examples/simple_os"),
        ],
    );

    assert!(roots
        .iter()
        .any(|root| root == &safe_canonicalize(&project_root.join("src"))));
    assert!(roots
        .iter()
        .any(|root| root == &safe_canonicalize(&project_root.join("src/os"))));
    assert!(roots
        .iter()
        .any(|root| root == &safe_canonicalize(&project_root.join("src/lib"))));
    assert!(roots
        .iter()
        .any(|root| root == &safe_canonicalize(&project_root.join("examples/simple_os"))));
}

#[test]
fn test_native_hir_resolver_roots_prefer_composition_overlays_over_project_src() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let k1_overlay = project_root.join("src/compositions/kernel_llvm_cranelift");
    let k1_overlay_file = k1_overlay.join("compiler/driver/bootstrap_k1_selected.spl");
    let k1_stub_file = project_root.join("src/compiler/80.driver/bootstrap_k1_selected.spl");
    std::fs::create_dir_all(k1_overlay_file.parent().unwrap()).unwrap();
    std::fs::create_dir_all(k1_stub_file.parent().unwrap()).unwrap();
    std::fs::write(&k1_overlay_file, "pub fn selected_k1_backend_policy_v1() -> text: \"llvm-cranelift\"\n").unwrap();
    std::fs::write(&k1_stub_file, "pub fn selected_k1_backend_policy_v1() -> text: \"unselected\"\n").unwrap();
    let caller = project_root.join("src/app/cli/main.spl");
    std::fs::create_dir_all(caller.parent().unwrap()).unwrap();
    std::fs::write(&caller, "use compiler.driver.bootstrap_k1_selected.{selected_k1_backend_policy_v1}\n").unwrap();

    let source_dirs = vec![
        k1_overlay.clone(),
        project_root.join("src/compiler"),
        project_root.join("src/app"),
    ];
    let roots = native_hir_resolver_roots(&project_root, &source_dirs);
    let overlay_idx = roots.iter().position(|r| r == &safe_canonicalize(&k1_overlay)).unwrap();
    let src_idx = roots.iter().position(|r| r == &safe_canonicalize(&project_root.join("src"))).unwrap();
    assert!(
        overlay_idx < src_idx,
        "composition overlay root must precede project_root/src: {roots:?}"
    );

    let hir_source_root = roots.first().cloned().unwrap();
    let resolver = crate::module_resolver::ModuleResolver::new(project_root.clone(), hir_source_root)
        .with_extra_source_roots(roots);
    let path = simple_parser::ast::ModulePath::new(vec![
        "compiler".to_string(),
        "driver".to_string(),
        "bootstrap_k1_selected".to_string(),
    ]);
    let resolved = resolver.resolve(&path, &caller).expect("resolve K1 composition");
    assert_eq!(safe_canonicalize(&resolved.path), safe_canonicalize(&k1_overlay_file));
}

#[test]
fn test_native_hir_loads_common_imported_struct_fields_from_lib_root() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    let owner = lib_root.join("common/ui/draw_ir.spl");
    let consumer = lib_root.join("gc_async_mut/gpu/engine2d/draw_ir_adv.spl");
    std::fs::create_dir_all(owner.parent().unwrap()).unwrap();
    std::fs::create_dir_all(consumer.parent().unwrap()).unwrap();
    std::fs::write(&owner, "pub struct Simple2dDrawIrPlan:\n    batch_id: text\n").unwrap();
    std::fs::write(
        &consumer,
        "use common.ui.draw_ir.{Simple2dDrawIrPlan}\n\nfn batch_id(plan: Simple2dDrawIrPlan) -> text:\n    plan.batch_id\n",
    )
    .unwrap();

    let source = std::fs::read_to_string(&consumer).unwrap();
    let ast = simple_parser::Parser::new(&source).parse().unwrap();
    let resolver = crate::module_resolver::ModuleResolver::new(project_root, lib_root.clone())
        .with_extra_source_roots(vec![src_root, lib_root]);
    let mut lowerer = crate::hir::Lowerer::with_module_resolver(resolver, consumer);
    lowerer.set_lenient_types(true);

    let lowered = lowerer
        .lower_module(&ast)
        .expect("common imported struct field must retain its concrete type");
    let function = lowered
        .functions
        .iter()
        .find(|function| function.name == "batch_id")
        .unwrap();
    assert_eq!(function.return_type, crate::hir::TypeId::STRING);
}

/// doc/08_tracking/bug/native_user_class_imported_trait_vtable_missing_2026-11-15.md
/// `class Buf with Transport:` where `Transport` is IMPORTED must record a
/// HirImpl (and so a vtable_impls entry), or the native link stubs
/// `__vtable__..Buf__for__Transport` and the first cross-module trait call
/// segfaults.
#[test]
fn test_native_class_with_imported_trait_records_impl_and_vtable() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    let owner = lib_root.join("nogc_sync_mut/xt/transport.spl");
    let consumer = src_root.join("app/xt/main.spl");
    std::fs::create_dir_all(owner.parent().unwrap()).unwrap();
    std::fs::create_dir_all(consumer.parent().unwrap()).unwrap();
    std::fs::write(
        &owner,
        "trait Transport:\n    fn read_message() -> text?\n    fn write_message(msg: text)\n    fn close()\n",
    )
    .unwrap();
    std::fs::write(
        &consumer,
        "use std.xt.transport.{Transport}\n\nclass Buf with Transport:\n    closed: bool\n    static fn new() -> Buf:\n        Buf(closed: false)\n    fn read_message() -> text?:\n        nil\n    fn write_message(msg: text):\n        print msg\n    fn close():\n        print \"c\"\n",
    )
    .unwrap();

    let source = std::fs::read_to_string(&consumer).unwrap();
    let ast = simple_parser::Parser::new(&source).parse().unwrap();
    let resolver = crate::module_resolver::ModuleResolver::new(project_root, lib_root.clone())
        .with_extra_source_roots(vec![src_root, lib_root]);
    let mut lowerer = crate::hir::Lowerer::with_module_resolver(resolver, consumer);
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir = lowerer.lower_module(&ast).expect("consumer must lower");
    assert!(
        hir.impls
            .iter()
            .any(|i| i.type_name == "Buf" && i.trait_name.as_deref() == Some("Transport")),
        "no HirImpl for Buf with imported Transport; impls={:?}",
        hir.impls.iter().map(|i| (&i.type_name, &i.trait_name)).collect::<Vec<_>>()
    );
    let mir = crate::mir::lower_to_mir(&hir).expect("consumer must lower to MIR");
    let entry = mir
        .vtable_impls
        .iter()
        .find(|(_, owner, sym, _, _)| owner == "Buf" && sym.ends_with("__for__Transport"))
        .expect("no vtable_impls entry for Buf/Transport");
    assert_eq!(entry.3.iter().filter(|slot| slot.is_some()).count(), 3, "slots: {:?}", entry.3);
}

/// Root cause of the same bug: an entry OUTSIDE every stdlib family (here
/// `test/xt/main.spl`) resolved `std.xt.transport.transport` through the
/// family loop, and the earlier family's package-self match
/// (`nogc_async_mut/xt/transport/__init__.spl`, which declares no trait) beat
/// the later family's real `nogc_sync_mut/xt/transport/transport.spl`. The
/// trait binding was then recorded for the wrong unit and `Buf` got no impl.
#[test]
fn test_native_entry_outside_src_binds_imported_trait_from_later_family_file() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    let decoy = lib_root.join("nogc_async_mut/xt/transport/__init__.spl");
    let owner = lib_root.join("nogc_sync_mut/xt/transport/transport.spl");
    let consumer = project_root.join("test/xt/main.spl");
    for path in [&decoy, &owner, &consumer] {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    }
    std::fs::write(&decoy, "fn decoy_only() -> i64:\n    0\n").unwrap();
    std::fs::write(&owner, "trait Transport:\n    fn close()\n").unwrap();
    std::fs::write(
        &consumer,
        "use std.xt.transport.transport.{Transport}\n\nclass Buf with Transport:\n    closed: bool\n    fn close():\n        print \"c\"\n",
    )
    .unwrap();

    let mp = simple_parser::ast::ModulePath::new(vec!["std".into(), "xt".into(), "transport".into(), "transport".into()]);
    let resolver = crate::module_resolver::ModuleResolver::new(project_root.clone(), src_root.clone())
        .with_extra_source_roots(super::compiler::native_hir_resolver_roots(&project_root, &[src_root.clone(), lib_root]));
    let resolved = resolver.resolve(&mp, &consumer).expect("stdlib import must resolve");
    assert_eq!(
        crate::interpreter::normalize_path_key(&resolved.path),
        crate::interpreter::normalize_path_key(&owner)
    );

    let source = std::fs::read_to_string(&consumer).unwrap();
    let ast = simple_parser::Parser::new(&source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::with_module_resolver(resolver, consumer);
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let hir = lowerer.lower_module(&ast).expect("consumer must lower");
    assert!(
        hir.impls.iter().any(|i| i.type_name == "Buf" && i.trait_name.as_deref() == Some("Transport")),
        "no HirImpl for Buf with imported Transport; impls={:?}",
        hir.impls.iter().map(|i| (&i.type_name, &i.trait_name)).collect::<Vec<_>>()
    );
}

#[test]
fn test_incremental_cache_dir_custom() {
    let config = NativeBuildConfig {
        cache_dir: Some(PathBuf::from("/tmp/my_cache")),
        ..Default::default()
    };

    let builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/simple")).config(config);

    // The cache root is extended-length-prefixed on Windows (`win_long_path`).
    assert_eq!(builder.cache_dir().parent().unwrap(), win_long_path(Path::new("/tmp/my_cache")));
    assert!(builder
        .cache_dir()
        .file_name()
        .unwrap()
        .to_string_lossy()
        .starts_with("scope-"));
}

#[test]
fn test_default_config_mangle() {
    let config = NativeBuildConfig::default();
    assert!(
        !config.no_mangle,
        "no_mangle should default to false (mangling enabled)"
    );
    assert!(config.incremental, "incremental should default to true");
    assert!(!config.clean, "clean should default to false");
    assert_eq!(
        config.backend,
        if cfg!(feature = "llvm") { "llvm" } else { "cranelift" }
    );
}

// Memory-balloon regression coverage: on a 32-core box, `--backend llvm
// --mode one-binary` builds were observed peaking at 50-64 GB RSS and getting
// earlyoom-killed, while the same tree under `--backend cranelift --mode
// dynload` peaked around 1 GB. Root cause: `num_threads` defaulted to
// `available_parallelism()` (all cores) for both backends, but each LLVM
// worker owns an independent inkwell::Context + full optimization pipeline
// (GB-scale peak) vs. Cranelift's much leaner per-worker footprint, so
// uncapped parallelism multiplied the LLVM peak by the core count. These
// tests pin `resolve_num_threads`'s backend-aware clamp so a future change
// can't silently remove it.
#[test]
fn test_resolve_num_threads_clamps_llvm_default_to_max_threads() {
    let mut config = NativeBuildConfig::default();
    config.backend = "llvm".to_string();
    config.num_threads = None;
    config.low_memory = false;
    // 32-core host, no explicit --threads, no SIMPLE_BOOTSTRAP_THREADS:
    // must NOT fall back to all 32 cores.
    assert_eq!(resolve_num_threads(&config, 32, None), LLVM_DEFAULT_MAX_THREADS);
    // Small host: clamp must not artificially raise thread count above cores.
    assert_eq!(resolve_num_threads(&config, 2, None), 2);
}

#[test]
fn test_resolve_num_threads_cranelift_uses_all_cores_by_default() {
    let mut config = NativeBuildConfig::default();
    config.backend = "cranelift".to_string();
    config.num_threads = None;
    config.low_memory = false;
    assert_eq!(resolve_num_threads(&config, 32, None), 32);
}

#[test]
fn test_resolve_num_threads_explicit_threads_overrides_llvm_default() {
    let mut config = NativeBuildConfig::default();
    config.backend = "llvm".to_string();
    config.num_threads = Some(16);
    config.low_memory = false;
    // An explicit --threads always wins over the backend-aware default,
    // including going *above* LLVM_DEFAULT_MAX_THREADS -- the clamp is a
    // safety default, not a hard cap.
    assert_eq!(resolve_num_threads(&config, 32, None), 16);
}

#[test]
fn test_resolve_num_threads_bootstrap_env_wins_over_backend_default() {
    let mut config = NativeBuildConfig::default();
    config.backend = "llvm".to_string();
    config.num_threads = None;
    config.low_memory = false;
    assert_eq!(resolve_num_threads(&config, 32, Some(8)), 8);
}

#[test]
fn test_resolve_num_threads_low_memory_forces_single_worker() {
    let mut config = NativeBuildConfig::default();
    config.backend = "cranelift".to_string();
    config.num_threads = Some(16);
    config.low_memory = true;
    // --low-memory must win over everything, including an explicit --threads,
    // because it is an explicit memory-safety request from the caller.
    assert_eq!(resolve_num_threads(&config, 32, Some(8)), 1);

    config.backend = "llvm".to_string();
    assert_eq!(resolve_num_threads(&config, 32, None), 1);
}

#[test]
fn test_discover_files_includes_explicit_entry_outside_source_dirs() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    let tools_dir = project_root.join("examples/tool");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::create_dir_all(&tools_dir).unwrap();

    let lib_file = src_dir.join("lib.spl");
    let entry_file = tools_dir.join("main.spl");
    std::fs::write(&lib_file, "fn helper(): pass").unwrap();
    std::fs::write(&entry_file, "fn main(): pass").unwrap();
    assert!(entry_file.is_absolute());

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .entry_file(entry_file.clone());

    let files = builder.discover_files().unwrap();
    assert!(!files.iter().any(|path| same_file_path(path, &lib_file)));
    assert!(files.iter().any(|path| same_file_path(path, &entry_file)));
    assert_eq!(files.len(), 1);
}

#[test]
fn test_discover_files_from_entry_excludes_unrelated_source_files() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_app_dir = project_root.join("src/app/mcp_t32");
    let examples_dir = project_root.join("examples/tool");
    std::fs::create_dir_all(&src_app_dir).unwrap();
    std::fs::create_dir_all(&examples_dir).unwrap();

    let helper_file = src_app_dir.join("helper.spl");
    let unrelated_file = project_root.join("src/unrelated.spl");
    let entry_file = examples_dir.join("main.spl");

    std::fs::write(&helper_file, "fn helper() -> i64:\n    return 1\n").unwrap();
    std::fs::write(&unrelated_file, "fn unrelated() -> i64:\n    return 2\n").unwrap();
    std::fs::write(
        &entry_file,
        "use app.mcp_t32.helper\nfn main() -> i64:\n    return helper()\n",
    )
    .unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(project_root.join("src"))
        .entry_file(entry_file.clone());

    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &entry_file)));
    assert!(files.iter().any(|path| same_file_path(path, &helper_file)));
    assert!(!files.iter().any(|path| same_file_path(path, &unrelated_file)));
    assert_eq!(files.len(), 2);
}

#[test]
fn test_entry_closure_handles_shared_import_fan_in() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_app_dir = project_root.join("src/app");
    let src_lib_dir = project_root.join("src/lib");
    std::fs::create_dir_all(&src_app_dir).unwrap();
    std::fs::create_dir_all(&src_lib_dir).unwrap();

    let entry_file = src_app_dir.join("main.spl");
    let a_file = src_lib_dir.join("a.spl");
    let b_file = src_lib_dir.join("b.spl");
    let shared_file = src_lib_dir.join("shared.spl");
    let shadow_file = src_app_dir.join("lib/shared.spl");
    std::fs::create_dir_all(shadow_file.parent().unwrap()).unwrap();

    std::fs::write(
        &entry_file,
        "use lib.a.{a}\nuse lib.b.{b}\nfn main() -> i64:\n    return a() + b()\n",
    )
    .unwrap();
    std::fs::write(&a_file, "use lib.shared.{s}\nfn a() -> i64:\n    return s()\n").unwrap();
    std::fs::write(&b_file, "use lib.shared.{s}\nfn b() -> i64:\n    return s()\n").unwrap();
    std::fs::write(&shared_file, "fn s() -> i64:\n    return 1\n").unwrap();
    std::fs::write(&shadow_file, "fn s() -> i64:\n    return 2\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_app_dir)
        .source_dir(src_lib_dir)
        .entry_file(entry_file.clone());

    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &entry_file)));
    assert!(files.iter().any(|path| same_file_path(path, &a_file)));
    assert!(files.iter().any(|path| same_file_path(path, &b_file)));
    assert!(files.iter().any(|path| same_file_path(path, &shared_file)));
    assert!(!files.iter().any(|path| same_file_path(path, &shadow_file)));
    assert_eq!(files.len(), 4);
}

#[test]
fn test_entry_closure_follows_function_local_imports() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    std::fs::create_dir_all(src_dir.join("app")).unwrap();
    std::fs::create_dir_all(src_dir.join("lib")).unwrap();
    let entry = src_dir.join("app/main.spl");
    let helper = src_dir.join("lib/helper.spl");
    std::fs::write(&entry, "fn main():\n    use lib.helper.{value}\n    print value()\n").unwrap();
    std::fs::write(&helper, "fn value() -> i64:\n    1\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .entry_file(entry);
    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &helper)));
}

#[test]
fn test_entry_closure_expands_bare_export_package_facades() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    let package = src_dir.join("lib/facade");
    std::fs::create_dir_all(src_dir.join("app")).unwrap();
    std::fs::create_dir_all(&package).unwrap();
    let entry = src_dir.join("app/main.spl");
    let init = package.join("__init__.spl");
    let implementation = package.join("serializer.spl");
    let unrelated = package.join("unrelated.spl");
    std::fs::write(&entry, "use lib.facade.{encode}\nfn main():\n    print encode()\n").unwrap();
    std::fs::write(&init, "export encode\n").unwrap();
    std::fs::write(&implementation, "fn encode() -> text:\n    \"ok\"\n").unwrap();
    std::fs::write(&unrelated, "fn decode() -> text:\n    \"no\"\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .entry_file(entry);
    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &init)));
    assert!(files.iter().any(|path| same_file_path(path, &implementation)));
    assert!(!files.iter().any(|path| same_file_path(path, &unrelated)));
    assert_eq!(files.len(), 3);
}

#[test]
fn test_entry_closure_follows_bare_export_facade_to_owner_only() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    let package = src_dir.join("lib/facade");
    let owner_package = src_dir.join("lib/owner");
    std::fs::create_dir_all(src_dir.join("app")).unwrap();
    std::fs::create_dir_all(&package).unwrap();
    std::fs::create_dir_all(&owner_package).unwrap();
    let entry = src_dir.join("app/main.spl");
    let init = package.join("__init__.spl");
    let facade = package.join("mod.spl");
    let aliased = package.join("aliased.spl");
    let owner = owner_package.join("mod.spl");
    let unrelated = package.join("unrelated.spl");
    std::fs::write(&entry, "use lib.facade.{encode}\nfn main():\n    print encode()\n").unwrap();
    std::fs::write(&init, "export encode\n").unwrap();
    std::fs::write(&facade, "export use lib.owner.mod.{encode}\n").unwrap();
    std::fs::write(&aliased, "export use lib.owner.mod.{encode as renamed}\n").unwrap();
    std::fs::write(&owner, "fn encode() -> text:\n    \"ok\"\n").unwrap();
    std::fs::write(&unrelated, "fn decode() -> text:\n    \"no\"\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .entry_file(entry);
    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &init)));
    assert!(files.iter().any(|path| same_file_path(path, &facade)));
    assert!(files.iter().any(|path| same_file_path(path, &owner)));
    assert!(!files.iter().any(|path| same_file_path(path, &aliased)));
    assert!(!files.iter().any(|path| same_file_path(path, &unrelated)));
    assert_eq!(files.len(), 4);
}

#[test]
fn test_entry_closure_follows_extend_method_imports() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    std::fs::create_dir_all(src_dir.join("app")).unwrap();
    std::fs::create_dir_all(src_dir.join("lib")).unwrap();
    let entry = src_dir.join("app/main.spl");
    let extension = src_dir.join("lib/extended.spl");
    let helper = src_dir.join("lib/helper.spl");
    std::fs::write(&entry, "use lib.extended.*\nfn main():\n    pass\n").unwrap();
    std::fs::write(
        &extension,
        "extend Widget:\n    fn value():\n        use lib.helper.{helper}\n        helper()\n",
    )
    .unwrap();
    std::fs::write(&helper, "fn helper():\n    pass\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .entry_file(entry);
    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &extension)));
    assert!(files.iter().any(|path| same_file_path(path, &helper)));
}

#[test]
fn test_entry_closure_resolves_project_src_imports_from_narrow_source_roots() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_os_dir = project_root.join("src/os/kernel/arch/x86_32");
    let examples_dir = project_root.join("examples/simple_os/arch/x86_32");
    std::fs::create_dir_all(&src_os_dir).unwrap();
    std::fs::create_dir_all(&examples_dir).unwrap();

    let dep_file = src_os_dir.join("interrupt.spl");
    let entry_file = examples_dir.join("main.spl");
    std::fs::write(&dep_file, "fn x86_32_install_bootstrap_runtime(cap: u64): pass").unwrap();
    std::fs::write(
        &entry_file,
        "use os.kernel.arch.x86_32.interrupt.{x86_32_install_bootstrap_runtime}\nfn main():\n    x86_32_install_bootstrap_runtime(8)\n",
    )
    .unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(examples_dir.clone())
        .entry_file(entry_file.clone());

    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &entry_file)));
    assert!(files.iter().any(|path| same_file_path(path, &dep_file)));
    assert_eq!(files.len(), 2);
}

#[test]
fn test_bootstrap_entry_closure_avoids_driver_package_hub() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let entry = repo_root.join("src/app/cli/main.spl");
    let builder = NativeProjectBuilder::new(repo_root.clone(), repo_root.join("bin/bootstrap-test"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(repo_root.join("src/compiler"))
        .source_dir(repo_root.join("src/app"))
        .source_dir(repo_root.join("src/lib"))
        .entry_file(entry.clone());

    let files = builder.discover_files().unwrap();
    assert!(files
        .iter()
        .any(|path| same_file_path(path, &repo_root.join("src/compiler/80.driver/driver.spl"))));
    assert!(files
        .iter()
        .any(|path| same_file_path(path, &repo_root.join("src/compiler/80.driver/watcher/smf_manifest.spl"))));
    assert!(!files
        .iter()
        .any(|path| same_file_path(path, &repo_root.join("src/compiler/80.driver/__init__.spl"))));
    assert!(!files
        .iter()
        .any(|path| path.starts_with(repo_root.join("src/app/llm_caret"))));
    assert!(!files
        .iter()
        .any(|path| path.starts_with(repo_root.join("src/app/leak_finder"))));
    let rust_std_mirror: Vec<_> = files
        .iter()
        .filter(|path| path.starts_with(repo_root.join("src/compiler_rust/lib/std/src")))
        .collect();
    assert!(rust_std_mirror.is_empty(), "bootstrap closure reached the seed std mirror: {rust_std_mirror:?}");
}

#[test]
fn test_discover_files_from_entry_uses_matching_source_root() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let examples_root = project_root.join("examples/tooling");
    let package_dir = examples_root.join("t32_mcp");
    std::fs::create_dir_all(&package_dir).unwrap();

    let entry_file = package_dir.join("main.spl");
    let dep_file = package_dir.join("protocol.spl");

    std::fs::write(&dep_file, "fn ping() -> text:\n    return \"pong\"\n").unwrap();
    std::fs::write(
        &entry_file,
        "use t32_mcp.protocol.{ping}\nfn main() -> text:\n    return ping()\n",
    )
    .unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool"))
        .config(NativeBuildConfig {
            entry_closure: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(examples_root)
        .entry_file(entry_file.clone());

    let files = builder.discover_files().unwrap();
    assert!(files.iter().any(|path| same_file_path(path, &entry_file)));
    assert!(files.iter().any(|path| same_file_path(path, &dep_file)));
    assert_eq!(files.len(), 2);
}

#[test]
fn test_runtime_bundle_auto_prefers_core_c_bootstrap_for_non_compiler_entry_when_simple_core_is_absent() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let runtime = temp.path().join("libsimple_runtime.a");
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&runtime, b"runtime").unwrap();
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };

    let mut builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/t32_mcp_native"))
            .config(config);
    builder.entry_file = Some(PathBuf::from(
        "/project/examples/10_tooling/trace32_tools/t32_mcp/frontend_light.spl",
    ));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_ne!(selected, runtime);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    assert!(!is_native_all);
}

#[test]
fn test_runtime_bundle_auto_prefers_core_c_for_compiler_entry() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let runtime = temp.path().join("libsimple_runtime.a");
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&runtime, b"runtime").unwrap();
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };

    let mut builder = NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/simple_native"))
        .config(config);
    builder.entry_file = Some(PathBuf::from("/project/src/app/cli/main.spl"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_ne!(selected, runtime);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    assert!(!is_native_all);
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn test_source_checkout_core_lane_rejects_partial_runtime_path_archive() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let source = temp.path().join("runtime.c");
    let object = temp.path().join("runtime.o");
    let runtime = temp.path().join("libsimple_runtime.a");
    std::fs::write(
        &source,
        r#"
void rt_get_args(void) {}
void rt_cli_get_args(void) {}
void rt_array_len(void) {}
void rt_array_get(void) {}
void rt_array_get_text(void) {}
void rt_string_len(void) {}
void rt_string_data(void) {}
void rt_file_read_text(void) {}
void rt_process_run(void) {}
"#,
    )
    .unwrap();
    assert!(std::process::Command::new(find_c_compiler())
        .arg("-c")
        .arg(&source)
        .arg("-o")
        .arg(&object)
        .status()
        .unwrap()
        .success());
    let tool = find_archive_tool().unwrap();
    assert!(
        archive_create_command(&tool, &runtime, std::slice::from_ref(&object), false, false)
            .status()
            .unwrap()
            .success()
    );

    let config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    let mut builder = NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/simple_native"))
        .config(config);
    builder.entry_file = Some(PathBuf::from("/project/src/app/cli/main.spl"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_ne!(selected, runtime);
    assert!(!is_native_all);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    let symbols = archive_defined_symbols(&selected).unwrap();
    for required in [
        "spl_mutex_create",
        "spl_mutex_lock",
        "spl_mutex_unlock",
        "spl_thread_sleep",
        "rt_process_spawn_piped",
        "rt_process_read_stdout",
        "rt_process_is_alive",
        "rt_process_close_piped",
    ] {
        assert!(symbols.contains(required), "missing core-C provider {required}");
    }
}

#[test]
fn test_runtime_bundle_auto_prefers_core_c_for_compiler_source_root() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let runtime = temp.path().join("libsimple_runtime.a");
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&runtime, b"runtime").unwrap();
    std::fs::write(&native_all, b"all").unwrap();

    let config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };

    let mut builder = NativeProjectBuilder::new(
        PathBuf::from("/project"),
        PathBuf::from("/project/bin/simple_lsp_mcp_server"),
    )
    .config(config);
    builder.entry_file = Some(PathBuf::from("/project/src/app/simple_lsp_mcp/main.spl"));
    builder.source_dirs.push(PathBuf::from("/project/src/compiler"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_ne!(selected, runtime);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    assert!(!is_native_all);
}

#[test]
fn test_runtime_bundle_auto_falls_back_to_core_c_when_simple_core_is_incomplete() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let simple_core_dir = temp.path().join("simple-core");
    std::fs::create_dir_all(&simple_core_dir).unwrap();
    let simple_core = simple_core_dir.join("libsimple_runtime.a");
    let runtime = temp.path().join("libsimple_runtime.a");
    std::fs::write(&simple_core, b"simple-core").unwrap();
    std::fs::write(&runtime, b"core-c").unwrap();

    let config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };

    let mut builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/hello_native")).config(config);
    builder.entry_file = Some(PathBuf::from("/project/examples/demo/app.spl"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_ne!(selected, runtime);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    assert!(!is_native_all);
}

#[test]
fn test_core_lane_runtime_archives_expose_required_abi_symbols() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();

    let core_c = with_core_c_https_openssl_env(None, || {
        build_core_c_runtime_library(temp.path()).expect("core-c runtime archive should build")
    });
    let core_c_symbols = archive_defined_symbols(&core_c).expect("core-c runtime symbols should be readable");
    assert!(
        core_c_symbols.contains("simple_pow"),
        "core-c runtime archive must include the existing __simple_pow signed-i64 owner"
    );
    let missing = simple_common::CORE_REQUIRED_RUNTIME_SYMBOLS
        .iter()
        .filter(|symbol| !core_c_symbols.contains(symbol.trim_start_matches('_')))
        .copied()
        .collect::<Vec<_>>();
    assert!(
        missing.is_empty() && runtime_archive_has_core_required_symbols(&core_c),
        "core-c runtime archive is missing core-required ABI symbols: {missing:?} ({})",
        core_c.display(),
    );
    assert!(
        core_c_symbols.contains("simd_text_init"),
        "core-c runtime archive must include runtime_simd_utf8.c because runtime_native.c calls simd_text_init"
    );
    assert!(
        core_c_symbols.contains("rt_thread_available_parallelism"),
        "core-c runtime archive must include the thread parallelism ABI used by std.thread_sffi"
    );
    assert!(
        core_c_symbols.contains("spl_thread_cpu_count"),
        "core-c runtime archive must include the legacy thread CPU-count ABI used by std.thread_sffi"
    );
    let nm = std::process::Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&core_c)
        .output()
        .expect("nm must inspect the core-c runtime archive");
    assert!(nm.status.success(), "nm failed to inspect the core-c runtime archive");
    let pow_owners = String::from_utf8_lossy(&nm.stdout)
        .lines()
        .filter(|line| {
            line.split_whitespace().last().map(|symbol| symbol.trim_start_matches('_'))
                == Some("simple_pow")
        })
        .count();
    assert_eq!(
        pow_owners, 1,
        "core-c runtime archive must have exactly one __simple_pow owner"
    );
    let cpu_count_owners = String::from_utf8_lossy(&nm.stdout)
        .lines()
        .filter(|line| line.split_whitespace().last() == Some("spl_thread_cpu_count"))
        .count();
    assert_eq!(
        cpu_count_owners, 1,
        "core-c runtime archive must have exactly one spl_thread_cpu_count owner"
    );
    for symbol in [
        "rt_thread_spawn_isolated",
        "rt_thread_spawn_isolated_with_args",
        "rt_thread_join",
        "rt_thread_is_done",
        "rt_thread_free",
        "rt_pool_submit",
        "rt_pool_join",
    ] {
        assert!(
            core_c_symbols.contains(symbol),
            "core-c runtime archive must include runtime_thread.c provider `{symbol}`"
        );
    }
    assert!(
        core_c_symbols.contains("rt_is_interpreter_runtime"),
        "core-c runtime archive must expose its native/interpreter identity ABI"
    );
    assert!(core_c_symbols.contains("rt_crc32_text"));
    assert!(core_c_symbols.contains("rt_file_create_excl"));
    assert!(core_c_symbols.contains("rt_file_sync"));
    assert!(core_c_symbols.contains("rt_dir_sync"));
    assert!(core_c_symbols.contains("rt_file_read_under_root_bytes"));
    assert!(core_c_symbols.contains("rt_file_write_under_root_bytes"));
    for symbol in [
        "rt_file_view_open_beneath_no_follow_v1",
        "rt_file_view_pread_exact_v1",
        "rt_file_view_close_v1",
        "rt_pinned_archive_open_beneath_v1",
        "rt_pinned_archive_close_v1",
    ] {
        assert!(
            core_c_symbols.contains(symbol),
            "core-c runtime archive must include file-view provider `{symbol}`"
        );
    }
    assert!(core_c_symbols.contains("rt_bytes_alloc"));
    for symbol in [
        "rt_getpid",
        "rt_process_is_running",
        "rt_process_kill",
        "rt_process_wait",
        "rt_process_run_timeout",
        "rt_string_rfind",
    ] {
        assert!(core_c_symbols.contains(symbol), "core-c runtime must own `{symbol}`");
    }
    assert!(core_c_symbols.contains("rt_invlpg"));
    assert!(core_c_symbols.contains("serial_println"));
    assert!(core_c_symbols.contains("unsafe_addr_of"));
    if effective_target().os == simple_common::target::TargetOS::Linux {
        for symbol in [
            "rt_cocoa_window_new",
            "rt_cocoa_layer_create",
            "rt_cocoa_layer_blend_rect",
            "rt_cocoa_layer_blur",
            "rt_cocoa_layer_gradient_v",
            "rt_win32_window_new",
            "rt_win32_dib_create",
            "rt_win32_dib_present_rect",
        ] {
            assert!(
                core_c_symbols.contains(symbol),
                "Linux core-C runtime must own hosted fallback `{symbol}`"
            );
        }
    }
    for symbol in [
        "rt_array_concat",
        "rt_array_last",
        "rt_is_none",
        "rt_math_pow",
        "rt_memory_barrier",
        "rt_read_cr3",
        "rt_read_cr3_raw",
        "rt_volatile_read_u8",
        "rt_volatile_read_u16",
        "rt_volatile_read_u32",
        "rt_volatile_read_u64",
        "rt_volatile_write_u8",
        "rt_volatile_write_u16",
        "rt_volatile_write_u32",
        "rt_volatile_write_u64",
        "rt_write_cr3",
        "rt_write_cr3_raw",
    ] {
        assert!(
            core_c_symbols.contains(symbol),
            "core-c runtime archive missing {symbol}"
        );
    }
    for symbol in simple_common::RUNTIME_SYMBOL_NAMES
        .iter()
        .copied()
        .filter(|symbol| symbol.starts_with("rt_host_gpu_queue_"))
    {
        assert!(
            core_c_symbols.contains(symbol),
            "core-c runtime archive must own the Engine2D queue symbol {symbol}"
        );
    }
    let core_c_members = archive_members(&core_c).expect("core-c runtime archive members should be readable");
    let directx_object = format!("runtime_directx_core.{}", test_host_object_extension());
    assert!(
        core_c_members.contains(&directx_object),
        "core-c runtime archive must include the fail-closed DirectX capsule"
    );
    assert!(core_c_symbols.contains("rt_directx_execute_readback_checked"));
    assert!(core_c_symbols.contains("rt_directx_hardware_adapter_identity"));
    let process_object = format!("runtime_process.{}", test_host_object_extension());
    assert!(
        core_c_members.contains(&process_object),
        "core-c runtime archive must include the process timeout provider"
    );
    assert!(core_c_symbols.contains("rt_process_run_timeout"));
    for provider in ["runtime_fork", "runtime_memtrack"] {
        let object = format!("{provider}.{}", test_host_object_extension());
        assert!(
            core_c_members.contains(&object),
            "core-c runtime archive must include {provider}"
        );
    }
    for symbol in ["rt_fork_child_setup", "rt_fork_parent_wait", "rt_fork_parent_stdout"] {
        assert!(core_c_symbols.contains(symbol), "core-c runtime must own `{symbol}`");
    }
    let https_object = format!("runtime_https_openssl_core.{}", test_host_object_extension());
    assert!(
        !core_c_members.contains(&https_object),
        "core-c runtime archive should not retain hosted OpenSSL/HTTPS by default"
    );

    let https_temp = tempfile::tempdir().unwrap();
    let core_c_with_https = with_core_c_https_openssl_env(Some("1"), || {
        build_core_c_runtime_library(https_temp.path()).expect("core-c HTTPS runtime archive should build")
    });
    let core_c_https_members =
        archive_members(&core_c_with_https).expect("core-c HTTPS runtime archive members should be readable");
    assert!(
        core_c_https_members.contains(&https_object),
        "SIMPLE_CORE_C_INCLUDE_HTTPS_OPENSSL=1 should include the hosted OpenSSL/HTTPS capsule"
    );

    if let Some(simple_core) = find_abi_complete_simple_core_runtime_library() {
        assert!(
            runtime_archive_has_core_required_symbols(&simple_core),
            "discovered simple-core runtime archive is not ABI-complete: {}",
            simple_core.display()
        );
    }
}

#[test]
fn test_stage4_c_runtime_archive_includes_hosted_font_and_sqlite() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let archive = build_stage4_c_runtime_library(temp.path()).expect("Stage 4 C runtime archive should build");
    let symbols = archive_defined_symbols(&archive).expect("Stage 4 C runtime symbols should be readable");
    assert!(symbols.contains("rt_font_glyph_bitmap"));
    assert!(symbols.contains("rt_sqlite_open"));
    assert!(symbols.contains("spl_memtrack_enable"));
    assert!(symbols.contains("spl_memtrack_disable"));
    assert!(symbols.contains("spl_memtrack_snapshot"));
    assert!(symbols.contains("spl_memtrack_dump_since"));
}

#[test]
fn test_runtime_inputs_fingerprint_tracks_names_and_content() {
    let temp = tempfile::tempdir().unwrap();
    std::fs::write(temp.path().join("runtime.c"), b"one").unwrap();
    std::fs::write(temp.path().join("runtime.h"), b"header").unwrap();

    let initial = runtime_inputs_fingerprint(temp.path(), &["runtime.c", "runtime.h"]).unwrap();
    std::fs::write(temp.path().join("runtime.c"), b"two").unwrap();
    let changed_content = runtime_inputs_fingerprint(temp.path(), &["runtime.c", "runtime.h"]).unwrap();
    let changed_names = runtime_inputs_fingerprint(temp.path(), &["runtime.h", "runtime.c"]).unwrap();

    assert_ne!(initial, changed_content);
    assert_ne!(changed_content, changed_names);
}

/// A listed source includes files that the list does not name. A change in one
/// of them, in a subdirectory too, must not leave the old archive in the cache.
#[test]
fn test_runtime_inputs_fingerprint_tracks_unlisted_runtime_files() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("src").join("runtime");
    let abi = temp.path().join("src/compiler/70.backend/backend_plugin/abi");
    std::fs::create_dir_all(root.join("platform")).unwrap();
    std::fs::create_dir_all(&abi).unwrap();
    std::fs::write(root.join("a.c"), b"#include \"b.h\"\n").unwrap();
    let unlisted = [
        root.join("b.h"),
        root.join("included.c"),
        root.join("platform").join("p.h"),
        abi.join("simple_backend_plugin_v1.h"),
    ];
    for path in &unlisted {
        std::fs::write(path, b"one").unwrap();
    }
    std::fs::write(root.join("notes.md"), b"one").unwrap();

    let mut last = runtime_inputs_fingerprint(&root, &["a.c"]).unwrap();
    for path in &unlisted {
        std::fs::write(path, b"two").unwrap();
        let next = runtime_inputs_fingerprint(&root, &["a.c"]).unwrap();
        assert_ne!(last, next, "a change in {} was not seen", path.display());
        last = next;
    }
    std::fs::write(root.join("notes.md"), b"two").unwrap();
    assert_eq!(last, runtime_inputs_fingerprint(&root, &["a.c"]).unwrap());
    std::fs::remove_file(&unlisted[3]).unwrap();
    assert_ne!(last, runtime_inputs_fingerprint(&root, &["a.c"]).unwrap());
}

/// Two edits of the same length must not cancel. A digest that only multiplies
/// keeps a change in the last byte of a word in its top byte, and one value of
/// the last byte of the next word then restores the old digest.
#[test]
fn test_runtime_inputs_fingerprint_sees_two_edits_in_one_unlisted_file() {
    let temp = tempfile::tempdir().unwrap();
    std::fs::write(temp.path().join("a.c"), b"int a;\n").unwrap();
    let header = temp.path().join("b.h");
    let original = *b"#define A 0\n#define B 0\n";
    std::fs::write(&header, original).unwrap();
    let first = runtime_inputs_fingerprint(temp.path(), &["a.c"]).unwrap();

    let mut edited = original;
    edited[7] = b'4';
    for last in 0..=255_u8 {
        edited[15] = last;
        std::fs::write(&header, edited).unwrap();
        let next = runtime_inputs_fingerprint(temp.path(), &["a.c"]).unwrap();
        assert_ne!(first, next, "byte 7 changed and byte 15 set to {last} gave the first digest");
    }
}

/// An unlisted file that cannot be read does not stop the build; its name is
/// still part of the digest.
#[cfg(unix)]
#[test]
fn test_runtime_inputs_fingerprint_survives_a_dangling_link() {
    let temp = tempfile::tempdir().unwrap();
    std::fs::write(temp.path().join("a.c"), b"int a;\n").unwrap();
    let first = runtime_inputs_fingerprint(temp.path(), &["a.c"]).unwrap();

    std::os::unix::fs::symlink("user@host.1234:1", temp.path().join(".#a.c")).unwrap();
    let linked = runtime_inputs_fingerprint(temp.path(), &["a.c"]).expect("a dangling link is not an error");
    assert_ne!(first, linked);
    assert!(runtime_inputs_fingerprint(temp.path(), &["a.c", "gone.c"]).is_none());
}

#[test]
fn test_core_c_runtime_target_flags_cover_aarch64_atomics_and_riscv_vectors() {
    use simple_common::target::{Target, TargetArch, TargetOS};

    assert_eq!(
        core_c_target_flags(
            Target::new(TargetArch::Aarch64, TargetOS::Linux),
            "clang",
            "runtime_native.c",
            false
        ),
        ["-mno-outline-atomics"]
    );
    assert_eq!(
        core_c_target_flags(
            Target::new(TargetArch::Riscv64, TargetOS::Linux),
            "clang",
            "runtime_simd_dispatch.c",
            true
        ),
        ["-march=rv64gcv", "-mabi=lp64d"]
    );
    assert!(core_c_target_flags(
        Target::new(TargetArch::Riscv64, TargetOS::Linux),
        "clang",
        "runtime_native.c",
        true
    )
    .is_empty());
}

#[test]
fn test_windows_gnu_target_flag_is_only_for_clang_drivers() {
    use simple_common::platform::cc_detect::ToolDetectEnv;
    use simple_common::target::Target;

    let target = Target::parse("x86_64-pc-windows-gnu").unwrap();
    // Without CC, Windows GNU prefers the arch-matching llvm-mingw driver
    // (never bare `clang` which could hit an MSVC clang ahead on PATH).
    assert_eq!(
        target_c_compiler_with_env(target, &ToolDetectEnv::default()),
        "x86_64-w64-mingw32-clang"
    );
    let override_env = ToolDetectEnv {
        cc: Some("/custom/clang".to_string()),
        ..ToolDetectEnv::default()
    };
    assert_eq!(target_c_compiler_with_env(target, &override_env), "/custom/clang");
    assert_eq!(
        windows_gnu_target_flag(target, "clang"),
        Some("--target=x86_64-w64-windows-gnu")
    );
    assert_eq!(
        windows_gnu_target_flag(target, "x86_64-w64-mingw32-clang"),
        Some("--target=x86_64-w64-windows-gnu")
    );
    assert_eq!(windows_gnu_target_flag(target, "x86_64-w64-mingw32-gcc"), None);
    assert_eq!(windows_gnu_target_flag(target, "clang-cl"), None);
}

#[test]
fn test_windows_gnu_target_flag_follows_target_arch() {
    use simple_common::target::Target;

    for (triple, driver, flag) in [
        ("aarch64-pc-windows-gnullvm", "aarch64-w64-mingw32-clang", "--target=aarch64-w64-windows-gnu"),
        ("aarch64-w64-mingw32", "aarch64-w64-mingw32-clang", "--target=aarch64-w64-windows-gnu"),
        ("i686-pc-windows-gnu", "i686-w64-mingw32-clang", "--target=i686-w64-windows-gnu"),
        ("armv7-pc-windows-gnu", "armv7-w64-mingw32-clang", "--target=armv7-w64-windows-gnu"),
        ("x86_64-pc-windows-gnu", "x86_64-w64-mingw32-clang", "--target=x86_64-w64-windows-gnu"),
    ] {
        let target = Target::parse(triple).unwrap();
        assert_eq!(windows_gnu_target_flag(target, "clang"), Some(flag), "{triple}");
        assert_eq!(windows_gnu_target_flag(target, driver), Some(flag), "{triple}");
    }
}

fn write_fake_clang_tool(dir: &Path, name: &str, effective_triple: &str) -> PathBuf {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let path = dir.join(name);
        let script = format!(
            "#!/bin/sh\nif [ \"$1\" = \"--print-effective-triple\" ] || [ \"$1\" = \"-dumpmachine\" ]; then\n  echo \"{effective_triple}\"\nfi\nexit 0\n"
        );
        std::fs::write(&path, script).unwrap();
        let mut perms = std::fs::metadata(&path).unwrap().permissions();
        perms.set_mode(0o755);
        std::fs::set_permissions(&path, perms).unwrap();
        path
    }
    #[cfg(windows)]
    {
        let path = dir.join(format!("{name}.cmd"));
        let script = format!(
            "@echo off\r\nif \"%1\"==\"--print-effective-triple\" echo {effective_triple}\r\nif \"%1\"==\"-dumpmachine\" echo {effective_triple}\r\nexit /b 0\r\n"
        );
        std::fs::write(&path, script).unwrap();
        path
    }
}

#[test]
fn test_windows_gnu_target_compiler_prefers_arch_llvm_mingw_and_rejects_msvc_clang() {
    use simple_common::platform::cc_detect::ToolDetectEnv;
    use simple_common::target::Target;

    let temp = tempfile::tempdir().unwrap();
    let msvc_bin = temp.path().join("llvm-msvc").join("bin");
    let mingw_bin = temp.path().join("llvm-mingw").join("bin");
    std::fs::create_dir_all(&msvc_bin).unwrap();
    std::fs::create_dir_all(&mingw_bin).unwrap();

    // Put MSVC-target clang ahead of llvm-mingw on PATH, mirroring windows-llvm-23.1.1.shs.
    let msvc_clang = write_fake_clang_tool(&msvc_bin, "clang", "x86_64-pc-windows-msvc");
    let _mingw_clang = write_fake_clang_tool(&mingw_bin, "clang", "x86_64-w64-windows-gnu");
    let i686_cc = write_fake_clang_tool(&mingw_bin, "i686-w64-mingw32-clang", "i686-w64-windows-gnu");
    let x86_64_cc = write_fake_clang_tool(&mingw_bin, "x86_64-w64-mingw32-clang", "x86_64-w64-windows-gnu");
    let aarch64_cc = write_fake_clang_tool(&mingw_bin, "aarch64-w64-mingw32-clang", "aarch64-w64-windows-gnu");
    let i686_cxx = write_fake_clang_tool(&mingw_bin, "i686-w64-mingw32-clang++", "i686-w64-windows-gnu");

    let joined_path = std::env::join_paths([&msvc_bin, &mingw_bin]).unwrap();
    let path_env = ToolDetectEnv {
        path: Some(joined_path),
        ..ToolDetectEnv::default()
    };

    for (triple, expected_path, expected_flag) in [
        ("i686-pc-windows-gnu", &i686_cc, "--target=i686-w64-windows-gnu"),
        ("x86_64-pc-windows-gnu", &x86_64_cc, "--target=x86_64-w64-windows-gnu"),
        ("aarch64-pc-windows-gnu", &aarch64_cc, "--target=aarch64-w64-windows-gnu"),
    ] {
        let target = Target::parse(triple).unwrap();
        let selected = target_c_compiler_with_env(target, &path_env);
        assert_eq!(Path::new(&selected), expected_path.as_path(), "{triple}");
        assert_ne!(Path::new(&selected), msvc_clang.as_path(), "{triple}");
        assert_eq!(windows_gnu_target_flag(target, &selected), Some(expected_flag), "{triple}");
    }
    assert_eq!(
        Path::new(&target_cxx_compiler_with_env(Target::parse("i686-pc-windows-gnu").unwrap(), &path_env)),
        i686_cxx.as_path()
    );

    // When ONLY MSVC clang exists on PATH (no llvm-mingw anywhere), fail closed on the
    // arch-matching llvm-mingw driver name and never fall back to MSVC clang.
    let msvc_only_env = ToolDetectEnv {
        path: Some(msvc_bin.as_os_str().to_os_string()),
        ..ToolDetectEnv::default()
    };
    for (triple, expected_fallback) in [
        ("i686-pc-windows-gnu", "i686-w64-mingw32-clang"),
        ("x86_64-pc-windows-gnu", "x86_64-w64-mingw32-clang"),
        ("aarch64-pc-windows-gnu", "aarch64-w64-mingw32-clang"),
    ] {
        let selected = target_c_compiler_with_env(Target::parse(triple).unwrap(), &msvc_only_env);
        assert_eq!(selected, expected_fallback, "{triple}");
    }

    // Also discover <arch>-w64-mingw32-clang from $HOME/.simple/toolchains/llvm-mingw-*/bin
    // even when llvm-mingw is absent from PATH and MSVC clang is first on PATH.
    let home = temp.path().join("home");
    let home_mingw_bin = home
        .join(".simple")
        .join("toolchains")
        .join("llvm-mingw-20260922-ucrt-x86_64")
        .join("bin");
    std::fs::create_dir_all(&home_mingw_bin).unwrap();
    let home_i686_cc = write_fake_clang_tool(&home_mingw_bin, "i686-w64-mingw32-clang", "i686-w64-windows-gnu");
    let home_env = ToolDetectEnv {
        path: Some(msvc_bin.as_os_str().to_os_string()),
        home_dir: Some(home),
        ..ToolDetectEnv::default()
    };
    assert_eq!(
        Path::new(&target_c_compiler_with_env(Target::parse("i686-pc-windows-gnu").unwrap(), &home_env)),
        home_i686_cc.as_path()
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn run_required_abi_probe(repo_root: &Path, temp_root: &Path, runtime: &Path, label: &str) {
    let source = temp_root.join(format!("{label}_abi_probe.c"));
    let exe = temp_root.join(format!("{label}_abi_probe"));

    std::fs::write(
        &source,
        r#"
#include <stdint.h>
#include <string.h>
#include "runtime.h"

int main(int argc, char** argv) {
    __simple_runtime_init();
    if (argc > 1 && strcmp(argv[1], "--oom-array") == 0) {
        if (rt_array_new(100000001LL) != NULL) return 42;
        __simple_runtime_shutdown();
        return 0;
    }
    if (argc > 1 && strcmp(argv[1], "--oom-string") == 0) {
        if (rt_string_new((const uint8_t*)"x", UINT64_MAX) != rt_value_nil()) return 58;
        __simple_runtime_shutdown();
        return 0;
    }
    if (rt_value_as_int(rt_value_int(-7)) != -7) return 9;
    SplArray* values = rt_array_new(2);
    if (!values) return 10;
    if (!rt_array_push(values, rt_value_int(10))) return 11;
    if (!rt_array_push(values, rt_value_int(20))) return 12;
    if (rt_index_get((int64_t)values, rt_value_int(1)) != rt_value_int(20)) return 13;
    if (rt_index_get((int64_t)values, rt_value_int(-1)) != rt_value_int(20)) return 14;
    if (!rt_index_set((int64_t)values, rt_value_int(-1), rt_value_int(21))) return 15;
    if (rt_index_get((int64_t)values, rt_value_int(1)) != rt_value_int(21)) return 16;
    if (rt_array_last(values) != rt_value_int(21)) return 70;
    if (rt_array_last(rt_array_new(0)) != rt_value_nil()) return 71;
    if (rt_index_get((int64_t)values, rt_value_int(-3)) != rt_value_nil()) return 17;
    if (rt_index_set((int64_t)values, rt_value_int(2), rt_value_int(99))) return 18;
    if (rt_index_get((int64_t)values, rt_value_nil()) != rt_value_nil()) return 19;
    SplArray* tail = rt_array_new(1);
    if (!tail || !rt_array_push(tail, rt_value_int(30))) return 20;
    SplArray* joined = rt_array_concat(values, tail);
    if (!joined || rt_array_len(joined) != 3) return 21;
    if (rt_array_get(joined, 0) != rt_value_int(10)) return 22;
    if (rt_array_get(joined, 1) != rt_value_int(21)) return 23;
    if (rt_array_get(joined, 2) != rt_value_int(30)) return 24;
    if (rt_array_len(values) != 2 || rt_array_len(tail) != 1) return 25;
    SplArray* byte_left = rt_byte_array_new(2);
    SplArray* byte_right = rt_byte_array_new(1);
    if (!byte_left || !byte_right) return 26;
    if (!rt_array_push(byte_left, rt_value_int('a')) || !rt_array_push(byte_left, rt_value_int('b'))) return 27;
    if (!rt_array_push(byte_right, rt_value_int('c'))) return 28;
    SplArray* byte_joined = rt_array_concat(byte_left, byte_right);
    if (!byte_joined || rt_array_len(byte_joined) != 3) return 29;
    if (rt_bytes_u8_at(byte_joined, 0) != 'a' || rt_bytes_u8_at(byte_joined, 2) != 'c') return 30;
    if (rt_array_concat(NULL, byte_right) != NULL) return 31;
    if (!rt_array_clear(joined) || rt_array_len(joined) != 0) return 32;
    if (rt_array_clear(NULL)) return 33;
    SplArray* mixed = rt_array_concat(tail, byte_left);
    if (!mixed || rt_array_len(mixed) != 3) return 34;
    if (rt_array_get(mixed, 0) != rt_value_int(30) || rt_array_get(mixed, 1) != rt_value_int('a')) return 35;
    SplArray* words_left = rt_array_new_with_cap_u64(1);
    SplArray* words_right = rt_array_new_with_cap_u64(1);
    if (!words_left || !words_right) return 36;
    if (!rt_typed_words_u64_push(words_left, 0x100000000LL)) return 37;
    if (!rt_typed_words_u64_push(words_right, -1LL)) return 38;
    SplArray* words_joined = rt_array_concat(words_left, words_right);
    if (!words_joined || rt_array_len(words_joined) != 2) return 39;
    if (rt_typed_words_u64_at(words_joined, 0) != 0x100000000LL ||
        rt_typed_words_u64_at(words_joined, 1) != -1LL) return 40;
    SplArray* mixed_words = rt_array_concat(words_left, tail);
    if (!mixed_words || rt_array_len(mixed_words) != 2) return 41;
    if (rt_value_as_int(rt_array_get(mixed_words, 0)) != 0x100000000LL ||
        rt_array_get(mixed_words, 1) != rt_value_int(30)) return 73;
    int64_t abc = rt_string_new((const uint8_t*)"abc", 3);
    SplArray* bytes = (SplArray*)(uintptr_t)rt_string_bytes(abc);
    if (rt_array_len(bytes) != 3) return 43;
    if (rt_array_get(bytes, 1) != rt_value_int('b') || rt_bytes_u8_at(bytes, 1) != 'b') return 44;
    int64_t utf8_chars_text = rt_string_new((const uint8_t*)"a\xC3\xA9", 3);
    SplArray* chars = (SplArray*)(uintptr_t)rt_string_chars(utf8_chars_text);
    if (rt_array_len(chars) != 2) return 45;
    int64_t second_char = rt_array_get(chars, 1);
    if (rt_string_len(second_char) != 2 || memcmp(rt_string_data(second_char), "\xC3\xA9", 2) != 0) return 46;
    int64_t keyword_text = rt_string_new((const uint8_t*)"fn", 2);
    SplArray* keyword_chars = (SplArray*)(uintptr_t)rt_string_chars(keyword_text);
    int64_t keyword_slice = rt_slice((int64_t)(uintptr_t)keyword_chars, 0, 2, 1);
    int64_t keyword_join = rt_string_join(keyword_slice, rt_string_new(NULL, 0));
    if (rt_string_len(keyword_join) != 2 || memcmp(rt_string_data(keyword_join), "fn", 2) != 0) return 47;
    if (!rt_is_none(rt_value_nil()) || rt_is_none(rt_value_int(1))) return 48;
    /* Raw 0 IS rt_value_int(0) (nil is the special sentinel), so it is a present
       payload: rt_is_none must say no. Pins the typed-Option contract documented
       at rt_is_none (enum id 1, Some=0/None=1; raw zero stays present). */
    if (rt_is_none(0) || !rt_is_some(0) || !rt_is_some(rt_value_int(1))) return 49;
    if (!rt_is_none(rt_enum_new(1, 1, rt_value_nil())) || rt_is_none(rt_enum_new(1, 0, rt_value_int(0)))) return 72;
    int64_t byte_stride = rt_slice((int64_t)(uintptr_t)byte_left, 0, 2, 2);
    if (rt_array_len((SplArray*)(uintptr_t)byte_stride) != 1 ||
        rt_bytes_u8_at((SplArray*)(uintptr_t)byte_stride, 0) != 'a') return 50;
    int64_t empty_bytes = rt_slice((int64_t)(uintptr_t)byte_left, 0, 0, 1);
    if (!rt_typed_bytes_u8_push((SplArray*)(uintptr_t)empty_bytes, 'z') ||
        rt_bytes_u8_at((SplArray*)(uintptr_t)empty_bytes, 0) != 'z') return 51;
    int64_t empty_words = rt_slice((int64_t)(uintptr_t)words_joined, 0, 0, 1);
    if (!rt_typed_words_u64_push((SplArray*)(uintptr_t)empty_words, 0x100000001LL) ||
        rt_typed_words_u64_at((SplArray*)(uintptr_t)empty_words, 0) != 0x100000001LL) return 52;
    int64_t joined_path = rt_path_join((const uint8_t*)"/tmp/cache", 10, (const uint8_t*)"object", 6);
    if (rt_string_len(joined_path) != 17 ||
        memcmp(rt_string_data(joined_path), "/tmp/cache/object", 17) != 0) return 53;
    int64_t absolute_path = rt_path_join((const uint8_t*)"/tmp/cache", 10, (const uint8_t*)"/etc/config", 11);
    if (rt_string_len(absolute_path) != 11 ||
        memcmp(rt_string_data(absolute_path), "/etc/config", 11) != 0) return 54;
    int64_t empty_right_path = rt_path_join((const uint8_t*)"/tmp/cache/", 11, NULL, 0);
    if (rt_string_len(empty_right_path) != 11 ||
        memcmp(rt_string_data(empty_right_path), "/tmp/cache/", 11) != 0) return 55;
    int64_t empty_left_path = rt_path_join((const uint8_t*)"", 0, (const uint8_t*)"object", 6);
    if (rt_string_len(empty_left_path) != 6 ||
        memcmp(rt_string_data(empty_left_path), "object", 6) != 0) return 56;
    int64_t single_separator_path = rt_path_join((const uint8_t*)"/tmp/cache/", 11, (const uint8_t*)"object", 6);
    if (rt_string_len(single_separator_path) != 17 ||
        memcmp(rt_string_data(single_separator_path), "/tmp/cache/object", 17) != 0) return 57;
    int64_t out = rt_string_new((const uint8_t*)"out:", 4);
    int64_t err = rt_string_new((const uint8_t*)"err", 3);
    rt_stdout_write(out);
    print_raw(stdin_read_char());
    rt_print_value(rt_value_int(7));
    rt_print_value(rt_value_bool(1));
    rt_print_value(rt_value_nil());
    rt_stdout_flush();
    rt_stderr_write(err);
    rt_stderr_flush();
    __simple_runtime_shutdown();
    return 0;
}
"#,
    )
    .unwrap();

    let status = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root.join("src/runtime"))
        .arg(&source)
        .arg(runtime)
        .args(["-lpthread", "-ldl", "-lm"])
        .arg("-o")
        .arg(&exe)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile {label} ABI probe");

    let mut child = std::process::Command::new(&exe)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        child.stdin.as_mut().unwrap().write_all(b"Z").unwrap();
    }
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{label} ABI probe exited unsuccessfully: status={} stdout={:?} stderr={:?}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&output.stdout), "out:Z7true");
    assert_eq!(String::from_utf8_lossy(&output.stderr), "err");

    // Since commit c32843cb55, the hosted C runtime (`core_c`) stops with
    // exit code 1 and `panic: out of memory: ...` on over-capacity array and
    // string allocations rather than returning NULL/nil. Verify those bounds
    // in separate child processes so the main ABI probe completes cleanly.
    for (flag, expected_stderr) in [
        ("--oom-array", "panic: out of memory: array: 100000001 x 8 bytes"),
        ("--oom-string", "panic: out of memory: text:"),
    ] {
        let oom_out = std::process::Command::new(&exe)
            .arg(flag)
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&oom_out.stdout);
        let stderr = String::from_utf8_lossy(&oom_out.stderr);
        if label == "core_c" {
            assert_eq!(
                oom_out.status.code(),
                Some(1),
                "{label} ABI probe {flag} should stop with exit 1: status={} stdout={:?} stderr={:?}",
                oom_out.status,
                stdout,
                stderr
            );
            assert!(
                stdout.is_empty(),
                "{label} ABI probe {flag} should emit empty stdout, got {:?}",
                stdout
            );
            assert!(
                stderr.contains(expected_stderr),
                "{label} ABI probe {flag} stderr missing {:?}: got {:?}",
                expected_stderr,
                stderr
            );
        } else {
            let returned_sentinel = oom_out.status.success();
            let stopped_oom = oom_out.status.code() == Some(1) && stderr.contains("panic: out of memory:");
            assert!(
                returned_sentinel || stopped_oom,
                "{label} ABI probe {flag} neither returned sentinel nor stopped with OOM: status={} stdout={:?} stderr={:?}",
                oom_out.status,
                stdout,
                stderr
            );
        }
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_core_lane_runtime_required_abi_stdout_stderr_and_values() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let temp = tempfile::tempdir().unwrap();
    let core_c =
        build_core_c_runtime_library(&temp.path().join("core_c")).expect("core-c runtime archive should build");

    run_required_abi_probe(&repo_root, temp.path(), &core_c, "core_c");

    if let Some(simple_core) = find_abi_complete_simple_core_runtime_library() {
        run_required_abi_probe(&repo_root, temp.path(), &simple_core, "simple_core");
    }
}

#[test]
fn test_find_native_all_library_does_not_search_compiler_rust_target() {
    let temp = tempfile::tempdir().unwrap();
    let debug_dir = temp.path().join("src/compiler_rust/target/debug");
    let release_dir = temp.path().join("src/compiler_rust/target/release");
    std::fs::create_dir_all(&debug_dir).unwrap();
    std::fs::create_dir_all(&release_dir).unwrap();

    let empty_debug = debug_dir.join("libsimple_native_all.a");
    let release = release_dir.join("libsimple_native_all.a");
    std::fs::write(&empty_debug, b"").unwrap();
    std::fs::write(&release, b"real archive").unwrap();

    let selected = with_current_dir(temp.path(), find_native_all_library);
    assert!(selected.is_none());
}

#[cfg(target_os = "linux")]
#[test]
fn test_requested_symbol_owners_reject_empty_request() {
    let error = super::tools::validate_requested_symbol_owners(&[], &[]).unwrap_err();

    assert_eq!(error, "Stage4 requested symbol set is empty");
}

#[cfg(target_os = "linux")]
#[test]
fn test_requested_symbol_owners_are_stable_sorted_and_unique() {
    let temp = tempfile::tempdir().unwrap();
    let later = build_compiler_backfill_test_archive(temp.path(), "later", &["void requested_z(void) {}\n"]);
    let earlier = build_compiler_backfill_test_archive(temp.path(), "earlier", &["void requested_a(void) {}\n"]);

    let owners = super::tools::validate_requested_symbol_owners(
        &[("later", &later), ("earlier", &earlier)],
        &["requested_z", "requested_a", "requested_z"],
    )
    .unwrap();

    assert_eq!(
        owners.into_iter().collect::<Vec<_>>(),
        vec![
            ("requested_a".to_string(), "earlier".to_string()),
            ("requested_z".to_string(), "later".to_string()),
        ]
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_requested_symbol_owners_reject_missing_symbols_in_stable_order() {
    let temp = tempfile::tempdir().unwrap();
    let archive = build_compiler_backfill_test_archive(temp.path(), "owned", &["void requested_owned(void) {}\n"]);

    let error = super::tools::validate_requested_symbol_owners(
        &[("owned", &archive)],
        &["requested_missing_z", "requested_missing_a"],
    )
    .unwrap_err();

    assert_eq!(
        error,
        "Stage4 requested symbols have no archive owner: requested_missing_a, requested_missing_z"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_requested_symbol_owners_reject_duplicate_owners() {
    let temp = tempfile::tempdir().unwrap();
    let first = build_compiler_backfill_test_archive(temp.path(), "first_owner", &["void requested_shared(void) {}\n"]);
    let second =
        build_compiler_backfill_test_archive(temp.path(), "second_owner", &["void requested_shared(void) {}\n"]);

    let error = super::tools::validate_requested_symbol_owners(
        &[("first", &first), ("second", &second)],
        &["requested_shared"],
    )
    .unwrap_err();

    assert_eq!(
        error,
        "Stage4 archive overlap: `requested_shared` is defined by both first and second"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_keeps_exact_manifest_and_localizes_dependency_closure() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "compiler",
        &[r#"
void hidden_helper(void) {}
void rt_cranelift_requested_hook(void) { hidden_helper(); }
void spl_cranelift_new_aot_module_config_v2(void) { hidden_helper(); }
void spl_cranelift_aot_isa_feature_v2(void) { hidden_helper(); }
void spl_cranelift_aot_opt_level_v2(void) { hidden_helper(); }
__attribute__((constructor)) static void compiler_ctor(void) { hidden_helper(); }
"#],
    );
    let provider = build_compiler_backfill_test_archive(temp.path(), "provider", &["void provider_only(void) {}\n"]);
    let output_dir = temp.path().join("output");

    let output = build_compiler_backfill_archive(&compiler, &[provider], &output_dir).unwrap();
    assert_eq!(output, output_dir.join("libsimple_compiler_backfill.a"));
    let (defined, undefined) = super::tools::archive_global_symbols(&output).unwrap();
    assert_eq!(defined.get("rt_cranelift_requested_hook"), Some(&1));
    assert_eq!(defined.get("spl_cranelift_new_aot_module_config_v2"), Some(&1));
    assert_eq!(defined.get("spl_cranelift_aot_isa_feature_v2"), Some(&1));
    assert_eq!(defined.get("spl_cranelift_aot_opt_level_v2"), Some(&1));
    assert!(!defined.contains_key("hidden_helper"));
    assert_eq!(defined.len(), 4);
    assert!(!undefined
        .iter()
        .any(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_")));
    assert_eq!(archive_members(&output).unwrap(), ["compiler_backfill_local.o"]);
    let symbols = nm_command().unwrap().arg("--defined-only").arg(&output).output().unwrap();
    assert!(symbols.status.success());
    let symbols = String::from_utf8_lossy(&symbols.stdout);
    assert!(symbols.lines().any(|line| {
        let fields: Vec<&str> = line.split_whitespace().collect();
        matches!(fields.as_slice(), [_address, "t", "hidden_helper"])
    }));
    assert!(!symbols.contains("__simple_compiler_backfill_private_"));
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_rejects_missing_derived_contract() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(temp.path(), "compiler", &["void requested_hook(void) {}\n"]);
    let output_dir = temp.path().join("output");

    let error = build_compiler_backfill_archive(&compiler, &[], &output_dir).unwrap_err();
    assert!(error.contains("defines no rt_cranelift_* exports"));
    assert!(!output_dir.join("libsimple_compiler_backfill.a").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_requires_each_export_exactly_once() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "compiler",
        &[
            "void rt_cranelift_requested_hook(void) {}\n",
            "void rt_cranelift_requested_hook(void) {}\n",
        ],
    );

    let error = build_compiler_backfill_archive(&compiler, &[], &temp.path().join("output")).unwrap_err();
    assert!(error.contains("must be defined exactly once"));
    assert!(error.contains("found 2"));
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_rejects_runtime_provider_dependencies() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "compiler",
        &["extern void rt_missing(void); void rt_cranelift_requested_hook(void) { rt_missing(); }\n"],
    );

    let error = build_compiler_backfill_archive(&compiler, &[], &temp.path().join("output")).unwrap_err();
    assert!(error.contains("runtime/provider ownership outside the manifest"));
    assert!(error.contains("rt_missing"));
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_rejects_same_archive_runtime_laundering() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "compiler",
        &[
            "extern void rt_hidden_runtime(void); void rt_cranelift_requested_hook(void) { rt_hidden_runtime(); }\n",
            "void rt_hidden_runtime(void) {}\n",
        ],
    );
    let output_dir = temp.path().join("output");

    let error = build_compiler_backfill_archive(&compiler, &[], &output_dir).unwrap_err();
    assert!(error.contains("runtime/provider ownership outside the manifest"));
    assert!(error.contains("rt_hidden_runtime"));
    assert!(!output_dir.join("libsimple_compiler_backfill.a").exists());
}

#[cfg(target_os = "linux")]
#[test]
fn test_compiler_backfill_archive_rejects_provider_symbol_overlap() {
    let temp = tempfile::tempdir().unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "compiler",
        &["void rt_cranelift_requested_hook(void) {}\n"],
    );
    let provider = build_compiler_backfill_test_archive(
        temp.path(),
        "provider",
        &["void rt_cranelift_requested_hook(void) {}\n"],
    );

    let error =
        build_compiler_backfill_archive(&compiler, std::slice::from_ref(&provider), &temp.path().join("output"))
            .unwrap_err();
    assert!(error.contains(&provider.display().to_string()));
    assert!(error.contains("rt_cranelift_requested_hook"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_compiler_core_c_omits_cranelift_stubs() {
    let temp = tempfile::tempdir().unwrap();
    let runtime = super::tools::build_stage4_compiler_core_c_runtime_library(temp.path())
        .expect("Stage4 compiler core-C archive should build");
    let members = archive_members(&runtime).unwrap();
    assert!(!members.iter().any(|member| member == "runtime_cranelift_bridge_stub.o"));
    let (defined, _) = super::tools::archive_global_symbols(&runtime).unwrap();
    assert!(defined.contains_key("rt_string_new"));
    assert!(!defined.keys().any(|symbol| symbol.starts_with("rt_cranelift_") || symbol.starts_with("spl_cranelift_")));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_provider_archives_have_exact_members_and_contracts() {
    let temp = tempfile::tempdir().unwrap();
    let archives = build_stage4_cli_c_provider_archives(temp.path()).unwrap();
    let expected = [
        ("libsimple_stage4_time.a", "runtime_timestamp.o", "runtime_timestamp.c"),
        ("libsimple_stage4_sqlite.a", "runtime_sqlite.o", "runtime_sqlite.c"),
    ];
    assert_eq!(archives.len(), expected.len());
    for (archive, (archive_name, member_name, source_name)) in archives.iter().zip(expected) {
        assert_eq!(archive.file_name().and_then(|name| name.to_str()), Some(archive_name));
        assert_eq!(archive_members(archive).unwrap(), [member_name]);
        super::tools::validate_stage4_cli_c_provider_archive_contract(archive, source_name).unwrap();
    }
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_providers_are_disjoint_from_current_core_c() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    let compiler = build_compiler_backfill_test_archive(
        temp.path(),
        "stage4_clean_compiler",
        &["void rt_cranelift_requested_hook(void) {}\n"],
    );
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();

    let (core_defined, _) = super::tools::archive_global_symbols(&core).unwrap();
    for symbol in [
        "copy_mem",
        "rt_alloc",
        "rt_free",
        "rt_mem_guard_stats",
        "rt_memcpy",
        "rt_memset",
        "rt_ptr_read_i32",
        "rt_ptr_read_i64",
        "rt_ptr_read_u8",
        "rt_ptr_write_bytes_raw",
        "rt_ptr_write_i16",
        "rt_ptr_write_i32",
        "rt_ptr_write_i64",
        "rt_ptr_write_u8",
        "rt_realloc",
        "rt_struct_alloc",
        "rt_struct_receiver_valid",
    ] {
        assert_eq!(
            core_defined.get(symbol),
            Some(&1),
            "core-C must have one memory provider for `{symbol}`"
        );
    }
    for symbol in [
        "rt_mem_harden_check_native",
        "rt_mem_profile_abi_version",
        "rt_mem_profile_features",
        "rt_ptr_read_i32",
        "rt_transient_raw_scope_begin",
        "rt_transient_raw_scope_end",
        "spl_i64_is_zero",
    ] {
        assert!(
            core_defined.contains_key(symbol),
            "core-C must retain runtime_memory export `{symbol}`"
        );
    }

    validate_stage4_cli_c_provider_archive_disjointness(&core, &compiler, &providers).unwrap();
}

#[test]
fn pure_simple_runtime_bundle_separates_memory_and_hosted_ownership() {
    let source = include_str!("../../../../../compiler/70.backend/backend/runtime_compiler.spl");
    for (memory_flag, standalone_flag, dynload_flag) in [
        (
            "comp_args.push(\"/DSIMPLE_RUNTIME_MEMORY_OWNER=1\")",
            "comp_args.push(\"/DSIMPLE_CORE_C_STANDALONE=1\")",
            "comp_args.push(\"/DSIMPLE_RUNTIME_DYNLOAD_OWNER=1\")",
        ),
        (
            "comp_args.push(\"-DSIMPLE_RUNTIME_MEMORY_OWNER=1\")",
            "comp_args.push(\"-DSIMPLE_CORE_C_STANDALONE=1\")",
            "comp_args.push(\"-DSIMPLE_RUNTIME_DYNLOAD_OWNER=1\")",
        ),
    ] {
        assert_eq!(
            source.matches(memory_flag).count(),
            1,
            "memory-owner flag must be emitted once per compiler flavor"
        );
        assert_eq!(
            source.matches(standalone_flag).count(),
            1,
            "memory-owner flag must be emitted once per compiler flavor"
        );
        assert_eq!(
            source.matches(dynload_flag).count(),
            1,
            "dynload-owner flag must be emitted once per compiler flavor"
        );
        assert!(
            source.find(memory_flag).unwrap() < source.find(standalone_flag).unwrap(),
            "memory ownership must be selected before the include_dynload-only standalone branch"
        );
        assert!(source.find(standalone_flag).unwrap() < source.find(dynload_flag).unwrap());
    }
    assert!(source.contains("if include_dynload or core_c_profile or include_stage4_legacy_compat:\n                # Only the standalone core-C composition"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn run_stage4_c_probe(
    root: &Path,
    name: &str,
    source_text: &str,
    archives: &[&Path],
    link_args: &[&str],
    run_args: &[&Path],
) {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let source = root.join(format!("{name}.c"));
    let executable = root.join(name);
    std::fs::write(&source, source_text).unwrap();
    let mut command = std::process::Command::new(find_c_compiler());
    command.arg("-I").arg(repo_root.join("src/runtime")).arg(&source);
    for archive in archives {
        command.arg(archive);
    }
    let compile = command.args(link_args).arg("-o").arg(&executable).output().unwrap();
    assert!(
        compile.status.success(),
        "failed to compile {name}: {}",
        String::from_utf8_lossy(&compile.stderr)
    );
    let output = std::process::Command::new(&executable).args(run_args).output().unwrap();
    assert!(
        output.status.success(),
        "{name} failed: status={} stdout={:?} stderr={:?}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_enum_id_hosted_c_runtime_behavior() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    run_stage4_c_probe(
        temp.path(),
        "hosted_enum_id_probe",
        r#"
#include <stdint.h>
#include "runtime.h"

int main(void) {
    int64_t value = rt_enum_new(7, 2, 11);
    if (rt_enum_id(value) != 7) return 1;
    if (rt_enum_id(0) != -1) return 2;
    return 0;
}
"#,
        &[core.as_path()],
        &["-lpthread", "-ldl", "-lm"],
        &[],
    );
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_enum_id_weak_c_runtime_behavior() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let runtime_root = repo_root.join("src/runtime");
    let temp = tempfile::tempdir().unwrap();
    let probe = temp.path().join("weak_enum_id_probe.c");
    let probe_object = temp.path().join("weak_enum_id_probe.o");
    let runtime_object = temp.path().join("runtime.o");
    let memtrack_object = temp.path().join("runtime_memtrack.o");
    let executable = temp.path().join("weak_enum_id_probe");
    let runtime_source = runtime_root.join("runtime.c");
    let memtrack_source = runtime_root.join("runtime_memtrack.c");
    std::fs::write(
        &probe,
        r#"
#include <stdint.h>
#include "runtime.h"

int main(void) {
    int64_t value = rt_enum_new(9, 3, 17);
    if (rt_enum_id(value) != 9) return 1;
    if (rt_enum_id(0) != -1) return 2;
    return 0;
}
"#,
    )
    .unwrap();
    let cc = find_c_compiler();
    for (source, object) in [
        (probe.as_path(), probe_object.as_path()),
        (runtime_source.as_path(), runtime_object.as_path()),
        (memtrack_source.as_path(), memtrack_object.as_path()),
    ] {
        let output = std::process::Command::new(&cc)
            .args(["-c", "-ffunction-sections", "-fdata-sections"])
            .arg("-I")
            .arg(&runtime_root)
            .arg(source)
            .arg("-o")
            .arg(object)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "failed to compile {}: {}",
            source.display(),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    let output = std::process::Command::new(&cc)
        .args(["-Wl,--gc-sections"])
        .arg(&probe_object)
        .arg(&runtime_object)
        .arg(&memtrack_object)
        .args(["-lpthread", "-ldl", "-lm"])
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "failed to link weak enum probe: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(std::process::Command::new(&executable).status().unwrap().success());
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_core_c_memtrack_provider_real_behavior() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    let dump = temp.path().join("memtrack.dump");
    run_stage4_c_probe(
        temp.path(),
        "stage4_memtrack_probe",
        r#"
#include <stdint.h>
#include "runtime_memtrack.h"

int main(int argc, char **argv) {
    int first = 1;
    int second = 2;
    if (argc != 2) return 1;
    spl_memtrack_reset();
    spl_memtrack_enable();
    if (!spl_memtrack_is_enabled()) return 2;
    int64_t snapshot = spl_memtrack_snapshot();
    spl_memtrack_record(&first, 12, "first");
    spl_memtrack_record(&second, 20, "second");
    if (spl_memtrack_count_since(snapshot) != 2) return 3;
    if (spl_memtrack_bytes_since(snapshot) != 32) return 4;
    if (spl_memtrack_live_count() != 2 || spl_memtrack_live_bytes() != 32) return 5;
    spl_memtrack_unrecord(&first);
    if (spl_memtrack_count_since(snapshot) != 1) return 6;
    if (spl_memtrack_bytes_since(snapshot) != 20) return 7;
    if (spl_memtrack_live_count() != 1 || spl_memtrack_live_bytes() != 20) return 8;
    spl_memtrack_dump_since(snapshot, argv[1]);
    spl_memtrack_reset();
    if (spl_memtrack_snapshot() != 0) return 9;
    if (spl_memtrack_live_count() != 0 || spl_memtrack_live_bytes() != 0) return 10;
    spl_memtrack_disable();
    return 0;
}
"#,
        &[core.as_path()],
        &[],
        &[dump.as_path()],
    );
    let dump_text = std::fs::read_to_string(dump).unwrap();
    assert!(dump_text.contains("20 second"));
    assert!(!dump_text.contains("first"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_sqlite_provider_round_trips_core_strings() {
    let temp = tempfile::tempdir().unwrap();
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    run_stage4_c_probe(
        temp.path(),
        "stage4_sqlite_probe",
        r#"
#include <stdint.h>
#include <string.h>
#include "runtime.h"

extern int64_t rt_sqlite_open_memory(void);
extern int64_t rt_sqlite_close(int64_t handle);
extern int64_t rt_sqlite_execute(int64_t connection, int64_t sql);
extern int64_t rt_sqlite_query(int64_t connection, int64_t sql);
extern int64_t rt_sqlite_query_next(int64_t statement);
extern void rt_sqlite_query_done(int64_t statement);
extern int64_t rt_sqlite_column_name(int64_t statement, int64_t index);
extern int64_t rt_sqlite_column_text(int64_t statement, int64_t index);
extern int64_t rt_sqlite_error_message(int64_t connection);

static int64_t text(const char *value) {
    return rt_string_new((const uint8_t *)value, strlen(value));
}

static int text_equals(int64_t value, const char *expected) {
    uint64_t len = strlen(expected);
    return rt_string_len(value) == (int64_t)len && memcmp(rt_string_data(value), expected, len) == 0;
}

static int text_contains(int64_t value, const char *needle) {
    uint64_t len = (uint64_t)rt_string_len(value);
    uint64_t needle_len = strlen(needle);
    const uint8_t *data = rt_string_data(value);
    if (!data || needle_len > len) return 0;
    for (uint64_t i = 0; i + needle_len <= len; i++) {
        if (memcmp(data + i, needle, needle_len) == 0) return 1;
    }
    return 0;
}

int main(void) {
    __simple_runtime_init();
    int64_t connection = rt_sqlite_open_memory();
    if (connection == rt_value_nil()) return 1;
    /* Scalar extern results cross RAW (untagged): runtime_sqlite.c from_int(v)
       is `v`, per its header comment, and std sqlite_sffi.spl tests `result == 1`.
       1 = success, 0 = failure. Comparing against rt_value_int(..) (the boxed
       in-runtime form) was the stale part of this probe. */
    if (rt_sqlite_execute(connection, text("CREATE TABLE item(label TEXT)")) != 1) return 2;
    if (rt_sqlite_execute(connection, text("INSERT INTO item VALUES ('hello')")) != 1) return 3;
    int64_t statement = rt_sqlite_query(connection, text("SELECT label AS item_name FROM item"));
    if (statement == rt_value_nil()) return 4;
    if (rt_sqlite_query_next(statement) != 1) return 5;
    int64_t index = 0;
    if (!text_equals(rt_sqlite_column_name(statement, index), "item_name")) return 6;
    if (!text_equals(rt_sqlite_column_text(statement, index), "hello")) return 7;
    rt_sqlite_query_done(statement);
    if (rt_sqlite_execute(connection, text("invalid sql")) != 0) return 8;
    if (!text_contains(rt_sqlite_error_message(connection), "syntax")) return 9;
    if (rt_sqlite_close(connection) != 1) return 10;
    __simple_runtime_shutdown();
    return 0;
}
"#,
        &[providers[1].as_path(), core.as_path()],
        &["-lsqlite3", "-lpthread", "-ldl", "-lm"],
        &[],
    );
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_provider_contract_rejects_unexpected_global_and_undefined() {
    let temp = tempfile::tempdir().unwrap();
    let archive = build_compiler_backfill_test_archive(
        temp.path(),
        "bad_sqlite_provider",
        &["extern void surprise(void); long rt_sqlite_open(long value) { surprise(); return value; } void unexpected_global(void) {}\n"],
    );

    let error =
        super::tools::validate_stage4_cli_c_provider_archive_contract(&archive, "runtime_sqlite.c").unwrap_err();
    assert!(error.contains("unexpected_global"));
    assert!(error.contains("missing undefined ["));
    assert!(error.contains("unexpected undefined [surprise]"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_provider_contract_rejects_constructor_and_duplicate_definition() {
    let temp = tempfile::tempdir().unwrap();
    let constructor = build_compiler_backfill_test_archive(
        temp.path(),
        "constructor_provider",
        &["__attribute__((constructor)) static void start(void) {} void rt_time_now_seconds_f64(void) {}\n"],
    );
    let error =
        super::tools::validate_stage4_cli_c_provider_archive_contract(&constructor, "runtime_timestamp.c").unwrap_err();
    assert!(error.contains("constructor/destructor sections"));

    let duplicate = build_compiler_backfill_test_archive(
        temp.path(),
        "duplicate_provider",
        &[
            "void rt_time_now_seconds_f64(void) {}\n",
            "void rt_time_now_seconds_f64(void) {}\n",
        ],
    );
    let error =
        super::tools::validate_stage4_cli_c_provider_archive_contract(&duplicate, "runtime_timestamp.c").unwrap_err();
    assert!(error.contains("rt_time_now_seconds_f64 (2)"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_provider_disjointness_rejects_overlap() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_compiler_backfill_test_archive(
        temp.path(),
        "stage4_core",
        &[r#"
long rt_string_new(void) { return 0; }
long rt_string_data(void) { return 0; }
double rt_time_now_seconds_f64(void) { return 0.0; }
"#],
    );
    let compiler =
        build_compiler_backfill_test_archive(temp.path(), "stage4_compiler", &["void compiler_only(void) {}\n"]);
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();

    let error = validate_stage4_cli_c_provider_archive_disjointness(&core, &compiler, &providers).unwrap_err();
    assert!(error.contains("`rt_time_now_seconds_f64`"));
    assert!(error.contains("both core and runtime_timestamp.c"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_cli_c_provider_disjointness_requires_exact_component_set() {
    let missing = Path::new("missing");
    let error = validate_stage4_cli_c_provider_archive_disjointness(missing, missing, &[]).unwrap_err();
    assert!(error.contains("requires exactly 2 providers (found 0)"));
}

#[test]
fn test_stage4_rust_runtime_selector_requires_staticlib() {
    let temp = tempfile::tempdir().unwrap();
    let deps = temp.path().join("deps");
    std::fs::create_dir_all(&deps).unwrap();
    let staticlib = deps.join("libsimple_runtime.a");
    std::fs::write(&staticlib, b"staticlib").unwrap();
    std::fs::write(deps.join("libsimple_runtime.rlib"), b"rlib").unwrap();

    assert_eq!(
        NativeProjectBuilder::stage4_rust_runtime_staticlib(temp.path()).unwrap(),
        staticlib
    );
    std::fs::remove_file(&staticlib).unwrap();
    let error = NativeProjectBuilder::stage4_rust_runtime_staticlib(temp.path()).unwrap_err();
    // The production message joins `deps/libsimple_runtime.a` verbatim, so on
    // Windows it mixes separators; render the expected path the same way.
    let reported = temp.path().join("deps/libsimple_runtime.a");
    assert!(error.contains(&reported.display().to_string()), "{error}");
    assert!(error.contains("staticlib"));
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_runtime_capsule_keeps_only_requested_globals() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_compiler_backfill_test_archive(
        temp.path(),
        "stage4_runtime_core",
        &[r#"
static void retained_helper(void) {}
void rt_capsule_root(void) { retained_helper(); }
__attribute__((constructor)) static void discarded_ctor(void) { retained_helper(); }
"#],
    );
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();
    let output = build_stage4_runtime_capsule_archive(
        &core,
        &providers,
        &["rt_time_now_seconds_f64".to_string(), "rt_capsule_root".to_string()],
        &temp.path().join("capsule"),
    )
    .unwrap();

    let (defined, undefined) = super::tools::archive_global_symbols(&output).unwrap();
    assert_eq!(
        defined,
        std::collections::BTreeMap::from([
            ("rt_capsule_root".to_string(), 1),
            ("rt_time_now_seconds_f64".to_string(), 1),
        ])
    );
    assert!(!undefined
        .iter()
        .any(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_")));
    assert_eq!(archive_members(&output).unwrap(), ["stage4_runtime_capsule_local.o"]);
}

/// The Stage4 entry stub writes argv through core-C.  Keep every public argv
/// reader in the same capsule: if one is localized, the Rust staticlib can
/// provide a different strong reader and commands silently see an empty argv.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_core_c_argv_capsule_exports_one_initialized_provider_family() {
    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();
    let requested = super::linker::STAGE4_CORE_C_ARGV_PROVIDER_SYMBOLS
        .iter()
        .map(|symbol| (*symbol).to_string())
        .collect::<Vec<_>>();
    let capsule =
        build_stage4_runtime_capsule_archive(&core, &providers, &requested, &temp.path().join("capsule")).unwrap();

    let (defined, undefined) = super::tools::archive_global_symbols(&capsule).unwrap();
    assert_eq!(
        defined,
        requested
            .iter()
            .map(|symbol| (symbol.clone(), 1))
            .collect::<std::collections::BTreeMap<_, _>>()
    );
    assert!(!undefined
        .iter()
        .any(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_")));

    run_stage4_c_probe(
        temp.path(),
        "stage4_core_c_argv_provider_probe",
        r#"
#include <string.h>
#include <stdint.h>

extern void rt_set_args(int, char **);
extern int64_t spl_arg_count(void);
extern const char *spl_get_arg(int64_t);
extern int64_t rt_cli_arg_count(void);

int main(void) {
    char first[] = "simple";
    char second[] = "native-build";
    char third[] = "--help";
    char *argv[] = { first, second, third };
    rt_set_args(3, argv);
    if (spl_arg_count() != 3 || rt_cli_arg_count() != 3) return 1;
    if (strcmp(spl_get_arg(1), "native-build") != 0) return 2;
    if (strcmp(spl_get_arg(2), "--help") != 0) return 3;
    return 0;
}
"#,
        &[&capsule],
        // Stage4 executables link -no-pie (linker.rs stage4 link flags); the
        // capsule is a non-PIC `-r` closure, so the probe must match.
        &["-no-pie", "-lm", "-lpthread", "-ldl"],
        &[],
    );
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_linux_exact_core_projects_fail_closed_platform_abi() {
    const REQUESTED: &[&str] = &[
        "rt_cocoa_layer_blend_rect",
        "rt_cocoa_layer_blur",
        "rt_cocoa_layer_create",
        "rt_cocoa_layer_gradient_v",
        "rt_cocoa_layer_read_pixel",
        "rt_cocoa_window_close",
        "rt_cocoa_window_new",
        "rt_win32_dib_create",
        "rt_win32_dib_fill_rect",
        "rt_win32_dib_present",
        "rt_win32_dib_present_rect",
        "rt_win32_window_close",
        "rt_win32_window_new",
    ];

    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    let providers = build_stage4_cli_c_provider_archives(&temp.path().join("providers")).unwrap();
    let requested: Vec<String> = REQUESTED.iter().map(|symbol| (*symbol).to_string()).collect();
    let capsule =
        build_stage4_runtime_capsule_archive(&core, &providers, &requested, &temp.path().join("capsule")).unwrap();

    let (defined, undefined) = super::tools::archive_global_symbols(&capsule).unwrap();
    assert_eq!(
        defined,
        REQUESTED
            .iter()
            .map(|symbol| ((*symbol).to_string(), 1))
            .collect::<std::collections::BTreeMap<_, _>>()
    );
    assert!(!undefined
        .iter()
        .any(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_")));

    run_stage4_c_probe(
        temp.path(),
        "stage4_fail_closed_platform_probe",
        r#"
#include <stdbool.h>
#include <stdint.h>

extern int64_t rt_cocoa_window_new(int64_t, int64_t, int64_t);
extern bool rt_cocoa_window_close(int64_t);
extern int64_t rt_cocoa_layer_create(int64_t, int64_t, int64_t, int64_t);
extern bool rt_cocoa_layer_blend_rect(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
extern int64_t rt_win32_window_new(int64_t, int64_t, int64_t);
extern bool rt_win32_window_close(int64_t);
extern int64_t rt_win32_dib_create(int64_t, int64_t, int64_t, int64_t);
extern bool rt_win32_dib_fill_rect(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);

int main(void) {
    if (rt_cocoa_window_new(1, 1, 0) != -1 || rt_cocoa_window_close(1)) return 1;
    if (rt_cocoa_layer_create(1, 1, 1, 0) != -1 || rt_cocoa_layer_blend_rect(1, 0, 0, 1, 1, 0, 0)) return 2;
    if (rt_win32_window_new(1, 1, 0) != -1 || rt_win32_window_close(1)) return 3;
    if (rt_win32_dib_create(1, 1, 1, 0) != -1 || rt_win32_dib_fill_rect(1, 0, 0, 1, 1, 0)) return 4;
    return 0;
}
"#,
        &[&capsule],
        &[],
        &[],
    );
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_rust_runtime_projection_allows_no_live_rust_roots() {
    let temp = tempfile::tempdir().unwrap();
    let output = build_stage4_rust_runtime_projection_archive(
        &temp.path().join("unneeded_runtime.a"),
        &[],
        &[],
        &temp.path().join("projection"),
    )
    .unwrap();

    assert!(archive_members(&output).unwrap().is_empty());
    let (defined, undefined) = super::tools::archive_global_symbols(&output).unwrap();
    assert!(defined.is_empty());
    assert!(undefined.is_empty());
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn test_stage4_rust_runtime_projection_keeps_roots_and_allowed_runtime_externals_only() {
    let temp = tempfile::tempdir().unwrap();
    let rust_runtime = build_compiler_backfill_test_archive(
        temp.path(),
        "stage4_rust_runtime_source",
        &[r#"
extern void rt_adjacent_capsule(void);
static void retained_helper(void) { rt_adjacent_capsule(); }
void rt_projected_root(void) { retained_helper(); }
void rt_unrequested_export(void) {}
__attribute__((constructor)) static void discarded_ctor(void) { rt_unrequested_export(); }
"#],
    );
    let output = build_stage4_rust_runtime_projection_archive(
        &rust_runtime,
        &["rt_projected_root".to_string()],
        &["rt_adjacent_capsule".to_string()],
        &temp.path().join("projection"),
    )
    .unwrap();

    let (defined, undefined) = super::tools::archive_global_symbols(&output).unwrap();
    assert_eq!(
        defined,
        std::collections::BTreeMap::from([("rt_projected_root".to_string(), 1)])
    );
    assert_eq!(
        undefined
            .iter()
            .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
            .cloned()
            .collect::<Vec<_>>(),
        ["rt_adjacent_capsule"]
    );
    assert_eq!(archive_members(&output).unwrap(), ["stage4_rust_runtime_local.o"]);
}

// Reproduces the macOS Stage4 link gate 2026-09-07: Rust's own C-ABI runtime
// exports (`#[no_mangle] pub extern "C" fn rt_array_get`, etc. in
// runtime/src/value/collections.rs) are always STRONG on stable Rust -- there
// is no portable `#[linkage = "weak"]`. When one of those symbols shares an
// object/codegen-unit with a requested root, `ld -r` cannot drop it from the
// closure, so it rides along even though nothing requested it. If that
// symbol is also owned by the core-C providers (an `allowed_external`
// runtime symbol), the projection must demote it to WEAK so the outer C
// definition can still win the final link -- the whole point of
// `allowed_external`. Before the 2026-09-07 fix this fixture failed with
// "Stage4 runtime capsule defines owner-provided runtime symbols STRONGLY".
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_stage4_rust_runtime_projection_weakens_owner_provided_passenger_symbol() {
    let temp = tempfile::tempdir().unwrap();
    // `rt_passenger_owned` sits in the SAME translation unit as the requested
    // root `rt_projected_root2`, mimicking a Rust codegen unit that bundles
    // multiple `#[no_mangle]` exports into one object: pulling in the root
    // for liveness necessarily pulls in the passenger too, strong and all.
    // Compile without `-ffunction-sections` so `rt_projected_root2` and
    // `rt_passenger_owned` share one `.text` section, forcing `ld -r`
    // (even with `--gc-sections`) to carry the passenger along so
    // `--weaken-symbols` is exercised.
    let rust_runtime = build_compiler_backfill_test_archive_with_sections(
        temp.path(),
        "stage4_rust_runtime_source2",
        &[r#"
void rt_projected_root2(void) { }
void rt_passenger_owned(void) { }
"#],
        false,
    );
    let output = build_stage4_rust_runtime_projection_archive(
        &rust_runtime,
        &["rt_projected_root2".to_string()],
        &["rt_passenger_owned".to_string()],
        &temp.path().join("projection2"),
    )
    .unwrap();

    let (defined, _undefined) = super::tools::archive_global_symbols(&output).unwrap();
    let weak = super::tools::archive_weak_global_symbols(&output).unwrap();
    assert!(
        defined.keys().any(|raw| raw.trim_start_matches('_') == "rt_passenger_owned"),
        "passenger symbol must still be present (kept global, not localized): {defined:?}"
    );
    assert!(
        weak.iter().any(|raw| raw.trim_start_matches('_') == "rt_passenger_owned"),
        "owner-provided passenger symbol must be demoted to WEAK so the outer C definition can override it, found strong: {weak:?}"
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_stage4_rust_runtime_projection_preserves_thread_packing_callback() {
    let temp = tempfile::tempdir().unwrap();
    let rust_runtime = build_compiler_backfill_test_archive(temp.path(), "packing_owner", &[
        // No root references the callback: the projection must explicitly
        // extract its separate archive member and keep the symbol global.
        "int rt_projected_root(void) { return 7; }\n",
        "void simple_note_user_threads_started(void) {}\nvoid rt_typed_words_i64_set(void) {}\n",
    ]);
    let projected = build_stage4_rust_runtime_projection_archive(&rust_runtime,
        &["rt_projected_root".to_string()], &[], &temp.path().join("projection")).unwrap();
    let (defined, _) = super::tools::archive_global_symbols(&projected).unwrap();
    let canonical: std::collections::BTreeMap<_, _> = defined.into_iter()
        .map(|(name, count)| (name.trim_start_matches('_').to_string(), count)).collect();
    assert_eq!(canonical, std::collections::BTreeMap::from([
        ("rt_projected_root".to_string(), 1),
        ("simple_note_user_threads_started".to_string(), 1),
    ]));
    let source = temp.path().join("mixed.c");
    let executable = temp.path().join("mixed");
    std::fs::write(&source, r#"
extern int rt_projected_root(void);
extern void simple_note_user_threads_started(void) __attribute__((weak));
int main(void) {
    if (!simple_note_user_threads_started || rt_projected_root() != 7) return 1;
    simple_note_user_threads_started();
    return 0;
}
"#).unwrap();
    let linked = std::process::Command::new(find_c_compiler())
        .arg(&source).arg(&projected).arg("-o").arg(&executable).output().unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    assert!(std::process::Command::new(&executable).status().unwrap().success());

    let incomplete = build_compiler_backfill_test_archive(temp.path(), "missing_packing_hook", &[
        "int rt_projected_root(void) { return 7; }\nvoid rt_typed_words_i64_push(void) {}\n",
    ]);
    let rejected = temp.path().join("rejected");
    let error = build_stage4_rust_runtime_projection_archive(&incomplete,
        &["rt_projected_root".to_string()], &[], &rejected).unwrap_err();
    assert!(error.contains("requires exactly one simple_note_user_threads_started definition; found 0"));
    assert!(!rejected.join("libsimple_stage4_rust_runtime.a").exists());
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_stage4_compiler_entry_authorization_requires_both_envs_and_exact_entry() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    let old_compiler_entry = std::env::var_os("SIMPLE_COMPILER_ENTRY_STAGE4");
    let temp = tempfile::tempdir().unwrap();
    let entry = temp.path().join("src/app/cli/native_build_main.spl");
    std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
    std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();
    let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("out")).entry_file(entry);

    unsafe {
        std::env::remove_var("SIMPLE_BOOTSTRAP");
        std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4");
        std::env::remove_var("SIMPLE_COMPILER_ENTRY_STAGE4");
    }
    assert!(!builder.is_authorized_stage4_compiler_entry());
    let driver_entry = temp.path().join("src/compiler/80.driver/main.spl");
    std::fs::create_dir_all(driver_entry.parent().unwrap()).unwrap();
    std::fs::write(&driver_entry, "fn main() -> i64: 0\n").unwrap();
    let driver_builder =
        NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("driver-out")).entry_file(driver_entry);
    assert!(!driver_builder.is_authorized_stage4_compiler_entry());
    unsafe { std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", "1") };
    assert!(driver_builder.is_authorized_stage4_compiler_entry());
    unsafe { std::env::remove_var("SIMPLE_COMPILER_ENTRY_STAGE4") };
    unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", "1") };
    assert!(!builder.is_authorized_stage4_compiler_entry());
    unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1") };
    assert!(builder.is_authorized_stage4_compiler_entry());

    let cli_entry = temp.path().join("src/app/cli/main.spl");
    std::fs::write(&cli_entry, "fn main() -> i64: 0\n").unwrap();
    let cli_builder =
        NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("cli-out")).entry_file(cli_entry);
    assert!(cli_builder.is_authorized_stage4_compiler_entry());

    let os_entry = temp.path().join("src/app/os/main.spl");
    std::fs::create_dir_all(os_entry.parent().unwrap()).unwrap();
    std::fs::write(&os_entry, "fn main() -> i64: 0\n").unwrap();
    let os_builder =
        NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("os-out")).entry_file(os_entry);
    assert!(os_builder.is_authorized_stage4_compiler_entry());

    let no_entry = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("no-entry-out"));
    assert!(!no_entry.is_authorized_stage4_compiler_entry());
    let other_entry = temp.path().join("src/app/cli/check_entry.spl");
    std::fs::write(&other_entry, "fn main() -> i64: 0\n").unwrap();
    let other = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("other-out"))
        .entry_file(other_entry);
    assert!(!other.is_authorized_stage4_compiler_entry());

    unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "true") };
    assert!(!builder.is_authorized_stage4_compiler_entry());
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
        std::env::set_var("SIMPLE_BOOTSTRAP", "true");
    }
    assert!(!builder.is_authorized_stage4_compiler_entry());
    unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", "1") };

    let spoof = temp.path().join("other/src/app/cli/main.spl");
    std::fs::create_dir_all(spoof.parent().unwrap()).unwrap();
    std::fs::write(&spoof, "fn main() -> i64: 0\n").unwrap();
    let spoof_builder =
        NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("spoof-out")).entry_file(spoof);
    assert!(!spoof_builder.is_authorized_stage4_compiler_entry());

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
    match old_compiler_entry {
        Some(value) => unsafe { std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_COMPILER_ENTRY_STAGE4") },
    }
}

/// The Stage4 compiler entry may link the SHARED runtime.
///
/// Pre-fix this test fails at the lane assertion: `dynamic-runtime` was not a
/// name `resolve_runtime_lane` knew, so it fell through to `core-c-bootstrap`,
/// and `selected_runtime_library` then short-circuited every authorized Stage4
/// entry onto the core-C static archive -- hard-erroring "Stage4 compiler entry
/// requires the core-c-bootstrap runtime lane" for any other lane. The shared
/// `libsimple_runtime.so` was therefore unreachable and the Stage4 link died
/// with 167 unresolved `rt_*` symbols. Simple does not unwind, so nothing about
/// that archive was load-bearing for the compiler binary.
///
/// The other two assertions pin the scope of the change: the lane is refused for
/// a non-Stage4 entry, and it is never inferred -- only an explicit
/// `--runtime-bundle dynamic-runtime` selects it.
#[cfg(target_os = "linux")]
#[test]
fn test_stage4_compiler_entry_dynamic_runtime_lane_selects_the_shared_library() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_compiler_entry = std::env::var_os("SIMPLE_COMPILER_ENTRY_STAGE4");
    let old_bundle = std::env::var_os("SIMPLE_NATIVE_RUNTIME_BUNDLE");
    let old_runtime_path = std::env::var_os("SIMPLE_RUNTIME_PATH");
    unsafe {
        std::env::remove_var("SIMPLE_NATIVE_RUNTIME_BUNDLE");
        std::env::remove_var("SIMPLE_RUNTIME_PATH");
        std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", "1");
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_dir = temp.path().join("runtime");
    std::fs::create_dir_all(&runtime_dir).unwrap();
    let shared = runtime_dir.join("libsimple_runtime.so");
    std::fs::write(&shared, b"\x7fELF-not-really-but-non-empty").unwrap();

    let entry = temp.path().join("src/compiler/80.driver/main.spl");
    std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
    std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();

    let dynamic_config = NativeBuildConfig {
        runtime_path: Some(runtime_dir.clone()),
        runtime_bundle: "dynamic-runtime".to_string(),
        ..Default::default()
    };
    let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("out/simple"))
        .config(dynamic_config)
        .entry_file(entry.clone());
    assert!(builder.is_authorized_stage4_compiler_entry());
    assert_eq!(builder.resolve_runtime_lane().display_name(), "dynamic-runtime");

    // THE regression assertion: pre-fix this was
    // Err("Stage4 compiler entry requires the core-c-bootstrap runtime lane").
    let (selected, is_native_all) = builder
        .selected_runtime_library(temp.path())
        .expect("the Stage4 compiler entry must be allowed onto the dynamic runtime lane")
        .expect("the dynamic lane must select a runtime library");
    assert_eq!(selected, shared);
    assert!(!is_native_all);

    // Scope 1: the lane is refused for an entry that is not the Stage4 compiler.
    let other_entry = temp.path().join("src/app/tool/main.spl");
    std::fs::create_dir_all(other_entry.parent().unwrap()).unwrap();
    std::fs::write(&other_entry, "fn main() -> i64: 0\n").unwrap();
    let other_config = NativeBuildConfig {
        runtime_path: Some(runtime_dir.clone()),
        runtime_bundle: "dynamic-runtime".to_string(),
        ..Default::default()
    };
    let other = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("other-out"))
        .config(other_config)
        .entry_file(other_entry);
    let err = other
        .selected_runtime_library(temp.path())
        .expect_err("only the Stage4 compiler entry may use the dynamic lane");
    assert!(err.contains("dynamic-runtime lane is available only"), "{err}");

    // Scope 2: the lane is never inferred. Without the explicit bundle the same
    // Stage4 entry still resolves to the core-C lane it always did.
    let auto_config = NativeBuildConfig {
        runtime_path: Some(runtime_dir),
        ..Default::default()
    };
    let auto = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("auto-out"))
        .config(auto_config)
        .entry_file(entry);
    assert_eq!(auto.resolve_runtime_lane().display_name(), "core-c-bootstrap");

    match old_compiler_entry {
        Some(value) => unsafe { std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_COMPILER_ENTRY_STAGE4") },
    }
    match old_bundle {
        Some(value) => unsafe { std::env::set_var("SIMPLE_NATIVE_RUNTIME_BUNDLE", value) },
        None => unsafe { std::env::remove_var("SIMPLE_NATIVE_RUNTIME_BUNDLE") },
    }
    match old_runtime_path {
        Some(value) => unsafe { std::env::set_var("SIMPLE_RUNTIME_PATH", value) },
        None => unsafe { std::env::remove_var("SIMPLE_RUNTIME_PATH") },
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_standalone_compiler_driver_selects_dedicated_backfill_without_bootstrap_env() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    let old_compiler_entry = std::env::var_os("SIMPLE_COMPILER_ENTRY_STAGE4");
    unsafe {
        std::env::remove_var("SIMPLE_BOOTSTRAP");
        std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4");
        std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", "1");
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_path = temp.path().join("runtime");
    std::fs::create_dir_all(&runtime_path).unwrap();
    let backfill = runtime_path.join("libsimple_compiler_backfill.a");
    std::fs::write(&backfill, b"dedicated-backfill").unwrap();
    let entry = temp.path().join("src/compiler/80.driver/main.spl");
    std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
    std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();
    let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("driver-out"))
        .config(NativeBuildConfig {
            runtime_path: Some(runtime_path),
            ..Default::default()
        })
        .entry_file(entry);

    assert_eq!(
        builder.selected_stage4_compiler_backfill_archive().unwrap(),
        Some(backfill)
    );

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
    match old_compiler_entry {
        Some(value) => unsafe { std::env::set_var("SIMPLE_COMPILER_ENTRY_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_COMPILER_ENTRY_STAGE4") },
    }
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[test]
fn test_stage4_compiler_entry_is_disabled_without_supported_capsule_linker() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP", "1");
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
    }
    let temp = tempfile::tempdir().unwrap();
    let entry = temp.path().join("src/app/cli/main.spl");
    std::fs::create_dir_all(entry.parent().unwrap()).unwrap();
    std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();
    let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("out")).entry_file(entry);
    assert!(!builder.is_authorized_stage4_compiler_entry());

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
}

#[cfg(target_os = "linux")]
#[test]
fn test_stage4_compiler_entries_select_only_dedicated_compiler_backfill() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP", "1");
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_path = temp.path().join("runtime");
    std::fs::create_dir_all(&runtime_path).unwrap();
    std::fs::write(runtime_path.join("libsimple_compiler.a"), b"full-compiler-decoy").unwrap();
    std::fs::write(runtime_path.join("libsimple_native_all.a"), b"native-all-decoy").unwrap();
    let config = NativeBuildConfig {
        runtime_path: Some(runtime_path.clone()),
        ..Default::default()
    };

    let focused_entry = temp.path().join("src/app/cli/native_build_main.spl");
    std::fs::create_dir_all(focused_entry.parent().unwrap()).unwrap();
    std::fs::write(&focused_entry, "fn main() -> i64: 0\n").unwrap();
    let focused = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("focused-out"))
        .config(config.clone())
        .entry_file(focused_entry.clone());

    let error = focused.selected_stage4_compiler_backfill_archive().unwrap_err();
    assert!(error.contains("libsimple_compiler_backfill.a"));

    let full_entry = temp.path().join("src/app/cli/main.spl");
    std::fs::write(&full_entry, "fn main() -> i64: 0\n").unwrap();
    let full = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("full-out"))
        .config(config.clone())
        .entry_file(full_entry.clone());
    let error = full.selected_stage4_compiler_backfill_archive().unwrap_err();
    assert!(error.contains("libsimple_compiler_backfill.a"));

    let os_entry = temp.path().join("src/app/os/main.spl");
    std::fs::create_dir_all(os_entry.parent().unwrap()).unwrap();
    std::fs::write(&os_entry, "fn main() -> i64: 0\n").unwrap();
    let os = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("os-out"))
        .config(config)
        .entry_file(os_entry.clone());
    let error = os.selected_stage4_compiler_backfill_archive().unwrap_err();
    assert!(error.contains("libsimple_compiler_backfill.a"));

    let dedicated = runtime_path.join("libsimple_compiler_backfill.a");
    std::fs::write(&dedicated, b"dedicated-backfill").unwrap();
    assert_eq!(
        focused.selected_stage4_compiler_backfill_archive().unwrap(),
        Some(dedicated.clone())
    );
    assert_eq!(
        full.selected_stage4_compiler_backfill_archive().unwrap(),
        Some(dedicated.clone())
    );
    assert_eq!(os.selected_stage4_compiler_backfill_archive().unwrap(), Some(dedicated));
    let native_all = (runtime_path.join("libsimple_native_all.a"), true);
    assert!(focused.reject_unexpected_native_all(Some(&native_all)).is_err());
    assert!(full.reject_unexpected_native_all(Some(&native_all)).is_err());
    assert!(os.reject_unexpected_native_all(Some(&native_all)).is_err());
    for entry in [focused_entry.clone(), full_entry.clone(), os_entry.clone()] {
        let without_runtime =
            NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("missing-runtime-out"))
                .entry_file(entry);
        assert!(without_runtime
            .selected_stage4_compiler_backfill_archive()
            .unwrap_err()
            .contains("explicit runtime path"));
    }
    for entry in [focused_entry, full_entry, os_entry] {
        for (bundle, expected) in [
            ("hosted", "removed Rust-hosted runtime bundles"),
            ("simple-core", "requires the core-c-bootstrap or dynamic-runtime runtime lane"),
        ] {
            let mut rejected = NativeBuildConfig {
                runtime_path: Some(runtime_path.clone()),
                ..Default::default()
            };
            rejected.runtime_bundle = bundle.to_string();
            let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join("rejected-out"))
                .config(rejected)
                .entry_file(entry.clone());
            assert!(builder
                .selected_runtime_library(&temp.path().join("rejected-link"))
                .unwrap_err()
                .contains(expected));
        }
    }

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
}

#[cfg(target_os = "linux")]
#[test]
fn test_core_c_runtime_native_focus_contract() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let temp = tempfile::tempdir().unwrap();
    let runtime = build_core_c_runtime_library(temp.path()).expect("core-c runtime archive should build");
    let executable = temp.path().join("runtime_native_focus_test");
    let status = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root.join("src/runtime"))
        .arg(repo_root.join("test/01_unit/runtime/runtime_native_focus_test.c"))
        .arg(&runtime)
        .arg("-Wl,--gc-sections")
        .args(["-lpthread", "-ldl", "-lm"])
        .arg("-o")
        .arg(&executable)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile runtime_native_focus_test.c");
    let output = std::process::Command::new(&executable).output().unwrap();
    assert!(
        output.status.success(),
        "runtime native focus contract failed: status={} stdout={:?} stderr={:?}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn test_core_c_runtime_owns_required_ascii_text_family() {
    let temp = tempfile::tempdir().unwrap();
    let runtime = build_core_c_runtime_library(temp.path()).expect("core-c runtime archive should build");
    let symbols = archive_defined_symbols(&runtime).expect("core-c runtime symbols should be readable");
    for symbol in ["rt_text_is_ascii", "rt_text_to_lower_ascii", "rt_text_to_upper_ascii"] {
        assert!(symbols.contains(symbol), "core-c runtime must own `{symbol}`");
    }
}

#[test]
fn test_core_c_runtime_owns_tool_host_service_family() {
    let temp = tempfile::tempdir().unwrap();
    let runtime = build_core_c_runtime_library(temp.path()).expect("core-c runtime archive should build");
    let symbols = archive_defined_symbols(&runtime).expect("core-c runtime symbols should be readable");
    for symbol in [
        "rt_process_run_owned_observed_bounded_value",
        "rt_hostname",
        "rt_unix_socket_connect",
        "rt_metal_is_available",
        "rt_coverage_clear",
        "rt_coverage_dump_sdn",
        "rt_package_chmod",
        "rt_is_debug_mode_enabled",
        "rt_file_stat",
        "rt_process_exists",
        "rt_ptr_read_i32",
        "rt_string_index_of",
        "rt_array_max",
        "rt_array_min",
        "rt_array_sort",
        "max",
    ] {
        assert!(symbols.contains(symbol), "core-c runtime must own `{symbol}`");
    }
    // ELF-spelling aliases; runtime_core_host_services.c compiles them out on _WIN32.
    #[cfg(not(target_os = "windows"))]
    for symbol in ["f64.sqrt", "f64.floor", "f64.ceil"] {
        assert!(symbols.contains(symbol), "core-c runtime must own `{symbol}`");
    }
    #[cfg(target_os = "windows")]
    for symbol in ["f64.sqrt", "f64.floor", "f64.ceil"] {
        assert!(!symbols.contains(symbol), "`{symbol}` ELF alias must stay out of the Windows archive");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn test_struct_receiver_guard_native_contract() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let temp = tempfile::tempdir().unwrap();
    let runtime = build_core_c_runtime_library(temp.path()).expect("core-c runtime archive should build");
    let executable = temp.path().join("struct_receiver_guard_focus_test");
    let status = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root.join("src/runtime"))
        .arg(repo_root.join("test/01_unit/runtime/struct_receiver_guard_focus_test.c"))
        .arg(&runtime)
        .arg("-Wl,--gc-sections")
        .args(["-lpthread", "-ldl", "-lm"])
        .arg("-o")
        .arg(&executable)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile struct receiver guard contract");
    let output = std::process::Command::new(&executable).output().unwrap();
    assert!(
        output.status.success(),
        "struct receiver guard contract failed: status={} stdout={:?} stderr={:?}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_stage4_compiler_entries_prepare_dedicated_backfill_through_gate() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP", "1");
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_path = temp.path().join("runtime");
    std::fs::create_dir_all(&runtime_path).unwrap();
    let dedicated = build_compiler_backfill_test_archive(
        &runtime_path,
        "simple_compiler_backfill",
        &["void hidden_helper(void) {}\nvoid rt_cranelift_requested_hook(void) { hidden_helper(); }\n"],
    );
    assert_eq!(dedicated, runtime_path.join("libsimple_compiler_backfill.a"));
    let provider = build_compiler_backfill_test_archive(temp.path(), "core_provider", &["void core_only(void) {}\n"]);
    let cli_dir = temp.path().join("src/app/cli");
    std::fs::create_dir_all(&cli_dir).unwrap();
    for entry_name in ["main.spl", "native_build_main.spl"] {
        let entry = cli_dir.join(entry_name);
        std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();
        let builder =
            NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join(format!("{entry_name}-out")))
                .config(NativeBuildConfig {
                    runtime_path: Some(runtime_path.clone()),
                    ..Default::default()
                })
                .entry_file(entry);
        let output_dir = temp.path().join(format!("{entry_name}-prepared"));
        let prepared = builder
            .prepare_stage4_compiler_backfill_archive(Some(&(provider.clone(), false)), &[], &output_dir)
            .unwrap()
            .unwrap();
        assert_eq!(prepared, output_dir.join("libsimple_compiler_backfill.a"));
        assert_ne!(prepared, dedicated);
        let (defined, _) = super::tools::archive_global_symbols(&prepared).unwrap();
        assert_eq!(defined.get("rt_cranelift_requested_hook"), Some(&1));
        assert!(!defined.contains_key("hidden_helper"));
    }

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
}

#[cfg(target_os = "linux")]
#[test]
fn test_stage4_compiler_entries_force_fresh_core_c_over_runtime_path_decoys() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP", "1");
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
    }
    let temp = tempfile::tempdir().unwrap();
    let cli_dir = temp.path().join("src/app/cli");
    std::fs::create_dir_all(&cli_dir).unwrap();
    std::fs::write(temp.path().join("libsimple_native_all.a"), b"native-all-decoy").unwrap();
    let config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    for entry_name in ["main.spl", "native_build_main.spl"] {
        let entry = cli_dir.join(entry_name);
        std::fs::write(&entry, "fn main() -> i64: 0\n").unwrap();
        let builder =
            NativeProjectBuilder::new(temp.path().to_path_buf(), temp.path().join(format!("{entry_name}-out")))
                .config(config.clone())
                .entry_file(entry);
        let link_dir = temp.path().join(format!("{entry_name}-link"));
        let (selected, is_native_all) = builder.selected_runtime_library(&link_dir).unwrap().unwrap();
        assert_eq!(selected, link_dir.join("core_c_runtime/libsimple_runtime.a"));
        assert!(!is_native_all);
        assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    }

    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
}

#[test]
fn test_runtime_bundle_auto_ignores_native_all_for_non_compiler_entry() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&native_all, b"all").unwrap();

    let config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };

    let mut builder = NativeProjectBuilder::new(
        PathBuf::from("/project"),
        PathBuf::from("/project/bin/t32_lsp_mcp_tool_runner"),
    )
    .config(config);
    builder.entry_file = Some(PathBuf::from(
        "/project/examples/10_tooling/trace32_tools/t32_lsp_mcp/tool_runner.spl",
    ));

    // Since fc35bbc28c2 a source checkout is authoritative for the core-C lane:
    // with `src/runtime` present the lane builds its own archive instead of
    // returning None. What this test pins is that the `libsimple_native_all.a`
    // beside the runtime_path is never selected for a non-compiler entry.
    let selected_runtime = builder.selected_runtime_library(temp.path()).unwrap();
    if let Some((selected, is_native_all)) = selected_runtime.as_ref() {
        assert_ne!(selected, &native_all);
        assert!(!is_native_all);
        assert!(runtime_archive_has_bootstrap_cli_symbols(selected));
    }
    builder.reject_unexpected_native_all(selected_runtime.as_ref()).unwrap();
}

#[test]
fn test_runtime_bundle_hosted_is_removed_for_non_compiler_entry() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "hosted".to_string();

    let mut builder = NativeProjectBuilder::new(
        PathBuf::from("/project"),
        PathBuf::from("/project/bin/t32_lsp_mcp_tool_runner"),
    )
    .config(config);
    builder.entry_file = Some(PathBuf::from(
        "/project/examples/10_tooling/trace32_tools/t32_lsp_mcp/tool_runner.spl",
    ));

    let err = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(err.contains("removed Rust-hosted runtime bundles"));
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_hosted_is_allowed_for_bootstrap_entry_only() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::set_var("SIMPLE_BOOTSTRAP", "1");
        std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4");
    };
    let temp = tempfile::tempdir().unwrap();
    let native_all = temp.path().join("libsimple_native_all.a");
    build_compiler_backfill_test_archive(
        temp.path(),
        "simple_native_all",
        &[r#"
long rt_native_build(long args) { return args; }
void rt_set_args(void) {}
void* rt_alloc(long size) { (void)size; return 0; }
void rt_free(void* ptr) { (void)ptr; }
long rt_string_new(void) { return 0; }
void rt_string_free(long s) { (void)s; }
long rt_array_new(long cap) { (void)cap; return 0; }
long rt_string_new_literal(void) { return 0; }
"#],
    );

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "rust-hosted".to_string();
    let mut builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("simple")).config(config);
    builder.entry_file = Some(PathBuf::from("/project/src/app/cli/main.spl"));

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_eq!(selected, (native_all, true));
    let symbols = archive_defined_symbols(&selected.0).unwrap();
    assert!(symbols.contains("rt_native_build"));
    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_bootstrap_mutex_capsule_exports_only_canonical_bootstrap_abi() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let core = build_core_c_runtime_library(&temp.path().join("core")).unwrap();
    let capsule =
        super::tools::build_bootstrap_mutex_runtime_capsule_archive(&core, &temp.path().join("mutex-capsule"), None).unwrap();
    let (defined, undefined) = super::tools::archive_global_symbols(&capsule).unwrap();
    let expected = [
        "spl_mutex_create",
        "spl_mutex_lock",
        "spl_mutex_try_lock",
        "spl_mutex_unlock",
        "spl_mutex_destroy",
        "rt_mem_snapshot_open",
        "rt_mem_snapshot_record",
        "rt_mem_snapshot_close",
        "rt_mem_trace_append_bytes",
        "rt_mem_trace_append_array",
        "rt_process_rss_kib",
        "rt_file_create_excl",
        "rt_file_sync",
        "rt_dir_sync",
        "rt_secure_temp_dir_make",
        "rt_secure_temp_dir_set_parent",
        "rt_secure_temp_dir_set_prefix",
        "rt_simple_abi_version",
        "rt_simple_abi_version_deferred",
        "rt_sosix_directory_pair_check_v1",
    ]
    .into_iter()
    .map(str::to_string)
    .collect::<std::collections::BTreeSet<_>>();
    let secure_staging = ["rt_secure_temp_dir", "rt_file_publish_noreplace"]
        .into_iter()
        .map(str::to_string)
        .collect::<std::collections::BTreeSet<_>>();
    // `defined` is a BTreeMap<String, usize>, not a set, so intersect over its keys.
    // Trim the leading '_' the same way the rest of this test does (Mach-O mangling).
    assert_eq!(
        defined
            .keys()
            .filter(|symbol| secure_staging.contains(symbol.trim_start_matches('_')))
            .count(),
        0,
        "bootstrap supplement must not duplicate the full Rust runtime's secure-staging provider"
    );
    // These providers belong to the outer Rust native-all runtime. The
    // projected core-C supplement must leave them weak or unresolved.
    let owner_provided = [
        "rt_heap_live_bytes",
        "rt_heap_peak_bytes",
        "rt_array_bytes_validate",
        "rt_array_bytes_copy_checked",
    ]
        .into_iter()
        .map(str::to_string)
        .collect::<std::collections::BTreeSet<_>>();
    let weak = super::tools::archive_weak_global_symbols(&capsule).unwrap();
    let actual = defined
        .keys()
        .map(|symbol| symbol.trim_start_matches('_').to_string())
        .filter(|symbol| !owner_provided.contains(symbol))
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(actual, expected);
    assert!(!defined.contains_key("rt_native_build"));
    assert!(!defined.contains_key("rt_thread_spawn_isolated"));
    let unresolved_runtime = undefined
        .iter()
        .map(|symbol| symbol.trim_start_matches('_').to_string())
        .filter(|symbol| symbol.starts_with("rt_") || symbol.starts_with("spl_"))
        .collect::<std::collections::BTreeSet<_>>();
    for symbol in &owner_provided {
        let is_defined = defined.keys().any(|d| d.trim_start_matches('_') == symbol);
        let is_weak = weak.iter().any(|w| w.trim_start_matches('_') == symbol);
        let is_undefined = unresolved_runtime.contains(symbol);
        assert!(
            !is_defined || is_weak || is_undefined,
            "{symbol} must be absent or owner-overridable (weak/undefined) in the capsule, found strong: {defined:?}"
        );
    }
    assert!(
        unresolved_runtime.is_subset(&owner_provided),
        "unexpected unresolved: {unresolved_runtime:?}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_rejects_missing_engine2d_queue_symbols() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    build_compiler_backfill_test_archive(
        temp.path(),
        "simple_runtime",
        &["void rt_host_gpu_queue_reset(void) {}\n"],
    );

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("engine2d")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_discovers_cargo_deps_runtime_archive() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let deps = temp.path().join("deps");
    std::fs::create_dir_all(&deps).unwrap();
    build_compiler_backfill_test_archive(&deps, "simple_runtime", &["void rt_host_gpu_queue_reset(void) {}\n"]);

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("engine2d")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_discovers_target_root_bootstrap_authority() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let target_root = temp.path().join("target");
    let authority = target_root.join("bootstrap/deps");
    let (runtime, hosted) = build_host_gpu_runtime_authority(&authority);

    let mut config = NativeBuildConfig {
        runtime_path: Some(target_root.clone()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("checker")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
    assert_eq!(find_hosted_runtime_rlib(&target_root), Some(hosted));
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_accepts_adjacent_bootstrap_root() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let bootstrap_root = temp.path().join("target/bootstrap");
    let authority = bootstrap_root.join("deps");
    let (runtime, hosted) = build_host_gpu_runtime_authority(&authority);

    let mut config = NativeBuildConfig {
        runtime_path: Some(bootstrap_root.clone()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("checker")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
    assert_eq!(find_hosted_runtime_rlib(&bootstrap_root), Some(hosted));
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_missing_authority_fails_closed() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("checker")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
    assert_eq!(find_hosted_runtime_rlib(temp.path()), None);
}

// Blocker 8 (doc/08_tracking/bug/linux_gb10_n2_qualification_executable_blockers_2026-11-18.md):
// an ordinary GPU entry needs the Vulkan runtime and the provider registry,
// which only a `--features vulkan` native_all archive carries. The explicit
// `host-gpu-native-all` lane admits exactly that archive and nothing weaker.
#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_native_all_selects_vulkan_native_all() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let native_all = build_compiler_backfill_test_archive(
        temp.path(),
        "simple_native_all",
        &["long rt_vulkan_init(void) { return 1; }\nlong rt_gpu_provider_loaded(long b) { return b; }\n"],
    );
    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu-native-all".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("qual")).config(config);

    assert_eq!(builder.resolve_runtime_lane(), NativeRuntimeLane::HostGpuNativeAll);
    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_eq!(selected.0, native_all);
    assert!(selected.1);
    assert!(builder.reject_unexpected_native_all(Some(&selected)).is_ok());
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_native_all_rejects_archive_without_vulkan() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    build_compiler_backfill_test_archive(
        temp.path(),
        "simple_native_all",
        &["long rt_gpu_provider_loaded(long b) { return b; }\n"],
    );
    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu-native-all".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("qual")).config(config);

    let error = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(error.contains("rt_vulkan_init"), "{error}");
    assert!(error.contains("--features vulkan"), "{error}");
}

#[test]
fn test_runtime_bundle_host_gpu_native_all_requires_runtime_path() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let mut config = NativeBuildConfig::default();
    config.runtime_bundle = "host-gpu-native-all".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("qual")).config(config);

    let error = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(error.contains("--runtime-path"), "{error}");
}

#[cfg(target_os = "linux")]
#[test]
fn test_runtime_bundle_host_gpu_still_refuses_native_all() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    build_compiler_backfill_test_archive(
        temp.path(),
        "simple_native_all",
        &["long rt_vulkan_init(void) { return 1; }\n"],
    );
    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "host-gpu".to_string();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("qual")).config(config);

    let selected = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert!(selected.0.ends_with("host_gpu_core_c_runtime/libsimple_runtime.a"));
    assert!(!selected.1);
}

#[test]
fn test_runtime_bundle_hosted_is_rejected_without_full_stage4_authorization() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let old_bootstrap = std::env::var_os("SIMPLE_BOOTSTRAP");
    let old_stage4 = std::env::var_os("SIMPLE_BOOTSTRAP_STAGE4");
    unsafe {
        std::env::remove_var("SIMPLE_BOOTSTRAP");
        std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", "1");
    }
    let temp = tempfile::tempdir().unwrap();
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "rust-hosted".to_string();
    let mut builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("simple")).config(config);
    builder.entry_file = Some(PathBuf::from("/project/src/app/cli/main.spl"));

    let error = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(error.contains("removed Rust-hosted runtime bundles"));
    match old_stage4 {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP_STAGE4", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP_STAGE4") },
    }
    match old_bootstrap {
        Some(value) => unsafe { std::env::set_var("SIMPLE_BOOTSTRAP", value) },
        None => unsafe { std::env::remove_var("SIMPLE_BOOTSTRAP") },
    }
}

#[test]
fn test_runtime_bundle_core_c_bootstrap_alias_prefers_runtime_for_non_compiler_entry() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let runtime = temp.path().join("libsimple_runtime.a");
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&runtime, b"runtime").unwrap();
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "core-c-bootstrap".to_string();

    let mut builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/t32_mcp_native"))
            .config(config);
    builder.entry_file = Some(PathBuf::from("/project/examples/demo/app.spl"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    // fc35bbc28c2: the explicit core-c-bootstrap alias still resolves the lane,
    // but a source checkout builds the complete core-C archive rather than
    // trusting a runtime_path decoy (its bootstrap-CLI symbol prefix is not
    // proof of a complete ABI). The alias must not fall through to native_all.
    assert_ne!(selected, runtime);
    assert_ne!(selected, native_all);
    assert!(runtime_archive_has_bootstrap_cli_symbols(&selected));
    assert!(!is_native_all);
}

#[test]
fn test_runtime_bundle_simple_core_prefers_simple_core_archive_when_available() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let simple_core_dir = temp.path().join("simple-core");
    std::fs::create_dir_all(&simple_core_dir).unwrap();
    let simple_core = simple_core_dir.join("libsimple_runtime.a");
    let core_c = temp.path().join("libsimple_runtime.a");
    std::fs::write(&simple_core, b"simple-core").unwrap();
    std::fs::write(&core_c, b"core-c").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "simple-core".to_string();

    let mut builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/hello_native")).config(config);
    builder.entry_file = Some(PathBuf::from("/project/examples/demo/app.spl"));

    let (selected, is_native_all) = builder.selected_runtime_library(temp.path()).unwrap().unwrap();
    assert_eq!(selected, simple_core);
    assert!(!is_native_all);
}

#[test]
fn test_runtime_bundle_simple_core_errors_when_archive_is_missing() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let runtime = temp.path().join("libsimple_runtime.a");
    std::fs::write(&runtime, b"core-c").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "simple-core".to_string();

    let mut builder =
        NativeProjectBuilder::new(PathBuf::from("/project"), PathBuf::from("/project/bin/hello_native")).config(config);
    builder.entry_file = Some(PathBuf::from("/project/examples/demo/app.spl"));

    let err = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(err.contains("no simple-core runtime archive"));
    assert!(err.contains("core-c-bootstrap"));
}

#[test]
fn test_runtime_bundle_legacy_all_alias_is_removed() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let native_all = temp.path().join("libsimple_native_all.a");
    std::fs::write(&native_all, b"all").unwrap();

    let mut config = NativeBuildConfig {
        runtime_path: Some(temp.path().to_path_buf()),
        ..Default::default()
    };
    config.runtime_bundle = "all".to_string();

    let mut builder = NativeProjectBuilder::new(
        PathBuf::from("/project"),
        PathBuf::from("/project/bin/t32_lsp_mcp_tool_runner"),
    )
    .config(config);
    builder.entry_file = Some(PathBuf::from("/project/examples/demo/app.spl"));

    let err = builder.selected_runtime_library(temp.path()).unwrap_err();
    assert!(err.contains("removed Rust-hosted runtime bundles"));
}

#[test]
fn test_freestanding_linker_uses_c_compiler_without_runtime_bundle_probe() {
    let temp = tempfile::tempdir().unwrap();
    let builder = NativeProjectBuilder::new(PathBuf::from("/project"), temp.path().join("kernel.elf")).config(
        NativeBuildConfig {
            target: Some(simple_common::target::Target::new(
                simple_common::target::TargetArch::Riscv64,
                simple_common::target::TargetOS::None,
            )),
            ..Default::default()
        },
    );

    let cc = super::tools::find_c_compiler();
    let cxx = super::tools::find_cxx_compiler();

    assert!(!cc.is_empty());
    if cc != cxx {
        assert_ne!(cc, cxx);
    }
    assert!(builder.config.target.is_some());
}

#[test]
fn selective_alias_prefers_exact_owner_over_nested_same_named_wrapper() {
    let owner = "compiler__loader__smf_mmap_native__native_munmap".to_string();
    let wrapper = "compiler__loader__loader__smf_mmap_native__native_munmap".to_string();
    let all_mangled = std::collections::HashMap::from([
        ("native_munmap".to_string(), vec![wrapper, owner.clone()]),
        (
            "stderr_write".to_string(),
            vec!["lib__nogc_sync_mut__io__stderr_ops__stderr_write".to_string()],
        ),
    ]);
    let source = "use compiler.loader.smf_mmap_native.{native_munmap as owner_munmap}\n\
                  use std.io.stderr_ops.{stderr_write}\n\
                  fn native_munmap(address: i64, size: i64) -> bool:\n    owner_munmap(address, size)\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let use_map = super::imports::build_use_map_from_ast(
        &ast,
        &all_mangled,
        &std::collections::HashMap::new(),
    );

    assert_eq!(use_map.get("owner_munmap"), Some(&owner));
    let reduced_owner = "loader__owner__native_probe_value".to_string();
    let reduced = std::collections::HashMap::from([(
        "native_probe_value".to_string(),
        vec![
            "loader__loader__owner__native_probe_value".to_string(),
            reduced_owner.clone(),
        ],
    )]);
    let reduced_ast = simple_parser::Parser::new(
        "use loader.owner.{native_probe_value as owner_probe_value}\n",
    )
    .parse()
    .unwrap();
    let reduced_use_map = super::imports::build_use_map_from_ast(
        &reduced_ast,
        &reduced,
        &std::collections::HashMap::new(),
    );
    assert_eq!(reduced_use_map.get("owner_probe_value"), Some(&reduced_owner));
    // The tier-inserted std/lib spelling has no exact path. Preserve its
    // existing subsequence fallback while fixing the nested-owner collision.
    assert_eq!(
        use_map.get("stderr_write").map(String::as_str),
        Some("lib__nogc_sync_mut__io__stderr_ops__stderr_write"),
    );
}

#[cfg(not(target_os = "windows"))]
#[test]
fn selective_alias_nested_owner_archive_has_no_bare_alias_reference() {
    let repo_root = repo_root_for_native_project_tests();
    let source_root = repo_root.join("test/fixtures/macos_alias_link");
    let temp = tempfile::tempdir().unwrap();
    let archive = temp.path().join("libalias_probe.a");
    NativeProjectBuilder::new(repo_root, archive.clone())
        .config(NativeBuildConfig {
            emit_archive: true,
            entry_closure: true,
            incremental: false,
            ..NativeBuildConfig::default()
        })
        .source_dir(source_root.clone())
        .entry_file(source_root.join("main.spl"))
        .build()
        .unwrap();

    let symbols = std::process::Command::new("nm")
        .arg("-g")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(symbols.status.success());
    let stdout = String::from_utf8_lossy(&symbols.stdout);
    assert!(stdout.contains("loader__owner__native_probe_value"));
    assert!(stdout.contains("loader__loader__owner__native_probe_value"));
    assert!(
        !stdout.lines().any(|line| line.trim() == "U _owner_probe_value" || line.trim() == "U owner_probe_value"),
        "unresolved selective-import alias survived object emission:\n{stdout}"
    );
}

#[test]
fn test_build_use_map_glob_import_populates_symbol_entries() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(lib_root.join("nogc_async_mut_noalloc/log")).unwrap();

    let logger_path = lib_root.join("nogc_async_mut_noalloc/log/logger.spl");
    let consumer_path = src_root.join("app/consumer.spl");
    std::fs::create_dir_all(consumer_path.parent().unwrap()).unwrap();

    std::fs::write(&logger_path, "fn log_info(msg: text):\n    pass\n").unwrap();
    std::fs::write(
        &consumer_path,
        "use lib.nogc_async_mut_noalloc.log.*\nfn main():\n    log_info(\"x\")\n",
    )
    .unwrap();

    let file_sources = vec![
        (logger_path.clone(), std::fs::read_to_string(&logger_path).unwrap()),
        (consumer_path.clone(), std::fs::read_to_string(&consumer_path).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let expected = format!("{}__log_info", module_prefix_from_path(&logger_path, &lib_root));

    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);

    assert_eq!(use_map.get("log_info"), Some(&expected));
}

/// seed_free_fn_byte_len_hijacks_text_byte_len_stage2_scv_cold_init_2026-11-28:
/// the use map's bare multi-candidate scan brings in names the `use` did not
/// write. It must not do so for a text-only builtin: importing `helper` from a
/// module that also owns a free `byte_len` must not put `byte_len` in scope,
/// while naming it in the `use` still does. `dup_name` is the control showing
/// the scan itself still runs.
#[test]
fn use_map_bare_scan_never_imports_text_only_builtin_names() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("src");
    let bytes_path = src_root.join("util/bytes.spl");
    let other_path = src_root.join("util/other.spl");
    let consumer_path = src_root.join("app/consumer.spl");
    std::fs::create_dir_all(bytes_path.parent().unwrap()).unwrap();
    std::fs::create_dir_all(consumer_path.parent().unwrap()).unwrap();
    std::fs::write(
        &bytes_path,
        "fn byte_len(data: [u8]) -> i64:\n    99\n\nfn dup_name() -> i64:\n    1\n\nfn helper() -> i64:\n    2\n",
    )
    .unwrap();
    // A second candidate for both names makes them multi-candidate.
    std::fs::write(
        &other_path,
        "struct Buf:\n    n: i64\n\nimpl Buf:\n    fn byte_len() -> i64:\n        self.n\n\nfn dup_name() -> i64:\n    3\n",
    )
    .unwrap();
    std::fs::write(&consumer_path, "use util.bytes.{helper}\nfn main():\n    helper()\n").unwrap();

    let file_sources: Vec<(PathBuf, String)> = [&bytes_path, &other_path, &consumer_path]
        .iter()
        .map(|path| ((*path).clone(), std::fs::read_to_string(path).unwrap()))
        .collect();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);
    let bytes_prefix = module_prefix_from_path(&bytes_path, &src_root);

    let use_map_for = |source: &str| {
        let ast = simple_parser::Parser::new(source).parse().unwrap();
        super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports)
    };
    let unnamed = use_map_for("use util.bytes.{helper}\nfn main():\n    helper()\n");
    assert_eq!(unnamed.get("helper"), Some(&format!("{bytes_prefix}__helper")));
    assert_eq!(unnamed.get("dup_name"), Some(&format!("{bytes_prefix}__dup_name")));
    assert_eq!(unnamed.get("byte_len"), None, "byte_len was not named in the use");

    let named = use_map_for("use util.bytes.{helper, byte_len}\nfn main():\n    helper()\n");
    assert_eq!(named.get("byte_len"), Some(&format!("{bytes_prefix}__byte_len")));
}

#[test]
fn native_project_fs_platform_aliases_keep_the_sync_path_owner() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .unwrap();
    let src_root = repo_root.join("src");
    let paths = [
        src_root.join("lib/nogc_sync_mut/path.spl"),
        // std.nogc_sync_mut.platform is a package since the Wave 4 unification
        // (9841aa14083 removed platform.spl in favor of platform/__init__.spl).
        src_root.join("lib/nogc_sync_mut/platform/__init__.spl"),
        src_root.join("lib/nogc_async_mut/path.spl"),
        src_root.join("lib/nogc_async_mut/platform.spl"),
        src_root.join("lib/platform.spl"),
        src_root.join("lib/nogc_sync_mut/fs/flat.spl"),
        src_root.join("lib/nogc_async_mut/fs/flat.spl"),
    ];
    let file_sources = paths
        .iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect::<Vec<_>>();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);
    let path_owner = format!(
        "{}__normalize_path",
        module_prefix_from_path(&src_root.join("lib/nogc_sync_mut/path.spl"), &src_root)
    );
    let absolute_owner = format!(
        "{}__is_absolute_path",
        module_prefix_from_path(&src_root.join("lib/nogc_sync_mut/path.spl"), &src_root)
    );

    for fs_path in [&paths[5], &paths[6]] {
        let ast = simple_parser::Parser::new(&std::fs::read_to_string(fs_path).unwrap())
            .parse()
            .unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);
        assert_eq!(use_map.get("platform_normalize"), Some(&path_owner));
        assert_eq!(use_map.get("platform_is_absolute"), Some(&absolute_owner));
    }
}

#[test]
fn aliased_family_facade_rejects_adjacent_duplicate_path_owner() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("src");
    let sync_root = src_root.join("lib/nogc_sync_mut");
    let gc_root = src_root.join("lib/gc_async_mut");
    std::fs::create_dir_all(&sync_root).unwrap();
    std::fs::create_dir_all(&gc_root).unwrap();
    let sync_path = sync_root.join("path.spl");
    let sync_platform = sync_root.join("platform.spl");
    let gc_path = gc_root.join("path.spl");
    let consumer = sync_root.join("consumer.spl");
    std::fs::write(
        &sync_path,
        "fn normalize_path(path: text) -> text:\n    path\nfn is_absolute_path(path: text) -> bool:\n    true\n",
    )
    .unwrap();
    std::fs::write(
        &sync_platform,
        "export use std.nogc_sync_mut.path.{normalize_path, is_absolute_path}\n",
    )
    .unwrap();
    std::fs::write(
        &gc_path,
        "fn normalize_path(path: text) -> text:\n    \"wrong\"\nfn is_absolute_path(path: text) -> bool:\n    false\n",
    )
    .unwrap();
    std::fs::write(&consumer, "use std.nogc_sync_mut.platform.{normalize_path as platform_normalize, is_absolute_path as platform_is_absolute}\n").unwrap();
    let file_sources = [&sync_path, &sync_platform, &gc_path, &consumer]
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect::<Vec<_>>();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);
    let expected_prefix = module_prefix_from_path(&sync_path, &src_root);

    assert_eq!(
        use_map.get("platform_normalize"),
        Some(&format!("{expected_prefix}__normalize_path"))
    );
    assert_eq!(
        use_map.get("platform_is_absolute"),
        Some(&format!("{expected_prefix}__is_absolute_path"))
    );
}

#[test]
fn module_import_maps_qualified_calls_to_exact_duplicate_owner() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let sync_root = lib_root.join("nogc_sync_mut/env");
    let async_root = lib_root.join("nogc_async_mut/env");
    let facade_root = lib_root.join("env");
    std::fs::create_dir_all(&sync_root).unwrap();
    std::fs::create_dir_all(&async_root).unwrap();
    std::fs::create_dir_all(&facade_root).unwrap();

    let sync_variables = sync_root.join("variables.spl");
    let async_variables = async_root.join("variables.spl");
    let facade_variables = facade_root.join("variables.spl");
    let consumer = async_root.join("paths.spl");
    std::fs::write(&sync_variables, "fn env_get(name: text) -> text:\n    \"sync\"\n").unwrap();
    std::fs::write(&async_variables, "fn env_get(name: text) -> text:\n    \"async\"\n").unwrap();
    std::fs::write(&facade_variables, "export use std.nogc_async_mut.env.variables.*\n").unwrap();
    std::fs::write(
        &consumer,
        "import std.env.variables\nfn read_path() -> text:\n    variables.env_get(\"PATH\")\n",
    )
    .unwrap();

    let file_sources = [&sync_variables, &async_variables, &facade_variables, &consumer]
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect::<Vec<_>>();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);
    let expected = format!("{}__env_get", module_prefix_from_path(&async_variables, &lib_root));

    assert_eq!(use_map.get("variables.env_get"), Some(&expected));
    assert_ne!(use_map.get("variables.env_get"), result.map.get("env_get"));
}

#[test]
fn private_glob_import_does_not_acquire_native_ownership() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let app_root = src_root.join("app");
    std::fs::create_dir_all(&app_root).unwrap();

    let left_path = app_root.join("left.spl");
    let right_path = app_root.join("right.spl");
    let consumer_path = app_root.join("consumer.spl");
    std::fs::write(
        &left_path,
        "var _yield_cache: i64 = 1\nfn left_public() -> i64:\n    _yield_cache\n",
    )
    .unwrap();
    std::fs::write(
        &right_path,
        "var _yield_cache: i64 = 2\nfn right_public() -> i64:\n    _yield_cache\n",
    )
    .unwrap();
    std::fs::write(
        &consumer_path,
        "use app.left.*\nuse app.right.*\nfn main() -> i64:\n    left_public() + right_public()\n",
    )
    .unwrap();

    let file_sources = [&left_path, &right_path, &consumer_path]
        .into_iter()
        .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect::<Vec<_>>();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&app_root), &src_root);
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);

    assert!(result.ambiguous.contains("_yield_cache"));
    assert!(!result.map.contains_key("_yield_cache"));
    assert!(!use_map.contains_key("_yield_cache"));
    assert!(use_map.contains_key("left_public"));
    assert!(use_map.contains_key("right_public"));
}

#[test]
fn test_build_use_map_keeps_production_check_modules() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let app_root = src_root.join("app");
    let check_path = app_root.join("cli/check.spl");
    let consumer_path = app_root.join("cli/main.spl");
    std::fs::create_dir_all(check_path.parent().unwrap()).unwrap();

    std::fs::write(&check_path, "fn run_check(args: [text]) -> i64:\n    return 0\n").unwrap();
    std::fs::write(
        &consumer_path,
        "use app.cli.check.{run_check}\nfn main() -> i64:\n    return run_check([])\n",
    )
    .unwrap();

    let file_sources = vec![
        (check_path.clone(), std::fs::read_to_string(&check_path).unwrap()),
        (consumer_path.clone(), std::fs::read_to_string(&consumer_path).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&app_root), &src_root);
    let expected = format!("{}__run_check", module_prefix_from_path(&check_path, &app_root));
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);

    assert_eq!(use_map.get("run_check"), Some(&expected));
}

#[test]
fn test_package_bare_exports_resolve_exact_cfg_active_sibling_owners() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let app_root = src_root.join("app");
    let pkg_root = app_root.join("pkg");
    std::fs::create_dir_all(&pkg_root).unwrap();

    let main_path = app_root.join("main.spl");
    let init_path = pkg_root.join("__init__.spl");
    let direct_path = pkg_root.join("direct.spl");
    let facade_path = pkg_root.join("facade.spl");
    let forward_path = pkg_root.join("forward.spl");
    let real_path = app_root.join("z_real.spl");
    let decoy_path = app_root.join("a_decoy.spl");
    let cfg_path = app_root.join("b_cfg_noise.spl");
    let private_path = pkg_root.join("private.spl");

    std::fs::write(
        &main_path,
        "use app.pkg.{direct_api, forwarded_api}\nuse app.pkg.private.{private_anchor}\nuse app.a_decoy.{decoy_anchor}\nuse app.b_cfg_noise.{cfg_anchor}\nfn main() -> i64:\n    return direct_api() + forwarded_api() + private_anchor() + decoy_anchor() + cfg_anchor()\n",
    )
    .unwrap();
    std::fs::write(&init_path, "export direct_api, forwarded_api, facade_anchor\n").unwrap();
    std::fs::write(
        &direct_path,
        "fn direct_api() -> i64:\n    return 7\nexport direct_api\n",
    )
    .unwrap();
    std::fs::write(
        &facade_path,
        "use app.pkg.direct.{direct_api}\nfn facade_anchor() -> i64:\n    return direct_api()\nexport direct_api, facade_anchor\n",
    )
    .unwrap();
    std::fs::write(&forward_path, "export use app.z_real.*\n").unwrap();
    std::fs::write(&real_path, "fn forwarded_api() -> i64:\n    return 11\n").unwrap();
    std::fs::write(
        &decoy_path,
        "fn direct_api() -> i64:\n    return 99\nfn forwarded_api() -> i64:\n    return 99\nfn decoy_anchor() -> i64:\n    return 0\n",
    )
    .unwrap();
    let inactive_arch = if super::effective_target().arch == simple_common::target::TargetArch::X86_64 {
        "riscv64"
    } else {
        "x86_64"
    };
    std::fs::write(
        &cfg_path,
        format!(
            "@cfg({inactive_arch})\nfn direct_api() -> i64:\n    return 88\n@cfg({inactive_arch})\nfn forwarded_api() -> i64:\n    return 88\nfn cfg_anchor() -> i64:\n    return 0\n"
        ),
    )
    .unwrap();
    std::fs::write(
        &private_path,
        "use app.a_decoy.{forwarded_api}\nfn direct_api() -> i64:\n    return 77\nfn private_anchor() -> i64:\n    return 0\n",
    )
    .unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), temp.path().join("out"))
        .source_dir(src_root.clone())
        .entry_file(main_path.clone());
    let file_sources = builder.discover_reachable_files_with_sources(&main_path).unwrap();
    let actual: std::collections::BTreeSet<_> = file_sources
        .iter()
        .map(|(path, _)| path.strip_prefix(&src_root).unwrap().to_path_buf())
        .collect();
    let expected: std::collections::BTreeSet<_> = [
        "app/main.spl",
        "app/pkg/__init__.spl",
        "app/pkg/direct.spl",
        "app/pkg/facade.spl",
        "app/pkg/forward.spl",
        "app/pkg/private.spl",
        "app/z_real.spl",
        "app/a_decoy.spl",
        "app/b_cfg_noise.spl",
    ]
    .into_iter()
    .map(PathBuf::from)
    .collect();
    assert_eq!(actual, expected);

    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);
    let direct_owner = format!("{}__direct_api", module_prefix_from_path(&direct_path, &src_root));
    let forwarded_owner = format!("{}__forwarded_api", module_prefix_from_path(&real_path, &src_root));
    let package_exports = result.re_exports.get("app__pkg").unwrap();
    assert_eq!(package_exports.get("direct_api"), Some(&direct_owner));
    assert_eq!(package_exports.get("forwarded_api"), Some(&forwarded_owner));
    assert_eq!(result.all_mangled.get("direct_api").unwrap().len(), 3);
    assert_eq!(result.all_mangled.get("forwarded_api").unwrap().len(), 2);
    assert!(result
        .re_exports
        .get(&module_prefix_from_path(&private_path, &src_root))
        .is_none_or(|exports| !exports.contains_key("forwarded_api")));

    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&main_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);
    assert_eq!(use_map.get("direct_api"), Some(&direct_owner));
    assert_eq!(use_map.get("forwarded_api"), Some(&forwarded_owner));

    let conflict_pkg = app_root.join("conflict_pkg");
    std::fs::create_dir_all(&conflict_pkg).unwrap();
    let conflict_paths = [
        (conflict_pkg.join("__init__.spl"), "export clash\n"),
        (conflict_pkg.join("a_forward.spl"), "export use app.real_a.{clash}\n"),
        (conflict_pkg.join("b_forward.spl"), "export use app.z_hop.{clash}\n"),
        (app_root.join("z_hop.spl"), "export use app.real_b.{clash}\n"),
        (app_root.join("real_a.spl"), "fn clash() -> i64:\n    return 1\n"),
        (app_root.join("real_b.spl"), "fn clash() -> i64:\n    return 2\n"),
        (
            app_root.join("conflict_consumer.spl"),
            "use app.conflict_pkg.{clash}\nfn consume() -> i64:\n    return clash()\n",
        ),
    ];
    for (path, source) in &conflict_paths {
        std::fs::write(path, source).unwrap();
    }
    let conflict_sources: Vec<_> = conflict_paths
        .iter()
        .map(|(path, _)| (path.clone(), std::fs::read_to_string(path).unwrap()))
        .collect();
    let conflict = super::imports::build_import_map(&conflict_sources, std::slice::from_ref(&src_root), &src_root);
    let real_a = format!(
        "{}__clash",
        module_prefix_from_path(&app_root.join("real_a.spl"), &src_root)
    );
    let real_b = format!(
        "{}__clash",
        module_prefix_from_path(&app_root.join("real_b.spl"), &src_root)
    );
    assert_eq!(
        conflict
            .re_exports
            .get("app__conflict_pkg__a_forward")
            .and_then(|exports| exports.get("clash")),
        Some(&real_a)
    );
    assert_eq!(
        conflict
            .re_exports
            .get("app__conflict_pkg__b_forward")
            .and_then(|exports| exports.get("clash")),
        Some(&real_b)
    );
    assert!(conflict
        .re_exports
        .get("app__conflict_pkg")
        .is_none_or(|exports| !exports.contains_key("clash")));
    let consumer_ast = simple_parser::Parser::new(&conflict_sources.last().unwrap().1)
        .parse()
        .unwrap();
    let conflict_use_map =
        super::imports::build_use_map_from_ast(&consumer_ast, &conflict.all_mangled, &conflict.re_exports);
    assert!(!conflict_use_map.contains_key("clash"));

    let star_pkg = app_root.join("star_pkg");
    std::fs::create_dir_all(&star_pkg).unwrap();
    std::fs::write(star_pkg.join("__init__.spl"), "export *\n").unwrap();
    let star_main = app_root.join("star_main.spl");
    std::fs::write(&star_main, "use app.star_pkg.*\nfn main():\n    pass\n").unwrap();
    let star_error = builder.discover_reachable_files_with_sources(&star_main).unwrap_err();
    assert!(star_error.contains("bare package `export *` is unsupported"));
}

#[test]
fn test_entry_closure_and_use_map_follow_nested_function_local_use() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let main_path = src_root.join("app/main.spl");
    let worker_path = src_root.join("app/worker.spl");
    let codec_path = src_root.join("lib/local_codec.spl");
    std::fs::create_dir_all(main_path.parent().unwrap()).unwrap();
    std::fs::create_dir_all(codec_path.parent().unwrap()).unwrap();
    std::fs::write(
        &main_path,
        "use app.worker.{run_worker}\nfn main() -> i64:\n    return run_worker(true)\n",
    )
    .unwrap();
    std::fs::write(
        &worker_path,
        "fn run_worker(enabled: bool) -> i64:\n    if enabled:\n        val action = \\:\n            use lib.local_codec.{encode_local_value}\n            encode_local_value()\n        return action()\n    return 0\n",
    )
    .unwrap();
    std::fs::write(&codec_path, "fn encode_local_value() -> i64:\n    return 7\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), temp.path().join("out"))
        .source_dir(src_root.clone())
        .entry_file(main_path.clone());
    let file_sources = builder.discover_reachable_files_with_sources(&main_path).unwrap();
    let actual: std::collections::BTreeSet<_> = file_sources
        .iter()
        .map(|(path, _)| path.strip_prefix(&src_root).unwrap().to_path_buf())
        .collect();
    let expected: std::collections::BTreeSet<_> = ["app/main.spl", "app/worker.spl", "lib/local_codec.spl"]
        .into_iter()
        .map(PathBuf::from)
        .collect();
    assert_eq!(actual, expected);

    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);
    let worker_ast = simple_parser::Parser::new(&std::fs::read_to_string(&worker_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&worker_ast, &result.all_mangled, &result.re_exports);
    let owner = format!(
        "{}__encode_local_value",
        module_prefix_from_path(&codec_path, &src_root)
    );
    assert_eq!(use_map.get("encode_local_value"), Some(&owner));
}

#[test]
fn test_entry_closure_follows_use_inside_unwrap_or_return_fallback() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let main_path = src_root.join("app/main.spl");
    let worker_path = src_root.join("app/worker.spl");
    let fallback_path = src_root.join("lib/fallback_value.spl");
    std::fs::create_dir_all(main_path.parent().unwrap()).unwrap();
    std::fs::create_dir_all(fallback_path.parent().unwrap()).unwrap();
    std::fs::write(
        &main_path,
        "use app.worker.{run_worker}\nfn main() -> i64:\n    return run_worker(nil)\n",
    )
    .unwrap();
    std::fs::write(
        &worker_path,
        "fn run_worker(value: i64?) -> i64:\n    val unwrapped = value unwrap or_return: \\:\n        use lib.fallback_value.{load_fallback}\n        load_fallback()\n    return unwrapped\n",
    )
    .unwrap();
    std::fs::write(&fallback_path, "fn load_fallback() -> i64:\n    return 7\n").unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), temp.path().join("out"))
        .source_dir(src_root.clone())
        .entry_file(main_path.clone());
    let file_sources = builder.discover_reachable_files_with_sources(&main_path).unwrap();
    let actual: std::collections::BTreeSet<_> = file_sources
        .iter()
        .map(|(path, _)| path.strip_prefix(&src_root).unwrap().to_path_buf())
        .collect();
    let expected: std::collections::BTreeSet<_> = ["app/main.spl", "app/worker.spl", "lib/fallback_value.spl"]
        .into_iter()
        .map(PathBuf::from)
        .collect();
    assert_eq!(actual, expected);
}

#[test]
fn test_build_use_map_resolves_data_from_dotted_module_with_name_collision() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let app_root = src_root.join("app");
    let ansi_path = app_root.join("ui.render/ansi.spl");
    let colors_path = app_root.join("dashboard.render/colors.spl");
    let consumer_path = app_root.join("ui.tui/screen.spl");
    std::fs::create_dir_all(ansi_path.parent().unwrap()).unwrap();
    std::fs::create_dir_all(colors_path.parent().unwrap()).unwrap();
    std::fs::create_dir_all(consumer_path.parent().unwrap()).unwrap();

    std::fs::write(&ansi_path, "val RESET: text = \"ansi\"\n").unwrap();
    std::fs::write(&colors_path, "val RESET: text = \"dashboard\"\n").unwrap();
    std::fs::write(
        &consumer_path,
        "use app.ui.render.ansi.{RESET}\nfn main():\n    print RESET\n",
    )
    .unwrap();

    let file_sources = vec![
        (colors_path.clone(), std::fs::read_to_string(&colors_path).unwrap()),
        (ansi_path.clone(), std::fs::read_to_string(&ansi_path).unwrap()),
        (consumer_path.clone(), std::fs::read_to_string(&consumer_path).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&app_root), &src_root);
    let expected = format!("{}__RESET", module_prefix_from_path(&ansi_path, &app_root));
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);

    assert_eq!(use_map.get("RESET"), Some(&expected));
}

#[test]
fn test_build_import_map_skips_pass_only_trait_methods() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(lib_root.join("common")).unwrap();

    let trait_path = lib_root.join("common/reader.spl");
    std::fs::write(
        &trait_path,
        "trait Reader:\n    fn path(self) -> text:\n        pass\n    fn label(self) -> text:\n        return \"reader\"\n",
    )
    .unwrap();

    let file_sources = vec![(trait_path.clone(), std::fs::read_to_string(&trait_path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let prefix = module_prefix_from_path(&trait_path, &lib_root);

    assert!(!result.all_mangled.contains_key("Reader.path"));
    assert!(!result.all_mangled.contains_key("path"));
    assert_eq!(
        result.all_mangled.get("Reader.label"),
        Some(&vec![format!("{}__Reader_dot_label", prefix)])
    );
}

#[test]
fn test_build_import_map_records_concrete_method_arities() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let path = lib_root.join("core/methods.spl");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        &path,
        "trait Iterator:\n    fn missing():\n        pass\n    fn count() -> i64:\n        return 0\n\nstruct Tensor:\n    fn T(self) -> i64:\n        return 1\n",
    )
    .unwrap();

    let file_sources = vec![(path.clone(), std::fs::read_to_string(&path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let prefix = module_prefix_from_path(&path, &lib_root);

    assert_eq!(
        result.fn_arities.get(&format!("{}__Iterator_dot_count", prefix)),
        Some(&1)
    );
    assert_eq!(result.fn_arities.get(&format!("{}__Tensor_dot_T", prefix)), Some(&1));
    assert!(!result
        .fn_arities
        .contains_key(&format!("{}__Iterator_dot_missing", prefix)));
}

#[test]
fn test_build_import_map_records_cross_module_trait_implementations() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let trait_path = lib_root.join("fs/block_device.spl");
    let impl_path = lib_root.join("fs/mem_block_device.spl");
    std::fs::create_dir_all(trait_path.parent().unwrap()).unwrap();
    std::fs::write(&trait_path, "trait BlockDevice:\n    fn sector_size() -> u32\n").unwrap();
    std::fs::write(
        &impl_path,
        "struct MemBlockDevice:\n    size: u32\n\nimpl BlockDevice for MemBlockDevice:\n    fn sector_size() -> u32:\n        self.size\n",
    )
    .unwrap();

    let file_sources = vec![
        (trait_path.clone(), std::fs::read_to_string(&trait_path).unwrap()),
        (impl_path.clone(), std::fs::read_to_string(&impl_path).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);

    assert_eq!(
        result.trait_impls.get("BlockDevice"),
        Some(&vec!["MemBlockDevice".to_string()])
    );
}

#[test]
fn test_build_import_map_anchors_split_trait_impl_vtable_to_type_definition() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let class_path = lib_root.join("backend/translator/class_def.spl");
    let impl_path = lib_root.join("backend/translator/core_codegen.spl");
    std::fs::create_dir_all(class_path.parent().unwrap()).unwrap();
    std::fs::write(&class_path, "class Translator:\n    width: i64\n").unwrap();
    std::fs::write(
        &impl_path,
        "trait TextCodegen:\n    fn emit() -> text\n\nimpl TextCodegen for Translator:\n    fn emit() -> text:\n        \"ok\"\n",
    )
    .unwrap();

    let file_sources = vec![
        (class_path.clone(), std::fs::read_to_string(&class_path).unwrap()),
        (impl_path.clone(), std::fs::read_to_string(&impl_path).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    // Prefixes are relative to the matched SOURCE DIR (source_root_for_file),
    // not the fallback root -- the same convention every sibling fixture that
    // passes `lib_root` as the source dir already asserts (e.g. `log_info`).
    let owner = format!("{}__Translator", module_prefix_from_path(&class_path, &lib_root));
    assert!(result.vtable_type_owners.contains(&owner));
    assert_eq!(
        result.vtable_symbols.get(&owner),
        Some(&format!("__vtable__{owner}__for__TextCodegen"))
    );
    assert!(!result.vtable_type_owners.contains(&format!(
        "{}__Translator",
        module_prefix_from_path(&impl_path, &lib_root)
    )));
}

#[test]
fn test_build_import_map_records_optional_struct_return_types() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let os_root = src_root.join("os");
    let mapping_path = os_root.join("kernel/mapping.spl");
    std::fs::create_dir_all(mapping_path.parent().unwrap()).unwrap();
    std::fs::write(
        &mapping_path,
        "struct MemoryRuntimeMapping:\n    allocation_id: u64\n    owner_id: u64\n\nfn find_mapping(id: u64) -> MemoryRuntimeMapping?:\n    nil\n",
    )
    .unwrap();

    let file_sources = vec![(mapping_path.clone(), std::fs::read_to_string(&mapping_path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&os_root), &src_root);

    assert_eq!(
        result.fn_return_types.get("find_mapping"),
        Some(&simple_parser::Type::Optional(Box::new(simple_parser::Type::Simple(
            "MemoryRuntimeMapping".to_string()
        ))))
    );
}

#[test]
fn test_build_import_map_records_primitive_return_types() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let os_root = src_root.join("os");
    let vmm_path = os_root.join("kernel/memory/vmm_core.spl");
    std::fs::create_dir_all(vmm_path.parent().unwrap()).unwrap();
    std::fs::write(&vmm_path, "fn vmm_read_pte(addr: u64) -> u64:\n    addr\n").unwrap();

    let file_sources = vec![(vmm_path.clone(), std::fs::read_to_string(&vmm_path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&os_root), &src_root);

    assert_eq!(
        result.fn_return_types.get("vmm_read_pte"),
        Some(&simple_parser::Type::Simple("u64".to_string()))
    );
}

#[test]
fn test_duplicate_imported_functions_keep_selected_owner_return_type() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let int_path = lib_root.join("int_api.spl");
    let text_path = lib_root.join("text_api.spl");
    let caller_path = lib_root.join("caller.spl");
    std::fs::create_dir_all(&lib_root).unwrap();
    std::fs::write(&int_path, "pub fn convert(value: i64) -> i64:\n    value + 1\n").unwrap();
    std::fs::write(&text_path, "pub fn convert(value: i64) -> text:\n    \"wrong\"\n").unwrap();
    std::fs::write(
        &caller_path,
        "use lib.int_api.convert\n\nfn answer() -> i64:\n    val result = convert(41)\n    result\n",
    )
    .unwrap();

    let paths = [&int_path, &text_path, &caller_path];
    let file_sources: Vec<_> = paths
        .iter()
        .map(|path| ((*path).clone(), std::fs::read_to_string(path).unwrap()))
        .collect();
    let imports = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    assert!(imports.fn_return_types.get("convert").is_none());

    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&caller_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
    let selected = use_map.get("convert").expect("selective import must resolve an owner");
    assert_eq!(
        imports.fn_return_types.get(selected),
        Some(&simple_parser::Type::Simple("i64".to_string()))
    );

    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_lenient_types(true);
    lowerer.set_global_fn_return_types(std::sync::Arc::new(imports.fn_return_types.clone()));
    lowerer.set_qualified_import_functions(std::sync::Arc::new(use_map));
    let lowered = lowerer.lower_module(&ast).unwrap();
    let answer = lowered.functions.iter().find(|function| function.name == "answer").unwrap();
    let result = answer.locals.iter().find(|local| local.name == "result").unwrap();
    assert_eq!(result.ty, crate::hir::TypeId::I64);
}

#[test]
fn test_global_primitive_return_keeps_native_comparison_typed() {
    let source = "struct SwapTxn:\n    source_phys_addr: u64\n\nfn changed(txn: SwapTxn) -> bool:\n    val current = vmm_read_pte(0)\n    return current != txn.source_phys_addr\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_lenient_types(true);
    lowerer.set_global_fn_return_types(std::sync::Arc::new(std::collections::HashMap::from([(
        "vmm_read_pte".to_string(),
        simple_parser::Type::Simple("u64".to_string()),
    )])));

    let lowered = lowerer.lower_module(&ast).unwrap();
    let changed = lowered
        .functions
        .iter()
        .find(|function| function.name == "changed")
        .unwrap();
    let current = changed.locals.iter().find(|local| local.name == "current").unwrap();
    assert_eq!(current.ty, crate::hir::TypeId::U64);
    let crate::hir::HirStmt::Return(Some(expr)) = &changed.body[1] else {
        panic!("expected comparison return");
    };
    let crate::hir::HirExprKind::Binary { left, right, .. } = &expr.kind else {
        panic!("expected binary comparison");
    };
    assert_eq!(left.ty, crate::hir::TypeId::U64);
    assert_eq!(right.ty, crate::hir::TypeId::U64);
}

#[test]
fn test_cross_module_optional_struct_match_keeps_payload_type() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let os_root = src_root.join("os");
    let memory_root = os_root.join("kernel/memory");
    std::fs::create_dir_all(&memory_root).unwrap();

    let manager_path = memory_root.join("memory_leveling_manager.spl");
    let runtime_path = memory_root.join("memory_leveling_runtime.spl");
    let caller_path = memory_root.join("memory_swap_runtime.spl");
    std::fs::write(
        &manager_path,
        "struct MemoryRuntimeMapping:\n    allocation_id: u64\n    owner_id: u64\n",
    )
    .unwrap();
    std::fs::write(
        &runtime_path,
        "use os.kernel.memory.memory_leveling_manager.MemoryRuntimeMapping\n\nfn find_mapping(id: u64) -> MemoryRuntimeMapping?:\n    nil\n",
    )
    .unwrap();
    std::fs::write(
        &caller_path,
        "use os.kernel.memory.memory_leveling_runtime.find_mapping\n\nfn owner() -> u64:\n    match find_mapping(1):\n        Some(mapping):\n            return mapping.owner_id\n        None:\n            return 0\n",
    )
    .unwrap();

    let paths = [&manager_path, &runtime_path, &caller_path];
    let file_sources: Vec<_> = paths
        .iter()
        .map(|path| ((*path).clone(), std::fs::read_to_string(path).unwrap()))
        .collect();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&os_root), &src_root);

    let mut field_indices: std::collections::HashMap<String, std::collections::HashSet<usize>> =
        std::collections::HashMap::new();
    for fields in result.struct_defs.values() {
        for (index, (field_name, _)) in fields.iter().enumerate() {
            field_indices.entry(field_name.clone()).or_default().insert(index);
        }
    }
    let ambiguous = field_indices
        .into_iter()
        .filter_map(|(name, indices)| (indices.len() > 1).then_some(name))
        .collect();

    let caller_source = std::fs::read_to_string(&caller_path).unwrap();
    let ast = simple_parser::Parser::new(&caller_source).parse().unwrap();
    let resolver = crate::module_resolver::ModuleResolver::new(project_root, os_root.clone())
        .with_extra_source_roots(vec![src_root, os_root]);
    let mut lowerer = crate::hir::Lowerer::with_module_resolver(resolver, caller_path);
    lowerer.set_lenient_types(true);
    lowerer.set_global_struct_defs(std::sync::Arc::new(result.struct_defs));
    lowerer.set_duplicate_global_struct_defs(std::sync::Arc::new(result.duplicate_struct_defs));
    lowerer.set_ambiguous_field_names(std::sync::Arc::new(ambiguous));
    lowerer.set_global_fn_return_types(std::sync::Arc::new(result.fn_return_types));

    let lowered = lowerer.lower_module(&ast).unwrap();
    let owner = lowered
        .functions
        .iter()
        .find(|function| function.name == "owner")
        .unwrap();
    let mapping = owner.locals.iter().find(|local| local.name == "mapping").unwrap();
    assert!(matches!(
        lowered.types.get(mapping.ty),
        Some(crate::hir::HirType::Struct { name, .. }) if name == "MemoryRuntimeMapping"
    ));
    assert!(
        format!("{:?}", owner.body).contains("rt_enum_payload"),
        "materialized Option payload must be extracted before struct field access"
    );
}

#[test]
fn test_build_import_map_records_enum_defs_without_callable_variant_symbols() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(lib_root.join("types")).unwrap();

    let enum_path = lib_root.join("types/inference.spl");
    std::fs::write(
        &enum_path,
        "enum Type:\n    Int(bits: i32, signed: bool)\n    Var(id: i64)\n",
    )
    .unwrap();

    let file_sources = vec![(enum_path.clone(), std::fs::read_to_string(&enum_path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);

    assert!(result.all_mangled.contains_key("Type"));
    assert!(!result.all_mangled.contains_key("Type.Int"));
    assert!(!result.all_mangled.contains_key("Type.Var"));
    assert_eq!(
        result.enum_defs.get("Type"),
        Some(&vec![
            (
                "Int".to_string(),
                Some(vec![
                    simple_parser::Type::Simple("i32".to_string()),
                    simple_parser::Type::Simple("bool".to_string()),
                ]),
            ),
            (
                "Var".to_string(),
                Some(vec![simple_parser::Type::Simple("i64".to_string())]),
            ),
        ])
    );
}

#[test]
fn test_duplicate_global_enum_payload_types_are_erased() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(&lib_root).unwrap();
    let left = lib_root.join("left.spl");
    let right = lib_root.join("right.spl");
    let left_source = "enum Envelope:\n    Value(value: LeftKind)\n    Empty\n";
    let right_source = "enum Envelope:\n    Value(value: RightKind)\n    Empty\n";
    std::fs::write(&left, left_source).unwrap();
    std::fs::write(&right, right_source).unwrap();

    for file_sources in [
        vec![
            (left.clone(), left_source.to_string()),
            (right.clone(), right_source.to_string()),
        ],
        vec![
            (right.clone(), right_source.to_string()),
            (left.clone(), left_source.to_string()),
        ],
    ] {
        let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
        assert_eq!(
            result.enum_defs.get("Envelope"),
            Some(&vec![
                (
                    "Value".to_string(),
                    Some(vec![simple_parser::Type::Simple("Any".to_string())]),
                ),
                ("Empty".to_string(), None),
            ])
        );
    }
}

#[test]
fn test_ambiguous_global_payload_owners_are_erased_in_both_orders() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(&lib_root).unwrap();
    let left = lib_root.join("left.spl");
    let right = lib_root.join("right.spl");
    let envelope = lib_root.join("envelope.spl");
    let left_source = "enum MemorySpace:\n    Shared\n\nstruct Point:\n    x: i64\n";
    let right_source = "enum MemorySpace:\n    Private\n\nstruct Point:\n    y: bool\n";
    let envelope_source = "enum Envelope:\n    Space(value: MemorySpace)\n    Location(value: Point)\n";

    for file_sources in [
        vec![
            (envelope.clone(), envelope_source.to_string()),
            (left.clone(), left_source.to_string()),
            (right.clone(), right_source.to_string()),
        ],
        vec![
            (right.clone(), right_source.to_string()),
            (left.clone(), left_source.to_string()),
            (envelope.clone(), envelope_source.to_string()),
        ],
    ] {
        let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
        assert_eq!(
            result.enum_defs.get("Envelope"),
            Some(&vec![
                (
                    "Space".to_string(),
                    Some(vec![simple_parser::Type::Simple("Any".to_string())]),
                ),
                (
                    "Location".to_string(),
                    Some(vec![simple_parser::Type::Simple("Any".to_string())]),
                ),
            ])
        );
    }
}

#[test]
fn test_duplicate_global_enum_unit_payload_conflict_is_not_order_dependent() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(&lib_root).unwrap();
    let left = lib_root.join("left.spl");
    let right = lib_root.join("right.spl");
    let left_source = "enum Envelope:\n    Empty\n";
    let right_source = "enum Envelope:\n    Empty(value: i64)\n";

    for file_sources in [
        vec![
            (left.clone(), left_source.to_string()),
            (right.clone(), right_source.to_string()),
        ],
        vec![
            (right.clone(), right_source.to_string()),
            (left.clone(), left_source.to_string()),
        ],
    ] {
        let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
        assert_eq!(
            result.enum_defs.get("Envelope"),
            Some(&vec![(
                "Empty".to_string(),
                Some(vec![simple_parser::Type::Simple("Any".to_string())]),
            )])
        );
    }
}

#[test]
fn test_global_enum_payload_keeps_nested_enum_owner() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    std::fs::create_dir_all(&lib_root).unwrap();

    let types_path = lib_root.join("types.spl");
    std::fs::write(
        &types_path,
        "enum MemorySpace:\n    Shared\n    Private\n\nenum Envelope:\n    Space(value: MemorySpace)\n    Empty\n",
    )
    .unwrap();
    let consumer_path = src_root.join("consumer.spl");
    let consumer_source = "fn describe(value: Envelope) -> text:\n    match value:\n        case Envelope.Space(space):\n            match space:\n                case Shared:\n                    return \"shared\"\n                case Private:\n                    return \"private\"\n        case Envelope.Empty:\n            return \"empty\"\n";
    std::fs::write(&consumer_path, consumer_source).unwrap();

    let file_sources = vec![
        (types_path.clone(), std::fs::read_to_string(&types_path).unwrap()),
        (consumer_path.clone(), consumer_source.to_string()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let ast = simple_parser::Parser::new(consumer_source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_global_enum_defs(std::sync::Arc::new(result.enum_defs));
    lowerer.register_global_enums();

    let lowered = lowerer
        .lower_module(&ast)
        .expect("nested imported enum payload should lower");
    let function = lowered
        .functions
        .iter()
        .find(|function| function.name == "describe")
        .unwrap();
    let space = function.locals.iter().find(|local| local.name == "space").unwrap();
    assert!(matches!(
        lowered.types.get(space.ty),
        Some(crate::hir::HirType::Enum { name, .. }) if name == "MemorySpace"
    ));
    let hir = format!("{:?}", function.body);
    assert!(hir.contains("rt_enum_payload"), "{hir}");
    assert!(!hir.contains("Global(\"Shared\")"), "{hir}");

    let mir = crate::mir::lower_to_mir(&lowered).expect("nested imported enum payload should reach MIR");
    let mir = format!("{mir:?}");
    assert!(!mir.contains("global_name: \"Shared\""), "{mir}");
}

#[test]
fn test_llvm_mangle_keeps_result_types_of_imported_callees() {
    use crate::hir::TypeId;
    use crate::mir::{CallTarget, MirInst, VReg};
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new("main".to_string(), TypeId::VOID, simple_parser::Visibility::Private);
    for (dest, name) in [(0, "unknown"), (1, "widen"), (2, "wide")] {
        func.blocks[0].instructions.push(MirInst::ConstInt { dest: VReg(9), value: 1 });
        func.blocks[0].instructions.push(MirInst::Call {
            dest: Some(VReg(dest)),
            target: CallTarget::Pure(name.to_string()),
            args: vec![],
        });
    }
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);
    let source_types = std::collections::HashMap::from([
        ("widen".to_string(), TypeId::F64),
        ("wide".to_string(), TypeId::U64),
        ("not_called".to_string(), TypeId::F32),
    ]);
    let use_map = std::collections::HashMap::from([
        ("widen".to_string(), "conv__widen".to_string()),
        ("wide".to_string(), "conv__wide".to_string()),
    ]);

    let result_types = super::mangle::callee_result_types(&mir, &source_types);
    super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &use_map,
        &std::collections::HashMap::new(),
    );

    assert_eq!(
        super::mangle::result_types_by_callee(&mir, result_types),
        std::collections::HashMap::from([
            ("conv__widen".to_string(), TypeId::F64),
            ("conv__wide".to_string(), TypeId::U64),
        ])
    );
}

#[test]
fn test_llvm_mangle_renames_imported_global_declarations_with_uses() {
    let mut mir = crate::mir::MirModule::new();
    mir.globals
        .push(("MAX_TASKS".to_string(), crate::hir::TypeId::I64, false));
    let mut func = crate::mir::MirFunction::new(
        "main".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::GlobalLoad {
        dest: crate::mir::VReg(0),
        global_name: "MAX_TASKS".to_string(),
        ty: crate::hir::TypeId::I64,
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let mut use_map = std::collections::HashMap::new();
    use_map.insert(
        "MAX_TASKS".to_string(),
        "os__kernel__scheduler__scheduler_types__MAX_TASKS".to_string(),
    );

    let unresolved = super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &use_map,
        &std::collections::HashMap::new(),
    );

    assert_eq!(unresolved, 0);
    assert_eq!(mir.globals[0].0, "os__kernel__scheduler__scheduler_types__MAX_TASKS");
    match &mir.functions[0].blocks[0].instructions[0] {
        crate::mir::MirInst::GlobalLoad { global_name, .. } => {
            assert_eq!(global_name, "os__kernel__scheduler__scheduler_types__MAX_TASKS")
        }
        other => panic!("expected global load, got {other:?}"),
    }
}

#[test]
fn test_llvm_mangle_keeps_local_bodies_owned_despite_runtime_or_import_names() {
    let mut mir = crate::mir::MirModule::new();
    for name in ["rt_file_rename", "eprint", "join"] {
        let mut function = crate::mir::MirFunction::new(
            name.to_string(),
            crate::hir::TypeId::VOID,
            simple_parser::Visibility::Private,
        );
        function.blocks[0].terminator = crate::mir::Terminator::Return(None);
        mir.functions.push(function);
    }
    let mut exported = crate::mir::MirFunction::new(
        "rt_exported_probe".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Public,
    );
    exported.attributes.push("export".to_string());
    exported.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(exported);

    let mut caller = crate::mir::MirFunction::new(
        "caller".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    for name in ["rt_file_rename", "eprint", "join"] {
        caller.blocks[0].instructions.push(crate::mir::MirInst::Call {
            dest: None,
            target: crate::mir::CallTarget::Pure(name.to_string()),
            args: vec![],
        });
    }
    caller.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(caller);

    let import_map = std::collections::HashMap::from([
        ("rt_file_rename".to_string(), "other__rt_file_rename".to_string()),
        ("eprint".to_string(), "other__eprint".to_string()),
        ("join".to_string(), "other__join".to_string()),
    ]);
    let unresolved = super::mangle::mangle_mir(
        &mut mir,
        "owner",
        false,
        &import_map,
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    );

    assert_eq!(unresolved, 0);
    assert_eq!(mir.functions[0].name, "owner__rt_file_rename");
    assert_eq!(mir.functions[1].name, "owner__eprint");
    assert_eq!(mir.functions[2].name, "owner__join");
    assert_eq!(mir.functions[3].name, "rt_exported_probe");
    let caller = &mir.functions[4];
    let targets = caller.blocks[0]
        .instructions
        .iter()
        .map(|inst| match inst {
            crate::mir::MirInst::Call { target, .. } => target.name().to_string(),
            other => panic!("expected call, got {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(targets, ["owner__rt_file_rename", "owner__eprint", "owner__join"]);
}

#[test]
fn test_llvm_mangle_resolves_ambiguous_private_call_to_nearest_module() {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "check_short_grammar_refactor".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::Call {
        dest: None,
        target: crate::mir::CallTarget::Pure("_text_index_len".to_string()),
        args: vec![],
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let expected = "tools__fix__rules__helpers___text_index_len".to_string();
    let all_mangled = std::collections::HashMap::from([(
        "_text_index_len".to_string(),
        vec![
            "nogc_sync_mut__tooling__easy_fix__rules_helpers___text_index_len".to_string(),
            expected.clone(),
        ],
    )]);
    let suffix_index = super::imports::build_suffix_index(&all_mangled);
    let ambiguous_names = std::collections::HashSet::from(["_text_index_len".to_string()]);

    let unresolved = super::mangle::mangle_mir(
        &mut mir,
        "tools__fix__rules__impl___lint_short_grammar",
        false,
        &std::collections::HashMap::new(),
        &ambiguous_names,
        &std::collections::HashMap::new(),
        &suffix_index,
    );

    assert_eq!(unresolved, 0);
    match &mir.functions[0].blocks[0].instructions[0] {
        crate::mir::MirInst::Call { target, .. } => assert_eq!(target.name(), expected),
        other => panic!("expected call, got {other:?}"),
    }
}

#[test]
fn test_llvm_mangle_keeps_equal_distance_ambiguous_private_call_unresolved() {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "check_short_grammar_refactor".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::Call {
        dest: None,
        target: crate::mir::CallTarget::Pure("_text_index_len".to_string()),
        args: vec![],
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let all_mangled = std::collections::HashMap::from([(
        "_text_index_len".to_string(),
        vec![
            "tools__fix__alpha___text_index_len".to_string(),
            "tools__fix__beta___text_index_len".to_string(),
        ],
    )]);
    let suffix_index = super::imports::build_suffix_index(&all_mangled);
    let ambiguous_names = std::collections::HashSet::from(["_text_index_len".to_string()]);

    let unresolved = super::mangle::mangle_mir(
        &mut mir,
        "tools__fix__rules__impl___lint_short_grammar",
        false,
        &std::collections::HashMap::new(),
        &ambiguous_names,
        &std::collections::HashMap::new(),
        &suffix_index,
    );

    assert_eq!(unresolved, 1);
    match &mir.functions[0].blocks[0].instructions[0] {
        crate::mir::MirInst::Call { target, .. } => {
            assert_eq!(target.name(), "_text_index_len")
        }
        other => panic!("expected call, got {other:?}"),
    }
}

#[test]
fn test_llvm_mangle_does_not_rebind_qualified_method_to_unrelated_type() {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "main".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::MethodCallStatic {
        dest: Some(crate::mir::VReg(1)),
        receiver: crate::mir::VReg(0),
        func_name: "str.rfind".to_string(),
        args: vec![],
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let suffix_index = std::collections::HashMap::from([(
        "rfind".to_string(),
        vec!["core__traits__DoubleEndedIterator_dot_rfind".to_string()],
    )]);
    super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &suffix_index,
    );

    match &mir.functions[0].blocks[0].instructions[0] {
        crate::mir::MirInst::MethodCallStatic { func_name, .. } => {
            assert_eq!(func_name, "str.rfind");
        }
        other => panic!("expected static method call, got {other:?}"),
    }
}

#[test]
fn test_llvm_mangle_resolves_desugared_cross_module_method() {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "main".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::MethodCallStatic {
        dest: Some(crate::mir::VReg(1)),
        receiver: crate::mir::VReg(0),
        func_name: "TreeSitter.match_token".to_string(),
        args: vec![],
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let import_map = std::collections::HashMap::from([(
        "treesitter_match_token".to_string(),
        "frontend__treesitter__outline_lexer__treesitter_match_token".to_string(),
    )]);
    super::mangle::mangle_mir(
        &mut mir,
        "frontend__treesitter__outline",
        true,
        &import_map,
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    );

    match &mir.functions[0].blocks[0].instructions[0] {
        crate::mir::MirInst::MethodCallStatic { func_name, .. } => {
            assert_eq!(func_name, "frontend__treesitter__outline_lexer__treesitter_match_token")
        }
        other => panic!("expected static method call, got {other:?}"),
    }
}

#[test]
fn test_re_exports_include_glob_imported_facade_symbols() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let lib_root = src_root.join("lib");
    let os_root = src_root.join("os");
    std::fs::create_dir_all(lib_root.join("nogc_async_mut_noalloc/log")).unwrap();
    std::fs::create_dir_all(os_root.join("kernel/log")).unwrap();
    std::fs::create_dir_all(src_root.join("app")).unwrap();

    let logger_path = lib_root.join("nogc_async_mut_noalloc/log/logger.spl");
    let facade_path = os_root.join("kernel/log/klog_api.spl");
    let consumer_path = src_root.join("app/consumer.spl");

    std::fs::write(&logger_path, "fn log_info(msg: text):\n    pass\n").unwrap();
    std::fs::write(&facade_path, "use lib.nogc_async_mut_noalloc.log.*\nexport log_info\n").unwrap();
    std::fs::write(
        &consumer_path,
        "use os.kernel.log.klog_api.{log_info}\nfn main():\n    log_info(\"x\")\n",
    )
    .unwrap();

    let file_sources = vec![
        (logger_path.clone(), std::fs::read_to_string(&logger_path).unwrap()),
        (facade_path.clone(), std::fs::read_to_string(&facade_path).unwrap()),
        (consumer_path.clone(), std::fs::read_to_string(&consumer_path).unwrap()),
    ];
    let source_dirs = vec![lib_root.clone(), os_root.clone(), src_root.join("app")];
    let result = super::imports::build_import_map(&file_sources, &source_dirs, &src_root);
    // `lib`, `os`, and `app` are three sibling `--source` roots here (all direct
    // children of `src_root`), so `source_root_for_file` now relativizes against
    // their shared ancestor (`src_root`) rather than each root's own directory --
    // this keeps the `lib`/`os` segment that distinguishes them instead of
    // discarding it (see the multi-root sibling collision fix). Compute the
    // expected prefixes the same way `build_import_map` actually does, instead of
    // hard-coding `lib_root`/`os_root` as the relativization root.
    let logger_root = source_root_for_file(&logger_path, &source_dirs, &src_root);
    let facade_root = source_root_for_file(&facade_path, &source_dirs, &src_root);
    let expected = format!("{}__log_info", module_prefix_from_path(&logger_path, &logger_root));
    let facade_prefix = module_prefix_from_path(&facade_path, &facade_root);

    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &result.all_mangled, &result.re_exports);

    assert_eq!(
        result
            .re_exports
            .get(&facade_prefix)
            .and_then(|exports| exports.get("log_info")),
        Some(&expected)
    );
    assert_eq!(use_map.get("log_info"), Some(&expected));
}

#[test]
fn test_duplicate_struct_sidecar_resolves_unique_compiler_context_handle() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_root = project_root.join("src");
    let compiler_root = src_root.join("compiler");
    std::fs::create_dir_all(compiler_root.join("99.loader/loader")).unwrap();
    std::fs::create_dir_all(compiler_root.join("99.loader")).unwrap();
    std::fs::create_dir_all(compiler_root.join("70.backend/linker")).unwrap();

    let alive_ctx = compiler_root.join("99.loader/compiler_sffi.spl");
    let handle_ctx = compiler_root.join("99.loader/loader/compiler_sffi.spl");
    let consumer = compiler_root.join("70.backend/linker/obj_taker.spl");

    std::fs::write(&alive_ctx, "class CompilerContext:\n    alive: bool\n").unwrap();
    std::fs::write(&handle_ctx, "struct CompilerContext:\n    handle: i64\n").unwrap();
    std::fs::write(
        &consumer,
        "struct ObjTaker:\n    compiler_ctx: CompilerContext\n\nfn handle_of(t: ObjTaker) -> i64:\n    return t.compiler_ctx.handle\n",
    )
    .unwrap();

    let file_sources = vec![
        (alive_ctx.clone(), std::fs::read_to_string(&alive_ctx).unwrap()),
        (handle_ctx.clone(), std::fs::read_to_string(&handle_ctx).unwrap()),
        (consumer.clone(), std::fs::read_to_string(&consumer).unwrap()),
    ];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&compiler_root), &src_root);

    let compiler_context_variants = result
        .duplicate_struct_defs
        .get("CompilerContext")
        .expect("expected duplicate CompilerContext layouts");
    assert!(compiler_context_variants
        .iter()
        .any(|fields| fields == &vec![("handle".to_string(), simple_parser::Type::Simple("i64".to_string()))]));

    let mut field_indices: std::collections::HashMap<String, std::collections::HashSet<usize>> =
        std::collections::HashMap::new();
    for fields in result.struct_defs.values() {
        for (idx, (field_name, _)) in fields.iter().enumerate() {
            field_indices.entry(field_name.clone()).or_default().insert(idx);
        }
    }
    let ambiguous: std::collections::HashSet<String> = field_indices
        .into_iter()
        .filter_map(|(name, indices)| if indices.len() > 1 { Some(name) } else { None })
        .collect();

    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&consumer).unwrap())
        .parse()
        .unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_global_struct_defs(std::sync::Arc::new(result.struct_defs));
    lowerer.set_duplicate_global_struct_defs(std::sync::Arc::new(result.duplicate_struct_defs));
    lowerer.set_ambiguous_field_names(std::sync::Arc::new(ambiguous));

    let lowered = lowerer.lower_module(&ast).unwrap();
    let func = &lowered.functions[0];
    let crate::hir::HirStmt::Return(Some(expr)) = &func.body[0] else {
        panic!("expected return statement");
    };
    assert!(matches!(expr.kind, crate::hir::HirExprKind::FieldAccess { .. }));
    assert_eq!(expr.ty, crate::hir::TypeId::I64);
}

/// Defined names of a linked binary or an archive, from its symbol table.
#[cfg(target_os = "linux")]
fn defined_names(path: &Path) -> std::collections::HashSet<String> {
    NativeProjectBuilder::read_global_symbol_types(path)
        .unwrap()
        .into_iter()
        .filter(|(kind, _)| !matches!(kind.as_str(), "U" | "w" | "v"))
        .map(|(_, name)| name)
        .collect()
}

#[cfg(target_os = "linux")]
fn link_core_c_program(dir: &Path, name: &str, source: &str) -> PathBuf {
    let src = dir.join(name);
    std::fs::create_dir_all(&src).unwrap();
    std::fs::write(src.join("main.spl"), source).unwrap();
    let output = dir.join(format!("{name}.bin"));
    let built = NativeProjectBuilder::new(dir.to_path_buf(), output.clone())
        .config(NativeBuildConfig {
            entry_closure: true,
            runtime_bundle: "core-c-bootstrap".to_string(),
            cache_dir: Some(dir.join("cache")),
            ..NativeBuildConfig::default()
        })
        .source_dir(src.clone())
        .entry_file(src.join("main.spl"))
        .build()
        .expect("core-c program should link");
    assert_eq!(built.failed, 0, "{:?}", built.failures);
    output
}

/// A binary with the SMF loader must hold every name of the host symbol table
/// that its runtime archive defines; one without it must not grow.
#[cfg(target_os = "linux")]
#[test]
fn smf_loader_link_gives_every_archived_table_name_an_address() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let table = std::fs::read_to_string(repo_root.join("src/runtime/runtime_alloc_observer.c")).unwrap();
    let listed: Vec<&str> = table
        .lines()
        .filter_map(|line| line.trim().strip_prefix("SPL_HOST_SYMBOL_ROW("))
        .filter_map(|row| row.split_once(", ")?.1.split(')').next())
        .collect();
    assert!(listed.len() > 1000, "only {} table rows read", listed.len());

    let temp = tempfile::tempdir().unwrap();
    let archive = build_core_c_runtime_library(&temp.path().join("runtime")).expect("core-c runtime archive");
    let archived = defined_names(&archive);
    let loader = link_core_c_program(
        temp.path(),
        "loader",
        r#"@unsafe(reason: "table lookup by name", capabilities: [ffi])
extern fn spl_host_symbol_address_v1(name: text) -> i64

fn main():
    var address = 0
    unsafe(capabilities: [ffi]):
        address = spl_host_symbol_address_v1("rt_file_view_close_v1")
    print(address != 0)
"#,
    );
    let present = defined_names(&loader);
    let lacking: Vec<&str> = listed
        .iter()
        .copied()
        .filter(|name| archived.contains(*name) && !present.contains(*name))
        .collect();
    assert!(
        lacking.is_empty(),
        "{} archived table name(s) without an address: {lacking:?}",
        lacking.len()
    );
    let run = std::process::Command::new(&loader).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "true", "{run:?}");

    let plain = link_core_c_program(temp.path(), "plain", "fn main():\n    print(1)\n");
    let plain = defined_names(&plain);
    assert!(!plain.contains("spl_host_symbol_address_v1"));
    assert!(!plain.contains("rt_file_view_close_v1"));
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn smf_host_table_detection_and_exact_roots_read_symbol_tables() {
    let cc = find_c_compiler();
    let temp = tempfile::tempdir().unwrap();
    let object = |name: &str, source: &str| {
        let c = temp.path().join(format!("{name}.c"));
        let o = temp.path().join(format!("{name}.o"));
        std::fs::write(&c, source).unwrap();
        assert!(std::process::Command::new(&cc)
            .arg("-c")
            .arg(&c)
            .arg("-o")
            .arg(&o)
            .status()
            .unwrap()
            .success());
        o
    };
    let caller = object(
        "caller",
        "long spl_host_symbol_address_v1(long); long f(void) { return spl_host_symbol_address_v1(1); }",
    );
    let literal = object(
        "literal",
        "const char *f(void) { return \"spl_host_symbol_address_v1\"; }",
    );
    let owner = object("owner", "long spl_host_symbol_address_v1(long n) { return n; }");
    let references = |objects: &[PathBuf]| NativeProjectBuilder::objects_reference_smf_host_table(objects).unwrap();
    assert!(!references(&[literal.clone(), owner.clone()]));
    assert!(references(&[literal, owner, caller]));

    let table = object(
        "table",
        "extern const char rt_here __attribute__((weak)), rt_gone __attribute__((weak)); const char *t[] = {&rt_here, &rt_gone};",
    );
    let here = object("here", "void rt_here(void) {} void rt_unlisted(void) {}");
    let archive = temp.path().join("libtable.a");
    let ar = super::tools::find_archive_tool().unwrap();
    assert!(std::process::Command::new(ar)
        .arg("rcs")
        .arg(&archive)
        .args([&table, &here])
        .status()
        .unwrap()
        .success());
    assert_eq!(
        NativeProjectBuilder::weakly_referenced_archive_definitions(&archive).unwrap(),
        vec!["rt_here".to_string()]
    );
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn test_runtime_retention_symbols_leave_strong_references_to_section_gc() {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_c = temp.path().join("runtime.c");
    let app_c = temp.path().join("app.c");
    let runtime_o = temp.path().join("runtime.o");
    let runtime_a = temp.path().join("runtime.a");
    let app_o = temp.path().join("app.o");
    let linked = temp.path().join("app");

    std::fs::write(
        &runtime_c,
        r#"
void rt_used(void) {}
void rt_dead(void) {}
void rt_unused(void) {}
void __simple_runtime_init(void) {}
void __simple_runtime_shutdown(void) {}
void rt_set_args(void) {}
void rt_function_not_found(void) {}
void rt_string_new(void) {}
void rt_string_data(void) {}
void rt_string_len(void) {}
void rt_string_bytes(void) {}
void rt_array_new(void) {}
void rt_array_len(void) {}
void rt_declared_only(void) {}
void rt_security_load_registry_sdn(void) {}
"#,
    )
    .unwrap();
    std::fs::write(
        &app_c,
        r#"
extern void rt_used(void);
extern void rt_dead(void);
__asm__(".weak rt_declared_only");
void app_call(void) { rt_used(); }
void dead_call(void) { rt_dead(); }
int main(void) { app_call(); return 0; }
"#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&runtime_c)
        .arg("-o")
        .arg(&runtime_o)
        .status()
        .unwrap()
        .success());
    let tool = find_archive_tool().unwrap();
    assert!(
        archive_create_command(&tool, &runtime_a, std::slice::from_ref(&runtime_o), false, false)
            .status()
            .unwrap()
            .success()
    );
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&app_c)
        .arg("-o")
        .arg(&app_o)
        .status()
        .unwrap()
        .success());

    let mut all_mangled = std::collections::HashMap::new();
    all_mangled.insert("unused".to_string(), vec!["rt_unused".to_string()]);
    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(all_mangled),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let roots = NativeProjectBuilder::runtime_retention_symbols(
        std::slice::from_ref(&app_o),
        &app_o,
        None,
        &runtime_a,
        &imports,
    )
    .unwrap();

    assert!(!roots.contains(&"rt_used".to_string()));
    assert!(!roots.contains(&"rt_dead".to_string()));
    assert!(roots.contains(&"__simple_runtime_init".to_string()));
    assert!(roots.contains(&"rt_function_not_found".to_string()));
    assert!(roots.contains(&"rt_string_bytes".to_string()));
    assert!(!roots.contains(&"rt_unused".to_string()));
    assert!(!roots.contains(&"rt_declared_only".to_string()));
    assert!(!roots.contains(&"rt_security_load_registry_sdn".to_string()));

    let mut link = std::process::Command::new(&cc);
    link.arg(&app_o);
    NativeProjectBuilder::add_elf_undefined_roots(&mut link, &roots);
    assert!(link
        .arg(&runtime_a)
        .arg("-Wl,--gc-sections")
        .arg("-o")
        .arg(&linked)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new(&linked).status().unwrap().success());
    let symbols = nm_command().unwrap().arg("-g").arg(&linked).output().unwrap();
    assert!(symbols.status.success());
    assert!(String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .any(|line| line.split_whitespace().last() == Some("rt_string_bytes")));
    assert!(String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .any(|line| line.split_whitespace().last() == Some("rt_used")));
    assert!(!String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .any(|line| line.split_whitespace().last() == Some("rt_dead")));
}

#[cfg(any(target_os = "linux", target_os = "freebsd"))]
#[test]
fn test_runtime_retention_symbols_include_weak_security_registry_loader() {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let runtime_c = temp.path().join("runtime.c");
    let app_c = temp.path().join("app.c");
    let init_c = temp.path().join("security_init.c");
    let runtime_o = temp.path().join("runtime.o");
    let app_o = temp.path().join("app.o");
    let init_o = temp.path().join("security_init.o");

    std::fs::write(
        &runtime_c,
        r#"
unsigned long long rt_security_load_registry_sdn(const unsigned char* ptr, unsigned long long len) {
    return len + (ptr != 0);
}
"#,
    )
    .unwrap();
    std::fs::write(&app_c, "void app_call(void) {}\n").unwrap();
    std::fs::write(
        &init_c,
        r#"
extern unsigned long long rt_security_load_registry_sdn(const unsigned char*, unsigned long long) __attribute__((weak));
void __module_init_security_registry(void) {
    if (rt_security_load_registry_sdn) {
        rt_security_load_registry_sdn((const unsigned char*)"security", 8);
    }
}
"#,
    )
    .unwrap();

    for (src, obj) in [(&runtime_c, &runtime_o), (&app_c, &app_o), (&init_c, &init_o)] {
        assert!(std::process::Command::new(&cc)
            .args(["-c", "-ffunction-sections", "-fdata-sections"])
            .arg(src)
            .arg("-o")
            .arg(obj)
            .status()
            .unwrap()
            .success());
    }

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };
    let roots = NativeProjectBuilder::runtime_retention_symbols(
        std::slice::from_ref(&app_o),
        &app_o,
        Some(&init_o),
        &runtime_o,
        &imports,
    )
    .unwrap();

    assert!(
        roots.contains(&"rt_security_load_registry_sdn".to_string()),
        "weak security registry loader reference must retain the hosted runtime loader: {:?}",
        roots
    );
}

#[test]
fn test_compiler_rt_builtin_symbols_are_not_stub_candidates() {
    assert!(super::tools::is_compiler_rt_builtin_symbol("__adddf3"));
    assert!(super::tools::is_compiler_rt_builtin_symbol("__fixunsdfdi"));
    assert!(super::tools::is_compiler_rt_builtin_symbol("__muldi3"));
    assert!(!super::tools::is_compiler_rt_builtin_symbol(
        "examples__simple_os___start"
    ));
}

/// GCC's x86 CPU-feature-dispatch support symbols, defined with real bodies in
/// libgcc's `cpuinfo.o`. Regression test for the Windows/MinGW GNU-lane
/// incident where the stub generator fabricated a weak *function* body named
/// `__cpu_model` for what libgcc actually defines as `.bss` *data*, colliding
/// at final link as "multiple definition of `__cpu_model`" (`ld.exe` against
/// `libgcc.a(cpuinfo.o)`).
#[test]
fn test_gcc_cpu_dispatch_symbols_are_not_stub_candidates() {
    assert!(super::tools::is_compiler_rt_builtin_symbol("__cpu_model"));
    assert!(super::tools::is_compiler_rt_builtin_symbol("__cpu_indicator_init"));
    assert!(super::tools::is_compiler_rt_builtin_symbol("__cpu_features2"));
    // Mach-O's extra leading underscore.
    assert!(super::tools::is_compiler_rt_builtin_symbol("___cpu_model"));
    // Must stay an EXACT match, not a prefix: an unrelated application symbol
    // that merely starts with "__cpu" is a real stub candidate and must not
    // be silently swallowed by this exclusion.
    assert!(!super::tools::is_compiler_rt_builtin_symbol(
        "__cpu_scaling_governor_get"
    ));
}

#[test]
/// A fabricated stub returns the tagged-nil sentinel 3, so a stubbed `bcmp`
/// answers "different" for every comparison. aarch64 clang lowers
/// equality-only memcmp to `bcmp`, which made `text == text` and
/// `starts_with` silently false in every native-built binary on this host and
/// left the Stage-3 admission planner rejecting its own valid
/// `--bootstrap-reason`. These names must never be stub candidates.
// glibc/POSIX libc names: Windows resolves its CRT through `is_windows_system_name`.
#[cfg(not(target_os = "windows"))]
#[test]
fn test_libc_names_are_not_stub_candidates() {
    for symbol in [
        "bcmp",
        "strncasecmp",
        "strpbrk",
        "strtok_r",
        "atoi",
        "isatty",
        "fsync",
        "openat",
        "pread",
        "pwrite",
        "localtime_r",
        "sched_yield",
        "pthread_once",
        "pthread_mutex_trylock",
        "__assert_fail",
        "__clear_cache",
        // riscv64 glibc: libgcc __clear_cache calls it; a stub shadowed the real icache flush.
        "__riscv_flush_icache",
        "__sigsetjmp",
        // glibc >= 2.38 emits these C23 spellings; a host newer than the list
        // anticipated used to stub them.
        "__ctype_b_loc",
        "__isoc23_strtol",
        "__isoc23_sscanf",
        "__isoc99_sscanf",
    ] {
        assert!(
            super::tools::is_system_symbol(symbol),
            "{symbol} must resolve from libc, never be weak-stubbed"
        );
    }
}

fn test_cxx_abi_symbols_are_not_stub_candidates() {
    assert!(super::tools::is_system_symbol("__Znwm"));
    assert!(super::tools::is_system_symbol("_Znwm"));
    assert!(super::tools::is_system_symbol("__ZN4llvm2cl6OptionE"));
    assert!(super::tools::is_system_symbol("_GLOBAL_OFFSET_TABLE_"));
    assert!(super::tools::is_system_symbol("__tls_get_addr"));
    assert!(super::tools::is_system_symbol("_Unwind_Resume"));
    assert!(super::tools::is_system_symbol("cfsetispeed@GLIBC_2.2.5"));
    assert!(super::tools::is_system_symbol("pthread_atfork"));
    assert!(super::tools::is_system_symbol("rewind"));
    assert!(super::tools::is_system_symbol("_rewind"));
    assert!(super::tools::is_system_symbol("perror"));
    assert!(super::tools::is_system_symbol("_perror"));
    assert!(super::tools::is_system_symbol("strcasestr"));
    assert!(super::tools::is_system_symbol("_strcasestr"));
    // POSIX names: system on every host.
    for symbol in [
        "_cfgetispeed",
        "_clock_getres",
        "_flock",
        "_recvmsg",
        "_sendfile",
        "_sigaltstack",
        "_socketpair",
    ] {
        assert!(super::tools::is_system_symbol(symbol), "{symbol}");
    }
    // Darwin-only (ObjC runtime / BSD attrlist) names: is_system_symbol is
    // HOST-gated (is_macos_system_symbol runs only on macOS), so a Linux host
    // correctly does not treat them as system -- there they are genuinely
    // unresolvable, and a stub would hide that. Pin them on macOS only.
    if cfg!(target_os = "macos") {
        for symbol in [
            "_class_addMethod",
            "_fsetattrlist",
            "_getpeereid",
            "_ivar_getName",
            "_method_getImplementation",
            "_protocol_getName",
            "_setattrlist",
        ] {
            assert!(super::tools::is_system_symbol(symbol), "{symbol}");
        }
    }
    assert!(!super::tools::is_system_symbol("app__mcp__main"));
}

#[test]
fn test_mingw_crt_symbols_follow_output_target_not_build_host() {
    let target = simple_common::target::Target::parse("x86_64-pc-windows-gnu").unwrap();
    for symbol in [
        "__main",
        "_tls_index",
        "__mingw_strtod",
        "cbrt",
        "cosh",
        "fma",
        "fmaf",
        "hypot",
        "raise",
        "sinh",
        "tanh",
        "wcscmp",
        "wcscpy",
    ] {
        assert!(
            super::tools::is_system_symbol_for_target(symbol, target),
            "{symbol} must resolve from the MinGW CRT, never generated stubs"
        );
    }
    assert!(!super::tools::is_system_symbol_for_target("app__main", target));
}

/// i386 COFF prefixes C names with `_`: mingw's stack probe `_alloca` is the
/// undefined symbol `__alloca` in LLVM i686 objects. Stubbing it links but
/// skips guard-page probing for large frames.
#[test]
fn test_mingw_i686_decorated_crt_symbols_are_never_stub_candidates() {
    let target = simple_common::target::Target::parse("i686-pc-windows-gnu").unwrap();
    for symbol in ["__alloca", "___chkstk", "___chkstk_ms", "___main"] {
        assert!(
            super::tools::is_system_symbol_for_target(symbol, target),
            "{symbol} must resolve from the i686 MinGW CRT/compiler-rt, never generated stubs"
        );
    }
    assert!(!super::tools::is_system_symbol_for_target("_app__main", target));
}

#[test]
fn test_mingw_i686_stdcall_decorated_win32_symbols_are_never_stub_candidates() {
    let target = simple_common::target::Target::parse("i686-pc-windows-gnu").unwrap();
    for symbol in ["_Sleep@4", "_GetLastError@0", "_CreateProcessW@40", "_CloseHandle@4"] {
        assert!(
            super::tools::is_system_symbol_for_target(symbol, target),
            "{symbol} is a kernel32 stdcall import, never a generated stub"
        );
    }
    assert!(!super::tools::is_system_symbol_for_target("_app_fn@4", target));
}

#[test]
fn test_msvc_win32_and_ucrt_imports_are_never_stub_candidates() {
    let target = simple_common::target::Target::parse("x86_64-pc-windows-msvc").unwrap();
    for symbol in [
        "AcquireSRWLockExclusive",
        "BCryptOpenAlgorithmProvider",
        "D3D11CreateDevice",
        "InitializeProcThreadAttributeList",
        "K32GetProcessMemoryInfo",
        "Sleep",
        "TerminateProcess",
        "_fstat64i32",
        "_time64",
        "ferror",
        "signal",
        "wcslen",
        "__chkstk",
        "_fltused",
        "_stat64i32",
        "_errno",
        "_get_osfhandle",
        "_wfopen",
        "ldexp",
        "TransmitFile",
    ] {
        assert!(
            super::tools::is_system_symbol_for_target(symbol, target),
            "{symbol} must resolve from kernel32/bcrypt/psapi/d3d11/ucrt, never generated stubs"
        );
    }
    assert!(!super::tools::is_system_symbol_for_target("app__main", target));
}

#[test]
fn test_inline_asm_symbols_are_never_weak_stub_candidates() {
    assert!(super::stubs::is_inline_asm_symbol("__simple_asm_Hf5014a9fdb029e11"));
    assert!(super::stubs::is_inline_asm_symbol("___simple_asm_Hf5014a9fdb029e11"));
    assert!(!super::stubs::is_inline_asm_symbol("_app__main"));
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_versioned_termios_symbols_are_not_stub_candidates() {
    for symbol in [
        "cfgetispeed@GLIBC_2.2.5",
        "cfgetospeed@GLIBC_2.2.5",
        "cfsetispeed@GLIBC_2.2.5",
        "cfsetospeed@GLIBC_2.2.5",
        "cfsetspeed@GLIBC_2.2.5",
    ] {
        assert!(super::tools::is_system_symbol(symbol), "{symbol}");
    }
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_generate_stub_object_skips_optional_weak_entry_hooks() {
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let main_c = temp.path().join("main.c");
    let main_o = temp.path().join("main.o");

    std::fs::write(
        &main_c,
        r#"
extern int __attribute__((weak)) spl_main(void);
extern void __attribute__((weak)) rt_set_args(int argc, char** argv);
extern void __attribute__((weak)) __simple_runtime_init(void);
extern void __attribute__((weak)) __simple_runtime_shutdown(void);
extern void __attribute__((weak)) __simple_call_module_inits(void);

int main(int argc, char** argv) {
    if (__simple_runtime_init) __simple_runtime_init();
    if (__simple_call_module_inits) __simple_call_module_inits();
    if (rt_set_args) rt_set_args(argc, argv);
    return spl_main ? spl_main() : 0;
}
"#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let stub_o = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports).unwrap();
    let output = std::process::Command::new("nm")
        .arg("-g")
        .arg(&stub_o)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("spl_main"));
    assert!(!stdout.contains("rt_set_args"));
    assert!(!stdout.contains("__simple_runtime_init"));
    assert!(!stdout.contains("__simple_runtime_shutdown"));
    assert!(!stdout.contains("__simple_call_module_inits"));
}

#[cfg(not(target_os = "windows"))]
#[test]
fn empty_module_init_set_still_emits_main_stub_owner() {
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("probe");
    let builder = NativeProjectBuilder::new(temp.path().to_path_buf(), output);

    let init_object = builder
        .generate_init_caller(temp.path(), &[], None)
        .unwrap()
        .0
        .expect("empty init set must still own __simple_call_module_inits");
    let symbols = std::process::Command::new("nm")
        .arg("-g")
        .arg(&init_object)
        .output()
        .unwrap();
    assert!(symbols.status.success());
    assert!(String::from_utf8_lossy(&symbols.stdout).contains("__simple_call_module_inits"));

    let main_object = builder.compile_main_stub(temp.path()).unwrap();
    let args_provider = temp.path().join("args-provider.cpp");
    let args_provider_object = temp.path().join("args-provider.o");
    std::fs::write(&args_provider, "extern \"C\" void rt_set_args(int, char**) {}\n").unwrap();
    assert!(std::process::Command::new("c++")
        .args(["-c"])
        .arg(&args_provider)
        .arg("-o")
        .arg(&args_provider_object)
        .status()
        .unwrap()
        .success());

    #[cfg(target_os = "macos")]
    {
        let symbols = std::process::Command::new("nm")
            .arg("-g")
            .arg(&main_object)
            .output()
            .unwrap();
        let symbols = String::from_utf8_lossy(&symbols.stdout);
        assert!(symbols.lines().any(|line| line.contains(" U _rt_set_args")));
        assert!(!symbols
            .lines()
            .any(|line| { line.contains(" _rt_set_args") && !line.contains(" U _rt_set_args") }));
    }

    let linked_probe = temp.path().join("linked-probe");
    let link_status = std::process::Command::new("c++")
        .arg(&main_object)
        .arg(&init_object)
        .arg(&args_provider_object)
        .arg("-o")
        .arg(&linked_probe)
        .status()
        .unwrap();
    assert!(
        link_status.success(),
        "main-stub optional hooks must link with the required argv provider"
    );
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_bootstrap_stub_mode_defers_libc_process_symbols_to_linker() {
    let _guard = no_stub_fallback_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let previous = std::env::var("SIMPLE_STUB_MISSING_RT").ok();
    std::env::set_var("SIMPLE_STUB_MISSING_RT", "1");

    let temp = tempfile::tempdir().unwrap();
    let main_c = temp.path().join("main.c");
    let main_o = temp.path().join("main.o");

    std::fs::write(
        &main_c,
        r#"
#include <stdio.h>
int main(void) {
    FILE* f = popen("printf 2", "r");
    if (!f) return 1;
    char buf[8];
    char* got = fgets(buf, sizeof(buf), f);
    return got ? pclose(f) : 1;
}
"#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let stub_o = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports).unwrap();

    match previous.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_STUB_MISSING_RT", value),
        None => std::env::remove_var("SIMPLE_STUB_MISSING_RT"),
    }

    let output = std::process::Command::new("nm").arg("-g").arg(stub_o).output().unwrap();
    assert!(output.status.success());
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(!stdout.contains("popen"));
    assert!(!stdout.contains("fgets"));
    assert!(!stdout.contains("pclose"));
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_no_stub_fallback_defers_unresolved_host_symbols_to_linker() {
    let _guard = no_stub_fallback_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let previous = std::env::var("SIMPLE_NO_STUB_FALLBACK").ok();
    std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");

    let temp = tempfile::tempdir().unwrap();
    let main_c = temp.path().join("main.c");
    let main_o = temp.path().join("main.o");

    std::fs::write(
        &main_c,
        r#"
extern long missing_simple_symbol(void);
int main(void) {
    return (int)missing_simple_symbol();
}
"#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let stub_o = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports).unwrap();

    match previous.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_NO_STUB_FALLBACK", value),
        None => std::env::remove_var("SIMPLE_NO_STUB_FALLBACK"),
    }

    let output = std::process::Command::new("nm").arg("-g").arg(stub_o).output().unwrap();
    assert!(output.status.success());
    assert!(!String::from_utf8_lossy(&output.stdout).contains("missing_simple_symbol"));
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_no_stub_fallback_keeps_resolved_simple_aliases() {
    let _guard = no_stub_fallback_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let previous = std::env::var("SIMPLE_NO_STUB_FALLBACK").ok();
    std::env::set_var("SIMPLE_NO_STUB_FALLBACK", "1");

    let temp = tempfile::tempdir().unwrap();
    let main_c = temp.path().join("main.c");
    let main_o = temp.path().join("main.o");
    std::fs::write(
        &main_c,
        r#"
extern long run_check(void);
long cli__check__run_check(void) { return 7; }
int main(void) { return (int)run_check(); }
"#,
    )
    .unwrap();
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };
    let stub_o = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports).unwrap();

    match previous.as_deref() {
        Some(value) => std::env::set_var("SIMPLE_NO_STUB_FALLBACK", value),
        None => std::env::remove_var("SIMPLE_NO_STUB_FALLBACK"),
    }

    let output = std::process::Command::new("nm").arg("-g").arg(stub_o).output().unwrap();
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("run_check"));
}

#[cfg(target_os = "linux")]
#[test]
fn test_core_c_lane_builds_and_runs_hello_world_small() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let output_dir = PathBuf::from("/tmp/simple-core-c-regression");
    let _ = std::fs::create_dir_all(&output_dir);
    let output = output_dir.join("hello_simple");

    let result = NativeProjectBuilder::new(repo_root.clone(), output.clone())
        .config(NativeBuildConfig {
            entry_closure: true,
            runtime_bundle: "core-c".to_string(),
            strip: true,
            incremental: false,
            ..NativeBuildConfig::default()
        })
        .source_dir(repo_root.join("src/lib"))
        .source_dir(repo_root.join("src/app"))
        .entry_file(repo_root.join("examples/01_getting_started/hello_native.spl"))
        .build()
        .unwrap();

    assert!(result.binary_size < 128_000, "hello too large: {}", result.binary_size);

    let run = std::process::Command::new(&output).output().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert!(
            run.status.success(),
            "hello exit: code={:?} signal={:?} stdout=`{}` stderr=`{}` path={}",
            run.status.code(),
            run.status.signal(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr),
            output.display()
        );
    }
    #[cfg(not(unix))]
    {
        assert!(
            run.status.success(),
            "hello exit: code={:?} stdout=`{}` stderr=`{}` path={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr),
            output.display()
        );
    }
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "Hello World");
}

#[cfg(target_os = "linux")]
#[test]
fn test_native_project_emit_archive_writes_static_archive() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();
    let module = source_dir.join("runtime_piece.spl");
    std::fs::write(
        &module,
        r#"
fn simple_core_archive_probe() -> i64:
    return 42

fn rt_simple_core_archive_probe() -> i64:
    return 7

fn __simple_core_archive_probe() -> i64:
    return 9

fn plain_archive_param_probe(value: i64) -> i64:
    return value + 1

fn rt_archive_param_probe(value: i64) -> i64:
    return value + 2

fn rt_value_int(value: i64) -> i64:
    return value << 3

security gate ArchiveSecurityGate:
    from feature user
    to feature admin
    policy ArchivePolicy
    audit all
    sandbox archive_sandbox

sandbox archive_sandbox:
    backend auto
"#,
    )
    .unwrap();

    let archive = temp.path().join("libsimple_runtime.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(NativeBuildConfig {
            emit_archive: true,
            clean: true,
            incremental: false,
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(source_dir)
        .build()
        .unwrap();

    assert_eq!(result.output, archive);
    assert!(archive.exists());
    assert!(std::fs::metadata(&archive).unwrap().len() > 0);

    let symbols = std::process::Command::new("nm")
        .arg("-g")
        .arg("--defined-only")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(symbols.status.success());
    let stdout = String::from_utf8_lossy(&symbols.stdout);
    assert!(
        stdout.contains("simple_core_archive_probe"),
        "archive symbols did not include probe function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("rt_simple_core_archive_probe"),
        "archive symbols did not include runtime-style probe function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("__simple_core_archive_probe"),
        "archive symbols did not include __simple-style probe function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("plain_archive_param_probe"),
        "archive symbols did not include plain parameterized probe function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("rt_archive_param_probe"),
        "archive symbols did not include runtime-style parameterized probe function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("rt_value_int"),
        "archive symbols did not include known runtime-SFFI parameterized function:\n{}",
        stdout
    );
    assert!(
        stdout.contains("__module_init_security_registry"),
        "archive symbols did not include generated security registry module init:\n{}",
        stdout
    );
    assert!(
        stdout.contains("__simple_call_module_inits"),
        "archive symbols did not include generated module-init caller:\n{}",
        stdout
    );
}

#[cfg(target_os = "linux")]
#[test]
fn test_simple_runtime_memory_intrinsics_lower_without_helper_symbols() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();
    let module = source_dir.join("memory_intrinsics.spl");
    std::fs::write(
        &module,
        r#"
extern fn spl_load_i64(ptr: i64, offset: i64) -> i64
extern fn spl_store_i64(ptr: i64, offset: i64, value: i64)
extern fn spl_load_u8(ptr: i64, offset: i64) -> i64
extern fn spl_store_u8(ptr: i64, offset: i64, value: i64)

fn probe_store_i64(ptr: i64, offset: i64, value: i64):
    spl_store_i64(ptr, offset, value)

fn probe_load_i64(ptr: i64, offset: i64) -> i64:
    return spl_load_i64(ptr, offset)

fn probe_store_u8(ptr: i64, offset: i64, value: i64):
    spl_store_u8(ptr, offset, value)

fn probe_load_u8(ptr: i64, offset: i64) -> i64:
    return spl_load_u8(ptr, offset)
"#,
    )
    .unwrap();

    let archive = temp.path().join("libsimple_runtime.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(NativeBuildConfig {
            emit_archive: true,
            clean: true,
            incremental: false,
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(source_dir)
        .build()
        .unwrap();

    assert_eq!(result.output, archive);
    assert!(archive.exists());

    let symbols = std::process::Command::new("nm")
        .arg("-u")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(symbols.status.success());
    let undefineds = String::from_utf8_lossy(&symbols.stdout);
    for helper in ["spl_load_i64", "spl_store_i64", "spl_load_u8", "spl_store_u8"] {
        assert!(
            !undefineds.contains(helper),
            "memory intrinsic {helper} leaked as undefined helper symbol:\n{undefineds}"
        );
    }

    let probe_source = temp.path().join("memory_intrinsics_probe.c");
    let probe_exe = temp.path().join("memory_intrinsics_probe");
    std::fs::write(
        &probe_source,
        r#"
#include <stdint.h>

void probe_store_i64(int64_t ptr, int64_t offset, int64_t value);
int64_t probe_load_i64(int64_t ptr, int64_t offset);
void probe_store_u8(int64_t ptr, int64_t offset, int64_t value);
int64_t probe_load_u8(int64_t ptr, int64_t offset);

int main(void) {
    uint8_t bytes[24] = {0};
    probe_store_i64((int64_t)(uintptr_t)bytes, 8, 0x1122334455667788LL);
    if (probe_load_i64((int64_t)(uintptr_t)bytes, 8) != 0x1122334455667788LL) return 10;
    probe_store_u8((int64_t)(uintptr_t)bytes, 3, 0xab);
    if (probe_load_u8((int64_t)(uintptr_t)bytes, 3) != 0xab) return 11;
    return 0;
}
"#,
    )
    .unwrap();
    let status = std::process::Command::new(find_c_compiler())
        .arg(&probe_source)
        .arg(&archive)
        .arg("-o")
        .arg(&probe_exe)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile Simple memory intrinsic probe");
    let output = std::process::Command::new(&probe_exe).output().unwrap();
    assert!(
        output.status.success(),
        "Simple memory intrinsic probe failed: code={:?} stdout=`{}` stderr=`{}`",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_simple_core_source_tree_emits_partial_runtime_archive() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let source_dir = repo_root.join("src/runtime/simple_core");
    let temp = tempfile::tempdir().unwrap();
    let archive = temp.path().join("libsimple_runtime.a");

    let result = NativeProjectBuilder::new(repo_root.clone(), archive.clone())
        .config(NativeBuildConfig {
            emit_archive: true,
            clean: true,
            incremental: false,
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(source_dir)
        .build()
        .unwrap();

    assert_eq!(result.output, archive);
    assert!(archive.exists());
    let symbols = std::process::Command::new("nm")
        .arg("-g")
        .arg("--defined-only")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(symbols.status.success());
    let stdout = String::from_utf8_lossy(&symbols.stdout);
    let missing = simple_common::CORE_REQUIRED_RUNTIME_SYMBOLS
        .iter()
        .filter(|symbol| {
            !stdout.lines().any(|line| {
                let Some(sym) = line.split_whitespace().last() else {
                    return false;
                };
                #[cfg(target_os = "macos")]
                let sym = sym.strip_prefix('_').unwrap_or(sym);
                sym == **symbol
            })
        })
        .copied()
        .collect::<Vec<_>>();
    assert!(
        missing.is_empty() && runtime_archive_has_core_required_symbols(&archive),
        "pure-Simple source tree missing core-required symbols: {missing:?}"
    );
    for symbol in [
        "__simple_runtime_init",
        "__simple_runtime_shutdown",
        "rt_value_int",
        "rt_value_as_int",
        "rt_value_u64",
        "rt_value_as_u64",
        "rt_pool_safepoint",
        "rt_value_float",
        "rt_value_bool",
        "rt_value_nil",
        "rt_alloc",
        "rt_realloc",
        "rt_free",
        "rt_memcpy",
        "rt_memset",
        "rt_exit",
        "rt_time_now_unix",
        "rt_sleep_ms",
        "rt_panic",
        "rt_stdout_flush",
        "rt_stderr_flush",
        "rt_array_new",
        "rt_array_new_with_cap_u64",
        "rt_array_len",
        "rt_array_get",
        "rt_array_set",
        "rt_array_push",
        "rt_array_pop",
        "rt_for_iterable",
        "rt_typed_words_u64_data_at_checked",
        "rt_typed_words_u64_raw_data_at",
        "rt_typed_words_u64_store_known_data_at",
        "rt_string_new",
        "rt_string_len",
        "rt_string_data",
        "rt_string_bytes",
        "rt_string_char_code_at",
        "rt_any_add",
        "rt_string_concat",
        "rt_len",
        "rt_native_eq",
        "rt_native_neq",
        "rt_slice",
        "rt_string_starts_with",
        "rt_string_ends_with",
        "rt_string_trim",
        "rt_string_trim_start",
        "rt_string_to_int",
        "rt_string_replace",
        "rt_to_string",
        "rt_stdout_write",
        "rt_stderr_write",
        "stdin_read_char",
        "print_raw",
    ] {
        assert!(
            stdout.contains(symbol),
            "pure-Simple runtime archive missing {symbol}:\n{stdout}"
        );
    }

    let probe_source = temp.path().join("simple_core_value_memory_probe.c");
    let probe_exe = temp.path().join("simple_core_value_memory_probe");
    std::fs::write(
        &probe_source,
        r#"
#include <stdint.h>
#include <string.h>
#include "runtime.h"

int main(void) {
    extern int64_t rt_value_as_int(int64_t);
    extern int64_t rt_string_bytes(int64_t);
    extern int64_t rt_string_char_code_at(int64_t, int64_t);
    extern int64_t rt_any_add(int64_t, int64_t);
    extern int64_t rt_for_iterable(int64_t);
    extern int64_t rt_index_get(int64_t, int64_t);
    extern int8_t rt_index_set(int64_t, int64_t, int64_t);
    extern int64_t rt_pool_safepoint(void);
    extern int64_t rt_dict_new(int64_t);
    extern int64_t rt_dict_get(int64_t, int64_t);
    extern int8_t rt_dict_set(int64_t, int64_t, int64_t);
    extern int8_t rt_dict_contains(int64_t, int64_t);
    extern int8_t rt_dict_remove(int64_t, int64_t);
    extern int64_t rt_dict_len(int64_t);
    extern int64_t rt_dict_keys(int64_t);
    extern int64_t rt_dict_values(int64_t);
    extern int64_t rt_dict_entries(int64_t);
    extern int8_t rt_is_none(int64_t);
    extern int64_t rt_string_builder_new(void);
    extern int64_t rt_string_builder_push(int64_t, int64_t);
    extern int64_t rt_string_builder_finish(int64_t);
    extern int64_t rt_string_builder_len(int64_t);
    if (rt_value_int(7) != 56) return 10;
    if (rt_value_as_int(rt_value_int(-7)) != -7) return 15;
    int64_t boxed_u64_max = rt_value_u64(-1);
    if ((uint64_t)rt_value_as_u64(boxed_u64_max) != UINT64_MAX) return 106;
    if (rt_native_eq(boxed_u64_max, rt_value_int(-1))) return 107;
    if (!rt_native_eq(rt_value_u64(7), rt_value_int(7))) return 108;
    if (rt_pool_safepoint() != 0) return 16;
    if (rt_for_iterable(rt_value_int(9)) != rt_value_int(9)) return 17;
    if (rt_value_as_int(rt_any_add(rt_value_int(4), rt_value_int(5))) != 9) return 18;
    if (rt_value_bool(1) != 11) return 11;
    if (rt_value_bool(0) != 19) return 12;
    if (rt_value_nil() != 3) return 13;
    double float_input = 3.141592653589793;
    int64_t float_bits = 0;
    memcpy(&float_bits, &float_input, sizeof(float_bits));
    int64_t boxed_float = rt_value_float(float_input);
    int64_t float_ptr = boxed_float & ~7LL;
    if ((boxed_float & 7LL) != 1LL || float_ptr < 4096 ||
        (*(uint32_t*)(uintptr_t)float_ptr) != UINT32_C(0x464C5431) ||
        (*(int64_t*)(uintptr_t)(float_ptr + 8)) != float_bits) return 14;

    uint8_t* p = (uint8_t*)rt_alloc(4);
    if (!p) return 20;
    rt_memset(p, 0x5a, 4);
    if (p[0] != 0x5a || p[3] != 0x5a) return 21;
    uint8_t* q = (uint8_t*)rt_alloc(4);
    if (!q) return 22;
    rt_memset(q, 0x21, 4);
    rt_memcpy(p, q, 4);
    if (p[0] != 0x21 || p[3] != 0x21) return 23;
    p = (uint8_t*)rt_realloc(p, 8);
    if (!p || p[0] != 0x21) return 24;
    rt_free(q);
    rt_free(p);
    if (rt_time_now_unix() <= 0) return 30;
    rt_sleep_ms(0);
    rt_stdout_flush();
    rt_stderr_flush();

    SplArray* a = rt_array_new(1);
    if (!a) return 40;
    if (rt_array_len(a) != 0) return 41;
    if (!rt_array_push(a, rt_value_int(10))) return 42;
    if (!rt_array_push(a, rt_value_int(20))) return 43;
    if (rt_array_len(a) != 2) return 44;
    if (rt_array_get(a, 0) != rt_value_int(10)) return 45;
    if (rt_array_get(a, 1) != rt_value_int(20)) return 46;
    rt_array_set(a, -1, rt_value_int(30));
    if (rt_array_get(a, 1) != rt_value_int(30)) return 47;
    extern int64_t rt_array_pop(SplArray*);
    extern int64_t rt_typed_words_u64_data_at_checked(int64_t, int64_t, int64_t);
    if (rt_array_pop(a) != rt_value_int(30)) return 48;
    if (rt_array_len(a) != 1) return 49;
    if (rt_array_get(a, 99) != 3) return 50;
    SplArray* boxed_words = rt_array_new(1);
    if (!boxed_words || !rt_array_push(boxed_words, boxed_u64_max)) return 114;
    if ((uint64_t)rt_value_as_u64(rt_array_get(boxed_words, 0)) != UINT64_MAX) return 115;
    SplArray* indexed = rt_array_new(10);
    if (!indexed) return 51;
    for (int64_t i = 0; i < 10; i++) {
        if (!rt_array_push(indexed, rt_value_int(i))) return 52;
    }
    if (rt_index_get((int64_t)indexed, rt_value_int(8)) != rt_value_int(8)) return 53;
    if (!rt_index_set((int64_t)indexed, rt_value_int(8), rt_value_int(80))) return 54;
    if (rt_array_get(indexed, 8) != rt_value_int(80)) return 55;
    SplArray* words = rt_array_new_with_cap_u64(2);
    if (!words) return 51;
    int64_t word_header = rt_array_header_ptr(words);
    int64_t word_data = rt_array_data_ptr(words);
    if (!rt_typed_words_u64_store_known_data_at(word_header, word_data, 0, 0x102030405060708LL)) return 52;
    if (rt_typed_words_u64_data_at_checked(word_header, word_data, 0) != 0x102030405060708LL) return 53;
    if (rt_typed_words_u64_raw_data_at(word_data, 0) != 0x102030405060708LL) return 54;
    if (rt_typed_words_u64_data_at_checked(word_header, word_data, 3) != 0) return 55;

    int64_t s = rt_string_new((const uint8_t*)" 123 ", 5);
    if (rt_string_len(s) != 5) return 60;
    if (memcmp(rt_string_data(s), " 123 ", 5) != 0) return 61;
    if (rt_len(s) != 5) return 62;
    int64_t trim_started = rt_string_trim_start(s);
    if (rt_string_len(trim_started) != 4 || memcmp(rt_string_data(trim_started), "123 ", 4) != 0) return 105;
    int64_t t = rt_string_new((const uint8_t*)"abc", 3);
    SplArray* t_bytes = (SplArray*)rt_string_bytes(t);
    /* rt_string_bytes creates ordinary flags==0 word-slot arrays whose elements
       are tagged RuntimeValue integers (aligned across Rust, C, and core_string.spl
       in 0c32c2464db5). */
    if (rt_array_len(t_bytes) != 3 || rt_value_as_int(rt_array_get(t_bytes, 1)) != 'b') return 77;
    if (rt_string_char_code_at(t, 2) != 'c') return 78;
    int64_t utf8 = rt_string_new((const uint8_t*)"\xC3\xA9", 2);
    if (rt_string_char_code_at(utf8, 0) != 0xE9) return 79;

    int64_t dict = rt_dict_new(1);
    if (dict == 3 || rt_dict_len(dict) != 0) return 80;
    int64_t key1 = rt_string_new((const uint8_t*)"k", 1);
    int64_t key2 = rt_string_new((const uint8_t*)"k", 1);
    if (!rt_dict_set(dict, key1, rt_value_int(1))) return 81;
    if (!rt_dict_set(dict, key2, rt_value_int(2))) return 82;
    if (rt_dict_len(dict) != 1 || rt_dict_get(dict, key1) != rt_value_int(2)) return 83;
    if (!rt_dict_set(dict, 5, rt_value_int(3))) return 84;
    if (rt_dict_get(dict, rt_value_int(5)) != rt_value_int(3)) return 85;
    int64_t key3 = rt_string_new((const uint8_t*)"z", 1);
    if (!rt_index_set(dict, key3, rt_value_int(4))) return 86;
    if (rt_index_get(dict, key3) != rt_value_int(4)) return 87;
    if (rt_array_len((SplArray*)rt_dict_keys(dict)) != 3) return 88;
    if (rt_array_len((SplArray*)rt_dict_values(dict)) != 3) return 89;
    int64_t entries = rt_dict_entries(dict);
    if (rt_array_len((SplArray*)entries) != 3) return 90;
    if (rt_array_len((SplArray*)rt_array_get((SplArray*)entries, 0)) != 2) return 91;
    if (!rt_dict_contains(dict, key3) || !rt_dict_remove(dict, key3)) return 92;
    if (rt_dict_contains(dict, key3) || rt_dict_get(dict, key3) != 3) return 93;
    int64_t uint_dict = rt_dict_new(2);
    if (!rt_dict_set(uint_dict, rt_value_u64(0), rt_value_int(10))) return 109;
    if (!rt_dict_set(uint_dict, rt_value_u64(INT64_C(1) << 61), rt_value_int(20))) return 110;
    if (rt_dict_len(uint_dict) != 2) return 111;
    if (rt_value_as_int(rt_dict_get(uint_dict, rt_value_u64(0))) != 10) return 112;
    if (rt_value_as_int(rt_dict_get(uint_dict, rt_value_u64(INT64_C(1) << 61))) != 20) return 113;

    int64_t none = rt_enum_new(1, 1, 3);
    int64_t some = rt_enum_new(1, 0, rt_value_int(9));
    if (rt_enum_id(none) != 1 || rt_enum_id(some) != 1 || rt_enum_id(rt_value_int(9)) != -1) return 104;
    if (!rt_is_none(none) || rt_is_some(none)) return 94;
    if (rt_is_none(some) || !rt_is_some(some)) return 95;
    if ((uint32_t)rt_enum_discriminant(some) != 0u) return 96;
    if (!rt_enum_check_discriminant(some, 0u)) return 97;
    if (rt_enum_payload(some) != rt_value_int(9)) return 98;
    int64_t uint_inner = rt_enum_new(77, 1, boxed_u64_max);
    int64_t uint_outer = rt_enum_new(78, 1, uint_inner);
    if ((uint64_t)rt_value_as_u64(rt_enum_payload(rt_enum_payload(uint_outer))) != UINT64_MAX) return 116;
    if (rt_unwrap_or_self(some) != rt_value_int(9)) return 99;
    if (rt_unwrap_or_self(rt_value_int(9)) != rt_value_int(9)) return 100;
    int64_t builder = rt_string_builder_new();
    if (!builder || !rt_string_builder_push(builder, t) ||
        !rt_string_builder_push(builder, rt_string_new((const uint8_t*)"def", 3))) return 101;
    if (rt_string_builder_len(builder) != 6) return 102;
    int64_t built = rt_string_builder_finish(builder);
    if (rt_string_len(built) != 6 || memcmp(rt_string_data(built), "abcdef", 6) != 0) return 103;
    int64_t u = rt_string_new((const uint8_t*)"def", 3);
    int64_t c = rt_string_concat(t, u);
    if (rt_string_len(c) != 6 || memcmp(rt_string_data(c), "abcdef", 6) != 0) return 63;
    if (!rt_string_starts_with(c, t)) return 64;
    if (!rt_string_ends_with(c, u)) return 65;
    if (!rt_native_eq(t, rt_string_new((const uint8_t*)"abc", 3))) return 66;
    if (!rt_native_neq(t, u)) return 67;
    int64_t sliced = rt_slice(c, 1, 4, 1);
    if (rt_string_len(sliced) != 3 || memcmp(rt_string_data(sliced), "bcd", 3) != 0) return 68;
    int64_t trimmed = rt_string_trim(s);
    if (rt_string_len(trimmed) != 3 || memcmp(rt_string_data(trimmed), "123", 3) != 0) return 69;
    if (rt_string_to_int(trimmed) != 123) return 70;
    int64_t replaced = rt_string_replace(c, rt_string_new((const uint8_t*)"cd", 2), rt_string_new((const uint8_t*)"XY", 2));
    if (rt_string_len(replaced) != 6 || memcmp(rt_string_data(replaced), "abXYef", 6) != 0) return 71;
    int64_t int_text = rt_to_string(rt_value_int(42));
    if (rt_string_len(int_text) != 2 || memcmp(rt_string_data(int_text), "42", 2) != 0) return 72;
    int64_t true_text = rt_to_string(rt_value_bool(1));
    if (rt_string_len(true_text) != 4 || memcmp(rt_string_data(true_text), "true", 4) != 0) return 73;
    if (rt_stdout_write(rt_string_new(NULL, 0)) != 0) return 74;
    if (rt_stderr_write(rt_string_new(NULL, 0)) != 0) return 75;
    if (print_raw(rt_string_new(NULL, 0)) != 0) return 76;
    return 0;
}
"#,
    )
    .unwrap();
    let status = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root.join("src/runtime"))
        .arg(&probe_source)
        .arg(&archive)
        .arg("-o")
        .arg(&probe_exe)
        .status()
        .unwrap();
    assert!(status.success(), "failed to compile pure-Simple value/memory probe");
    let output = std::process::Command::new(&probe_exe).output().unwrap();
    assert!(
        output.status.success(),
        "pure-Simple value/memory probe failed: code={:?} stdout=`{}` stderr=`{}`",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Regression for `seed_test_simple_core_archive_rt_alloc_not_declared_2026-12-23`:
/// when a runtime-provider module (such as `src/runtime/simple_core/core_memory.spl`
/// on `linux_aarch64`) both defines `pub fn rt_alloc` locally and initializes a
/// function-valued or struct-valued module global, `ensure_runtime_functions_declared`
/// keeps `rt_alloc` in `func_ids` rather than `runtime_funcs`. `compile_module_init`
/// must resolve `rt_alloc` from `func_ids` instead of failing with `rt_alloc not declared`.
#[test]
fn test_module_init_resolves_locally_defined_rt_alloc_for_fn_global() {
    let temp = tempfile::tempdir().unwrap();
    let src_dir = temp.path().join("src");
    std::fs::create_dir_all(&src_dir).unwrap();
    std::fs::write(
        src_dir.join("local_alloc_provider.spl"),
        concat!(
            "struct Pair:\n",
            "    a: i64\n",
            "    b: i64\n",
            "\n",
            "pub fn rt_alloc(size: i64) -> i64:\n",
            "    size\n",
            "\n",
            "fn default_hook(kind: i64, ptr: i64, generation: i64) -> i8:\n",
            "    0\n",
            "\n",
            "var g_hook: fn(i64, i64, i64) -> i8 = default_hook\n",
            "var g_pair: Pair = Pair(a: 1, b: 2)\n",
            "\n",
            "pub fn read_pair_sum() -> i64:\n",
            "    g_pair.a + g_pair.b\n",
        ),
    )
    .unwrap();
    let archive = temp.path().join("liblocal_alloc_provider.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(NativeBuildConfig {
            emit_archive: true,
            clean: true,
            incremental: false,
            no_mangle: true,
            ..NativeBuildConfig::default()
        })
        .source_dir(src_dir)
        .build()
        .unwrap();
    assert_eq!(result.output, archive);
    assert!(archive.exists());
}

#[cfg(target_os = "linux")]
#[test]
fn test_simple_lsp_mcp_reduced_closure_avoids_broad_runtime_facades() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap().parent().unwrap().parent().unwrap();
    for relative in [
        "src/app/simple_lsp_mcp/main.spl",
        "src/app/simple_lsp_mcp/startup_log.spl",
        "src/app/simple_lsp_mcp/json_helpers.spl",
        "src/app/simple_lsp_mcp/tools.spl",
    ] {
        let source = std::fs::read_to_string(repo_root.join(relative)).unwrap();
        assert!(
            !source.contains("use std.io_runtime")
                && !source.contains("use std.log")
                && !source.contains("use std.nogc_sync_mut.io.process_ops"),
            "{relative} reintroduced a broad facade into the reduced entry closure"
        );
    }

    let boundary = std::fs::read_to_string(repo_root.join("src/app/io/minimal_runtime_ops.spl")).unwrap();
    for forbidden in [
        "rt_time_day",
        "rt_process_output",
        "rt_file_mmap_read_bytes",
        "rt_term_write",
        "rt_cpu_count",
    ] {
        assert!(
            !boundary.contains(forbidden),
            "narrow runtime boundary admitted unused symbol family member {forbidden}"
        );
    }
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn test_core_c_lane_simple_lsp_mcp_startup_initialize_reduced_source() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("simple_lsp_mcp_startup");

    let result = NativeProjectBuilder::new(repo_root.clone(), output.clone())
        .config(NativeBuildConfig {
            entry_closure: true,
            runtime_bundle: "core-c".to_string(),
            strip: true,
            incremental: false,
            ..NativeBuildConfig::default()
        })
        .source_dir(repo_root.join("src/app"))
        .source_dir(repo_root.join("src/lib"))
        .entry_file(repo_root.join("src/app/simple_lsp_mcp/main.spl"))
        .build()
        .unwrap();

    // Reduced-closure core-c simple_lsp_mcp now statically includes in-process
    // lsp_query, saml, query_visibility, code_mode, and parent_watch (~1.17 MB
    // stripped on Linux ELF, ~1.80 MB stripped on macOS Mach-O), staying an
    // order of magnitude smaller than a full native_all link while catching
    // accidental broad-runtime bloat.
    assert!(
        result.binary_size < 3_000_000,
        "startup-only simple_lsp_mcp too large: {}",
        result.binary_size
    );

    let request = "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}";
    let framed = format!("Content-Length: {}\r\n\r\n{}", request.len(), request);
    let mut child = std::process::Command::new(&output)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    {
        use std::io::Write;
        child.stdin.as_mut().unwrap().write_all(framed.as_bytes()).unwrap();
    }
    let run = child.wait_with_output().unwrap();
    assert!(
        run.status.success(),
        "simple_lsp_mcp startup exit: code={:?} stdout=`{}` stderr=`{}`",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.starts_with("Content-Length: "),
        "missing framed response: `{}`",
        stdout
    );
    assert!(
        stdout.contains("\"id\":1"),
        "missing request id in response: `{}`",
        stdout
    );
    assert!(
        stdout.contains("\"serverInfo\":{\"name\":\"simple-lsp-mcp\""),
        "missing serverInfo in response: `{}`",
        stdout
    );
}

#[test]
fn test_freestanding_weak_boot_alias_uses_strong_simple_suffix_match() {
    let temp = tempfile::tempdir().unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let boot_c = temp.path().join("boot.c");
    let simple_c = temp.path().join("simple.c");
    let boot_o = temp.path().join("boot.o");
    let simple_o = temp.path().join("simple.o");

    std::fs::write(
        &boot_c,
        r#"
        __attribute__((weak)) long spl_handle_enter_user_blocking(unsigned long a0, unsigned long a1, unsigned long a2, unsigned long a3, unsigned long a4, unsigned long a5) {
            (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; (void)a5;
            return -38;
        }
        "#,
    )
    .unwrap();
    std::fs::write(
        &simple_c,
        r#"
        long kernel__abi__syscall_shim__spl_handle_enter_user_blocking(unsigned long a0, unsigned long a1, unsigned long a2, unsigned long a3, unsigned long a4, unsigned long a5) {
            (void)a0; (void)a1; (void)a2; (void)a3; (void)a4; (void)a5;
            return 14;
        }
        "#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&boot_c)
        .arg("-o")
        .arg(&boot_o)
        .status()
        .unwrap()
        .success());
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&simple_c)
        .arg("-o")
        .arg(&simple_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let aliases = NativeProjectBuilder::freestanding_weak_boot_defsyms(&[simple_o], &[boot_o], &imports).unwrap();

    assert_eq!(
        aliases,
        vec![(
            "spl_handle_enter_user_blocking".to_string(),
            "kernel__abi__syscall_shim__spl_handle_enter_user_blocking".to_string()
        )]
    );
}

#[test]
fn test_freestanding_qualified_to_bare_alias_bridges_export_symbol() {
    // Mirror the rv64 kernel failure: a caller object references the fully
    // module-qualified `os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind`,
    // while the defining object emits the bare C-ABI symbol `rt_io_tcp_bind`
    // (because the function carries `@export`). The bridge must alias the
    // qualified reference onto the bare definition.
    let temp = tempfile::tempdir().unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let def_c = temp.path().join("def.c");
    let caller_c = temp.path().join("caller.c");
    let def_o = temp.path().join("def.o");
    let caller_o = temp.path().join("caller.o");

    // Definition object: emits the bare exported symbol only.
    std::fs::write(
        &def_c,
        r#"
        long rt_io_tcp_bind(long addr) { return addr + 1; }
        "#,
    )
    .unwrap();
    // Caller object: references the fully module-qualified name (undefined here).
    std::fs::write(
        &caller_c,
        r#"
        extern long os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind(long addr);
        long caller_use(long x) { return os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind(x); }
        "#,
    )
    .unwrap();

    for (src, obj) in [(&def_c, &def_o), (&caller_c, &caller_o)] {
        assert!(std::process::Command::new(&cc)
            .args(["-c", "-ffunction-sections", "-fdata-sections"])
            .arg(src)
            .arg("-o")
            .arg(obj)
            .status()
            .unwrap()
            .success());
    }

    let aliases = NativeProjectBuilder::freestanding_qualified_to_bare_defsyms(&[def_o, caller_o], &[]).unwrap();

    assert_eq!(
        aliases,
        vec![(
            "os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind".to_string(),
            "rt_io_tcp_bind".to_string()
        )]
    );
}

#[test]
fn test_freestanding_spl_main_is_entry_fallback() {
    let temp = tempfile::tempdir().unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    let main_c = temp.path().join("main.c");
    let main_o = temp.path().join("main.o");

    std::fs::write(
        &main_c,
        r#"
        int spl_main(void) { return 7; }
        "#,
    )
    .unwrap();

    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let mut symbol_cache = std::collections::HashMap::new();
    let entry = NativeProjectBuilder::freestanding_simple_main_entry_symbol(&[main_o], &mut symbol_cache).unwrap();

    assert_eq!(entry, Some("spl_main".to_string()));
}

/// Resolve the on-disk objects directory for a `--cache-dir`.
///
/// Contract commit 3e45ef20790 ("feat(cache): per-lane private build cache
/// scope in both engines", 2026-08-17) moved every cache entry under a
/// per-lane scope segment, so the layout is `<cache_dir>/<scope>/objects`
/// rather than `<cache_dir>/objects`. Tests must resolve the segment the same
/// way `NativeProjectBuilder::cache_dir()` does instead of hardcoding the
/// pre-3e45ef20790 path.
fn scoped_cache_objects_dir(cache_dir: &Path) -> PathBuf {
    cache_dir.join(super::cache_scope_segment()).join("objects")
}

/// A failed module must abort before cached objects can be linked into a
/// successful-looking output.
#[cfg(target_os = "linux")]
#[test]
fn test_compile_failure_does_not_link_cached_objects() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();

    std::fs::write(
        source_dir.join("cached.spl"),
        "fn cached_probe() -> i64:\n    return 101\n",
    )
    .unwrap();
    let failing = source_dir.join("failing.spl");
    std::fs::write(&failing, "fn failing_probe() -> i64:\n    return 202\n").unwrap();

    let cache_dir = temp.path().join(".simple_native_cache_fail_closed");
    let archive = temp.path().join("libfail_closed.a");
    let config = || NativeBuildConfig {
        emit_archive: true,
        incremental: true,
        parallel: false,
        no_mangle: true,
        cache_dir: Some(cache_dir.clone()),
        ..NativeBuildConfig::default()
    };

    NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(config())
        .source_dir(source_dir.clone())
        .build()
        .unwrap();
    assert!(scoped_cache_objects_dir(&cache_dir).is_dir());

    std::fs::remove_file(&archive).unwrap();
    std::fs::write(&failing, "fn failing_probe() -> i64:\n    return )\n").unwrap();

    let error = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(config())
        .source_dir(source_dir)
        .build()
        .unwrap_err();

    assert!(error.contains("native-build aborted: 1 file(s) failed to compile"));
    assert!(error.contains("failing.spl"));
    assert!(!archive.exists(), "cached objects were linked after a module failed");
}

/// Successful independent objects must survive a later module failure so a
/// bounded retry can converge instead of recompiling the whole dirty batch.
#[cfg(target_os = "linux")]
#[test]
fn test_compile_failure_preserves_completed_objects_for_retry() {
    for no_mangle in [false, true] {
        for parallel in [false, true] {
            let temp = tempfile::tempdir().unwrap();
            let source_dir = temp.path().join("src");
            fs::create_dir_all(&source_dir).unwrap();
            fs::write(source_dir.join("good.spl"), "fn good_probe() -> i64:\n    return 101\n").unwrap();
            let failing = source_dir.join("failing.spl");
            fs::write(&failing, "fn failing_probe() -> i64:\n    return )\n").unwrap();

            let cache_dir = temp.path().join("cache");
            let archive = temp.path().join("libretry.a");
            let config = || NativeBuildConfig {
                emit_archive: true,
                incremental: true,
                parallel,
                no_mangle,
                cache_dir: Some(cache_dir.clone()),
                ..NativeBuildConfig::default()
            };

            NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
                .config(config())
                .source_dir(source_dir.clone())
                .build()
                .unwrap_err();

            let completed = fs::read_dir(scoped_cache_objects_dir(&cache_dir))
                .unwrap()
                .filter_map(Result::ok)
                .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "o"))
                .count();
            assert_eq!(completed, 1, "successful object was discarded with failed batch");

            // The object cache key folds each module's cross-module interface
            // SLICE (mod.rs `InterfaceSliceIndex`): good.o depends only on the
            // rows its own source names, so whether failing.spl is fixed or
            // removed cannot touch it. What the policy promises: the preserved
            // object is reused when its own inputs are reproduced, and a
            // no-change rebuild reuses every object.
            fs::remove_file(&failing).unwrap();
            let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
                .config(config())
                .source_dir(source_dir.clone())
                .build()
                .unwrap();
            assert_eq!(
                result.cached, 1,
                "retry did not reuse the object completed before the failed batch"
            );

            fs::write(&failing, "fn failing_probe() -> i64:\n    return 202\n").unwrap();
            NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
                .config(config())
                .source_dir(source_dir.clone())
                .build()
                .unwrap();
            let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive)
                .config(config())
                .source_dir(source_dir)
                .build()
                .unwrap();
            assert_eq!(result.cached, 2, "no-change rebuild did not reuse both objects");
        }
    }
}

/// A keyed cache pathname does not make corrupt bytes trustworthy. Reject the
/// bad payload, rebuild that module, and retain the other valid cache hit.
#[cfg(target_os = "linux")]
#[test]
fn test_incremental_cache_rejects_corrupt_mangled_object() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    fs::create_dir_all(&source_dir).unwrap();
    fs::write(source_dir.join("a.spl"), "fn cache_a() -> i64:\n    return 11\n").unwrap();
    fs::write(source_dir.join("b.spl"), "fn cache_b() -> i64:\n    return 22\n").unwrap();

    let cache_dir = temp.path().join("cache");
    let archive = temp.path().join("libcache.a");
    let config = || NativeBuildConfig {
        emit_archive: true,
        incremental: true,
        parallel: false,
        no_mangle: false,
        cache_dir: Some(cache_dir.clone()),
        ..NativeBuildConfig::default()
    };
    let build = || {
        NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
            .config(config())
            .source_dir(source_dir.clone())
            .build()
            .unwrap()
    };

    let cold = build();
    assert_eq!(cold.cached, 0);
    let mut objects: Vec<_> = fs::read_dir(scoped_cache_objects_dir(&cache_dir))
        .unwrap()
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "o"))
        .collect();
    objects.sort();
    assert_eq!(objects.len(), 2);
    fs::write(&objects[0], b"not an object").unwrap();

    let retry = build();
    assert_eq!(retry.cached, 1, "valid sibling object should remain reusable");
    assert_eq!(retry.compiled, 1, "corrupt keyed object must be recompiled");

    fs::write(source_dir.join("b.spl"), "fn cache_b() -> i64:\n    return 33\n").unwrap();
    let changed = build();
    assert_eq!(changed.cached, 1, "unchanged sibling should still hit its key");
    assert_eq!(
        changed.compiled, 1,
        "changed source key must not reuse stale object bytes"
    );
}

#[test]
fn test_cache_key_separates_effective_llvm_instrumentation() {
    let base = GlobalBuildFingerprint {
        producer: 1,
        opt_level: 2,
        entry_closure: 3,
        target: 4,
        linker_script: 5,
        layout: 6,
        instrumentation: super::hash_one(&(false, false)),
    };
    let mut asan = base;
    asan.instrumentation = super::hash_one(&(true, false));
    let mut memprof = base;
    memprof.instrumentation = super::hash_one(&(false, true));
    assert_ne!(base.combined(), asan.combined());
    assert_ne!(base.combined(), memprof.combined());
    assert_ne!(asan.combined(), memprof.combined());
    assert_eq!(asan.changed_reason(&base), Some("codegen instrumentation changed"));
}

#[test]
fn test_cache_persist_failure_is_best_effort() {
    let temp = tempfile::tempdir().unwrap();
    let missing_parent = temp.path().join("missing").join("object.o");
    assert!(!super::compiler::persist_compiled_object_best_effort(
        &missing_parent,
        b"object bytes",
        Path::new("probe.spl"),
    ));
}

#[test]
fn test_cache_rejects_relocatable_object_for_wrong_architecture() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("wrong-arch.o");
    let (expected, format) = super::expected_cached_object_identity();
    let wrong = if expected == object::Architecture::Aarch64 {
        object::Architecture::X86_64
    } else {
        object::Architecture::Aarch64
    };
    let object = object::write::Object::new(format, wrong, object::Endianness::Little);
    fs::write(&path, object.write().unwrap()).unwrap();
    assert!(super::read_usable_cached_object(&path).is_none());
}

#[test]
fn test_cache_invalid_read_never_unlinks_concurrent_publication_path() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("shared.o");
    fs::write(&path, b"invalid").unwrap();
    assert!(super::read_usable_cached_object(&path).is_none());
    assert!(
        path.exists(),
        "reader must not unlink a path another builder can publish"
    );
}

#[test]
fn test_cache_admits_entry_and_excludes_inline_asm_objects() {
    assert!(super::object_cache_eligible("fn main():\n    return 0\n"));
    assert!(!super::object_cache_eligible("asm { nop }\n"));
    assert!(super::object_cache_eligible("fn helper():\n    return 0\n"));
}

/// Regression test for a suspected cache hit/miss mix bug (issue #64): when an
/// incremental native-project build has some modules served from the object
/// cache and others freshly compiled (because only one module's source
/// changed between builds), every module's object must still make it into
/// the final link set. Builds a 2-module project twice with the same cache
/// dir, touching only `module_b.spl` between builds (forcing `module_a.spl`
/// to be a cache hit on the second build and `module_b.spl` a cache miss),
/// then asserts both modules' symbols are present in the linked archive.
#[cfg(target_os = "linux")]
#[test]
fn test_incremental_cache_hit_miss_mix_preserves_all_link_inputs() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();

    let module_a = source_dir.join("module_a.spl");
    std::fs::write(
        &module_a,
        r#"
fn cache_mix_probe_a() -> i64:
    return 101
"#,
    )
    .unwrap();

    let module_b = source_dir.join("module_b.spl");
    std::fs::write(
        &module_b,
        r#"
fn cache_mix_probe_b() -> i64:
    return 202
"#,
    )
    .unwrap();

    let cache_dir = temp.path().join(".simple_native_cache");
    let archive = temp.path().join("libcache_mix.a");

    let make_config = || NativeBuildConfig {
        emit_archive: true,
        incremental: true,
        clean: false,
        no_mangle: true,
        cache_dir: Some(cache_dir.clone()),
        ..NativeBuildConfig::default()
    };

    // Build 1: both modules are cache misses (cache dir is fresh).
    let result1 = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(make_config())
        .source_dir(source_dir.clone())
        .build()
        .unwrap();
    assert_eq!(result1.output, archive);
    assert!(archive.exists(), "build 1 did not produce an archive");

    fn archive_symbols(archive: &Path) -> String {
        let symbols = std::process::Command::new("nm")
            .arg("-g")
            .arg("--defined-only")
            .arg(archive)
            .output()
            .unwrap();
        assert!(symbols.status.success(), "nm failed on {}", archive.display());
        String::from_utf8_lossy(&symbols.stdout).to_string()
    }

    let stdout1 = archive_symbols(&archive);
    assert!(
        stdout1.contains("cache_mix_probe_a"),
        "build 1 missing probe_a:\n{}",
        stdout1
    );
    assert!(
        stdout1.contains("cache_mix_probe_b"),
        "build 1 missing probe_b:\n{}",
        stdout1
    );

    // Touch only module_b so build 2 sees module_a as a cache HIT and
    // module_b as a cache MISS -- the hit/miss mix this test targets.
    std::fs::write(
        &module_b,
        r#"
fn cache_mix_probe_b() -> i64:
    return 303
"#,
    )
    .unwrap();

    // Build 2: reuse the same cache dir and output path.
    let result2 = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(make_config())
        .source_dir(source_dir.clone())
        .build()
        .unwrap();
    assert_eq!(result2.output, archive);
    assert!(archive.exists(), "build 2 did not produce an archive");

    let stdout2 = archive_symbols(&archive);
    assert!(
        stdout2.contains("cache_mix_probe_a"),
        "build 2 (cache-hit/miss mix) dropped module_a's symbol -- link inputs lost:\n{}",
        stdout2
    );
    assert!(
        stdout2.contains("cache_mix_probe_b"),
        "build 2 (cache-hit/miss mix) dropped module_b's symbol -- link inputs lost:\n{}",
        stdout2
    );
}

/// Widened matrix for issue #64: 6 modules (so rayon's parallel compile path
/// is exercised, not just the trivial single-file case) with 3 touched and 3
/// untouched between builds -- a heavier hit/miss mix than the 2-module case
/// above. Also asserts an exact count of defined probe symbols so a dropped
/// (not just corrupted) object would be caught even if remaining symbols
/// happen to overlap.
#[cfg(target_os = "linux")]
#[test]
fn test_incremental_cache_hit_miss_mix_parallel_wide_matrix() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();

    const N: usize = 6;
    for i in 0..N {
        std::fs::write(
            source_dir.join(format!("wide_mod_{i}.spl")),
            format!("fn wide_cache_mix_probe_{i}() -> i64:\n    return {i}\n"),
        )
        .unwrap();
    }

    let cache_dir = temp.path().join(".simple_native_cache_wide");
    let archive = temp.path().join("libwide_cache_mix.a");

    let make_config = || NativeBuildConfig {
        emit_archive: true,
        incremental: true,
        clean: false,
        no_mangle: true,
        parallel: true,
        cache_dir: Some(cache_dir.clone()),
        ..NativeBuildConfig::default()
    };

    NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(make_config())
        .source_dir(source_dir.clone())
        .build()
        .unwrap();

    // Touch half the modules (alternating) so build 2 mixes cache hits and
    // misses across many files under the parallel compile path.
    for i in 0..N {
        if i % 2 == 0 {
            std::fs::write(
                source_dir.join(format!("wide_mod_{i}.spl")),
                format!("fn wide_cache_mix_probe_{i}() -> i64:\n    return {}\n", i + 1000),
            )
            .unwrap();
        }
    }

    NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .config(make_config())
        .source_dir(source_dir.clone())
        .build()
        .unwrap();

    let symbols = std::process::Command::new("nm")
        .arg("-g")
        .arg("--defined-only")
        .arg(&archive)
        .output()
        .unwrap();
    assert!(symbols.status.success(), "nm failed on {}", archive.display());
    let stdout = String::from_utf8_lossy(&symbols.stdout).to_string();

    for i in 0..N {
        let sym = format!("wide_cache_mix_probe_{i}");
        assert!(
            stdout.contains(&sym),
            "build 2 (wide hit/miss mix, parallel) dropped {}:\n{}",
            sym,
            stdout
        );
    }
    let found_count = (0..N)
        .filter(|i| stdout.contains(&format!("wide_cache_mix_probe_{i}")))
        .count();
    assert_eq!(
        found_count, N,
        "expected all {} probe symbols present, found {}",
        N, found_count
    );
}

/// Syntax coverage for the test-only leading-cfg recognizer. Production
/// discovery does not treat this as a whole-file gate because `@cfg` owns one
/// declaration. Covers the documented alias groups
/// (mirroring parser_preprocessor.spl's `_pp_cfg_condition_matches`),
/// `not(...)` negation, and the "leave ungated" cases (no leading @cfg,
/// non-arch condition name, `"key", "value"` pairs) that must NOT be
/// filtered by this discovery-time gate.
#[test]
fn test_file_arch_cfg_gate_recognizes_arch_aliases_and_negation() {
    use super::discovery::file_arch_cfg_gate;
    use simple_common::target::TargetArch;

    // Bare arch aliases: included only for the matching target.
    assert_eq!(
        file_arch_cfg_gate("@cfg(x86_64)\nfn f(): pass\n", TargetArch::X86_64),
        Some(true)
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(x86_64)\nfn f(): pass\n", TargetArch::Riscv64),
        Some(false)
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(riscv64)\nfn f(): pass\n", TargetArch::X86_64),
        Some(false)
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(riscv64)\nfn f(): pass\n", TargetArch::Riscv64),
        Some(true)
    );

    // Alias groups from parser_preprocessor.spl.
    assert_eq!(file_arch_cfg_gate("@cfg(amd64)\n", TargetArch::X86_64), Some(true));
    assert_eq!(file_arch_cfg_gate("@cfg(arm64)\n", TargetArch::Aarch64), Some(true));
    assert_eq!(file_arch_cfg_gate("@cfg(aarch64)\n", TargetArch::Aarch64), Some(true));
    assert_eq!(file_arch_cfg_gate("@cfg(armv7)\n", TargetArch::Arm), Some(true));

    // Negation.
    assert_eq!(
        file_arch_cfg_gate("@cfg(not(riscv64))\nfn f(): pass\n", TargetArch::X86_64),
        Some(true)
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(not(riscv64))\nfn f(): pass\n", TargetArch::Riscv64),
        Some(false)
    );

    // Leading blank lines and comments before the gate are skipped.
    assert_eq!(
        file_arch_cfg_gate("\n# a comment\n\n@cfg(x86_64)\nfn f(): pass\n", TargetArch::X86_64),
        Some(true)
    );

    // Ungated / non-arch conditions must return None (never filtered out).
    assert_eq!(file_arch_cfg_gate("fn f(): pass\n", TargetArch::X86_64), None);
    assert_eq!(
        file_arch_cfg_gate("@cfg(test)\nfn f(): pass\n", TargetArch::X86_64),
        None
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(baremetal)\nfn f(): pass\n", TargetArch::X86_64),
        None
    );
    assert_eq!(
        file_arch_cfg_gate("@cfg(\"target_arch\", \"arm\")\nfn f(): pass\n", TargetArch::X86_64),
        None
    );
}

/// Regression for `x64_freestanding_cfg_multivariant_misdispatch`: six
/// same-named `@cfg(<arch>)` function variants in one compilation unit must
/// collapse to exactly the target's own variant. Before the fix, all six
/// survived and `declare_functions` (codegen/shared.rs) kept whichever was
/// declared FIRST -- source-order, not target-aware -- so a target whose
/// variant was not written first was mis-dispatched. `strip_inactive_cfg_arch_fns`
/// drops the wrong-arch variants so only the target's body remains, and the
/// non-`@cfg` wrapper is always kept.
#[test]
fn test_strip_inactive_cfg_arch_fns_keeps_only_target_variant() {
    use super::discovery::strip_inactive_cfg_arch_fns;
    use simple_common::target::TargetArch;
    use simple_parser::ast::Node;

    // riscv64 is written FIRST, x86_64 LAST -- so a source-order pick would
    // choose the wrong variant for an x86_64 target.
    let src = "\
@cfg(riscv64)\nfn h(): pass\n\
@cfg(riscv32)\nfn h(): pass\n\
@cfg(arm64)\nfn h(): pass\n\
@cfg(arm32)\nfn h(): pass\n\
@cfg(x86)\nfn h(): pass\n\
@cfg(x86_64)\nfn h(): pass\n\
fn wrapper(): h()\n";

    let surviving_cfg_arch = |arch: TargetArch| -> String {
        let mut parser = simple_parser::Parser::new(src);
        let mut module = parser.parse().expect("parse");
        strip_inactive_cfg_arch_fns(&mut module, arch);
        let hs: Vec<&simple_parser::ast::FunctionDef> = module
            .items
            .iter()
            .filter_map(|it| match it {
                Node::Function(f) if f.name == "h" => Some(f),
                _ => None,
            })
            .collect();
        // Exactly one `h` variant survives for the target.
        assert_eq!(hs.len(), 1, "expected one surviving `h` for {arch:?}");
        // The wrapper (no `@cfg`) is always kept.
        assert!(
            module
                .items
                .iter()
                .any(|it| matches!(it, Node::Function(f) if f.name == "wrapper")),
            "wrapper must survive for {arch:?}"
        );
        let cfg_attr = hs[0]
            .attributes
            .iter()
            .find(|a| a.name == "cfg")
            .and_then(|a| a.args.as_ref())
            .and_then(|v| v.first())
            .expect("surviving variant keeps its @cfg");
        format!("{cfg_attr:?}")
    };

    assert!(
        surviving_cfg_arch(TargetArch::X86_64).contains("x86_64"),
        "x86_64 target must keep the x86_64 variant"
    );
    assert!(
        surviving_cfg_arch(TargetArch::Riscv64).contains("riscv64"),
        "riscv64 target must keep the riscv64 variant"
    );
    assert!(
        surviving_cfg_arch(TargetArch::Aarch64).contains("arm64"),
        "aarch64 target must keep the arm64 variant"
    );
}

/// Run-path regression (same bug, `bin/simple run` side): the interpreter
/// executes on the HOST, so after the host-arch strip an entry module with a
/// wrong-arch-first variant ordering must keep only the host's variant, and a
/// module whose every variant is wrong-arch must strip them ALL (the call
/// site then errors instead of silently running a wrong body).
#[test]
fn test_strip_inactive_cfg_arch_fns_for_host_run_path_semantics() {
    use crate::pipeline::cfg_strip::{strip_inactive_cfg_arch_fns_for_host, stripped_fn_hint};
    use simple_common::target::TargetArch;
    use simple_parser::ast::Node;

    let host = TargetArch::host().name();
    let (wrong_a, wrong_b) = if host == "riscv64" {
        ("x86_64", "arm64")
    } else {
        ("riscv64", "riscv32")
    };

    // Wrong-arch variant FIRST, host variant second (declaration-order trap).
    let src = format!("@cfg({wrong_a})\nfn f(): pass\n@cfg({host})\nfn f(): pass\nfn main(): f()\n");
    let mut parser = simple_parser::Parser::new(&src);
    let mut module = parser.parse().expect("parse");
    strip_inactive_cfg_arch_fns_for_host(&mut module);
    let fs: Vec<_> = module
        .items
        .iter()
        .filter_map(|it| match it {
            Node::Function(f) if f.name == "f" => Some(f),
            _ => None,
        })
        .collect();
    assert_eq!(fs.len(), 1, "host strip must keep exactly the host variant");
    assert!(
        format!("{:?}", fs[0].attributes).contains(host),
        "surviving variant must be the host's"
    );

    // NEITHER variant matches the host: both must be stripped (0 survivors),
    // and the stripped-name registry must produce a call-site hint.
    let src = format!("@cfg({wrong_a})\nfn g(): pass\n@cfg({wrong_b})\nfn g(): pass\nfn main(): g()\n");
    let mut parser = simple_parser::Parser::new(&src);
    let mut module = parser.parse().expect("parse");
    strip_inactive_cfg_arch_fns_for_host(&mut module);
    assert!(
        !module
            .items
            .iter()
            .any(|it| matches!(it, Node::Function(f) if f.name == "g")),
        "no wrong-arch variant may survive the host strip"
    );
    let hint = stripped_fn_hint("g").expect("stripped fn must be recorded for the error path");
    assert!(hint.contains("no active @cfg variant"), "hint: {hint}");
    assert!(stripped_fn_hint("never_defined").is_none());
}

/// Full-scan discovery must retain files for per-declaration cfg filtering.
/// A leading inactive declaration is not a whole-file gate.
#[test]
fn test_discover_files_full_scan_keeps_declaration_cfg_files() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("project");
    let src_dir = project_root.join("src");
    std::fs::create_dir_all(&src_dir).unwrap();

    std::fs::write(
        src_dir.join("only_x86_64.spl"),
        "@cfg(x86_64)\nfn x86_64_only_probe(): pass\n",
    )
    .unwrap();
    std::fs::write(
        src_dir.join("only_riscv64.spl"),
        "@cfg(riscv64)\nfn riscv64_only_probe(): pass\n",
    )
    .unwrap();
    std::fs::write(src_dir.join("arch_neutral.spl"), "fn neutral_probe(): pass\n").unwrap();
    std::fs::write(
        src_dir.join("mixed.spl"),
        "@cfg(riscv64)\nval ARCH_VALUE = 1\nfn must_still_be_discovered(): pass\n",
    )
    .unwrap();

    let builder = NativeProjectBuilder::new(project_root.clone(), project_root.join("bin/tool")).source_dir(src_dir);

    let files = builder.discover_files().unwrap();
    let names: Vec<String> = files
        .iter()
        .map(|p| p.file_name().unwrap().to_string_lossy().to_string())
        .collect();

    assert!(
        names.contains(&"only_x86_64.spl".to_string()),
        "cfg-decorated declarations are filtered after discovery: {:?}",
        names
    );
    assert!(
        names.contains(&"arch_neutral.spl".to_string()),
        "expected ungated file to always be discovered: {:?}",
        names
    );
    assert!(
        names.contains(&"only_riscv64.spl".to_string()),
        "a declaration cfg must not become a whole-file gate: {:?}",
        names
    );
    assert!(
        names.contains(&"mixed.spl".to_string()),
        "mixed file missing: {:?}",
        names
    );
}

// ---------------------------------------------------------------------------
// Safe-incremental object reuse (SIMPLE_NATIVE_INCREMENTAL=1) — INCR-BUILD lane
// ---------------------------------------------------------------------------

/// `build_import_map` feeds `global_method_param_defaults`: a method default
/// naming a scalar-literal `const` of its own file must arrive as the literal
/// (bug seed_imported_method_const_default_rejected_2026-12-07), and one
/// naming a const the file merely imports must stay the bare name (rejected).
#[test]
fn native_import_map_method_const_default_is_callee_literal() {
    use simple_parser::ast::Expr;
    let dir = crate::test_helpers::create_test_project();
    let root = dir.path().join("src");
    let files = vec![
        (root.join("consts.spl"), "const FAR_BPS: i64 = 900\n".to_string()),
        (
            root.join("owner.spl"),
            "use consts.{FAR_BPS}\nconst DEFAULT_BPS: i64 = 500\n\nclass Tracker:\n    total: i64\n\n    me finish(now_us: i64 = -1, max_bps: i64 = DEFAULT_BPS) -> i64:\n        self.total + now_us + max_bps\n\n    static fn make(total: i64 = DEFAULT_BPS) -> i64:\n        total\n\n    fn far(x: i64 = FAR_BPS) -> i64:\n        x\n".to_string(),
        ),
    ];
    for (path, source) in &files {
        std::fs::write(path, source).unwrap();
    }
    let imports = super::imports::build_import_map(&files, std::slice::from_ref(&root), &root);
    let finish = imports.method_param_defaults.get("Tracker.finish").expect("finish defaults");
    assert_eq!(finish.len(), 2, "{finish:?}");
    let minus_one = match &finish[0] {
        Some(Expr::Integer(v)) => *v == -1,
        Some(Expr::Unary { operand, .. }) => matches!(operand.as_ref(), Expr::Integer(1)),
        _ => false,
    };
    assert!(minus_one, "{:?}", finish[0]);
    assert_eq!(finish[1], Some(Expr::Integer(500)));
    let make = imports.method_param_defaults.get("Tracker.make").expect("static defaults");
    assert_eq!(make.as_slice(), [Some(Expr::Integer(500))]);
    let far = imports.method_param_defaults.get("Tracker.far").expect("far defaults");
    assert_eq!(far.as_slice(), [Some(Expr::Identifier("FAR_BPS".to_string()))]);
}

#[test]
fn native_extension_method_defaults_reach_separate_caller() {
    use crate::hir::{HirExprKind, HirStmt, Lowerer};
    use crate::module_resolver::ModuleResolver;
    use simple_parser::Parser;
    let dir = crate::test_helpers::create_test_project();
    let root = dir.path().join("src");
    let files = vec![
        (root.join("owner.spl"), "class Table:\n    var n: i64\n".to_string()),
        (root.join("extension.spl"), "use owner.{Table}\nimpl Table:\n    fn probe(tag: text? = nil) -> bool:\n        tag == nil\n".to_string()),
        (root.join("caller.spl"), "use owner.{Table}\nfn omitted() -> bool:\n    Table(n: 1).probe()\nfn explicit() -> bool:\n    Table(n: 1).probe(\"given\")\n".to_string()),
    ];
    for (path, source) in &files {
        std::fs::write(path, source).unwrap();
    }
    let imports = super::imports::build_import_map(&files, std::slice::from_ref(&root), &root);
    let defaults = imports.method_param_defaults.get("Table.probe").expect("extension contract");
    assert!(matches!(defaults.as_slice(), [Some(simple_parser::ast::Expr::Nil)]));
    let ast = Parser::new(&files[2].1).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
    let mut lowerer = Lowerer::with_module_resolver(resolver, files[2].0.clone());
    lowerer.set_global_fn_return_types(std::sync::Arc::new(imports.fn_return_types));
    lowerer.set_global_method_param_defaults(std::sync::Arc::new(imports.method_param_defaults));
    let hir = lowerer.lower_module(&ast).unwrap();
    for (name, is_nil) in [("omitted", true), ("explicit", false)] {
        let function = hir.functions.iter().find(|f| f.name == name).unwrap();
        let expr = function.body.iter().find_map(|stmt| match stmt {
            HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr),
            _ => None,
        }).unwrap();
        let HirExprKind::MethodCall { args, .. } = &expr.kind else { panic!("{expr:?}") };
        assert_eq!(args.len(), 1, "{name}: {args:?}");
        if is_nil {
            assert!(matches!(args[0].kind, HirExprKind::Nil));
        } else {
            assert!(matches!(&args[0].kind, HirExprKind::String(s) if s == "given"));
        }
    }
}

#[test]
fn native_method_defaults_do_not_cross_ambiguous_owners() {
    let root = std::path::PathBuf::from("/tmp/native-default-owners/src");
    let files = vec![
        (root.join("one.spl"), "class Same:\n    var n: i64\n    fn probe(flag: bool = true) -> bool:\n        flag\n".to_string()),
        (root.join("two.spl"), "class Same:\n    var n: i64\n    fn probe(flag: bool = false) -> bool:\n        flag\n".to_string()),
    ];
    let imports = super::imports::build_import_map(&files, std::slice::from_ref(&root), &root);
    assert!(!imports.method_param_defaults.contains_key("Same.probe"));
}

#[test]
fn native_method_default_change_invalidates_caller_cache() {
    let mut imports = empty_import_map_result();
    imports.method_param_defaults.insert("Owner.probe".to_string(), vec![Some(simple_parser::ast::Expr::Bool(false))]);
    let before = super::cross_module_layout_fingerprint(&imports);
    imports.method_param_defaults.insert("Owner.probe".to_string(), vec![Some(simple_parser::ast::Expr::Bool(true))]);
    let after = super::cross_module_layout_fingerprint(&imports);
    assert_ne!(before, after);
}

/// Build an all-empty `ImportMapResult` for fingerprint unit tests.
fn empty_import_map_result() -> imports::ImportMapResult {
    imports::ImportMapResult {
        inherited_default_symbols: std::collections::HashSet::new(),
        map: std::collections::HashMap::new(),
        ambiguous: std::collections::HashSet::new(),
        runtime_shadow_exports: std::collections::HashSet::new(),
        all_mangled: std::collections::HashMap::new(),
        re_exports: std::collections::HashMap::new(),
        trait_impls: std::collections::HashMap::new(),
        trait_method_names: std::collections::HashSet::new(),
        vtable_type_owners: std::collections::HashSet::new(),
        vtable_symbols: std::collections::HashMap::new(),
        vtable_trait_redirects: std::collections::BTreeMap::new(),
        struct_defs: std::collections::HashMap::new(),
        unique_struct_owners: std::collections::HashMap::new(),
        struct_module_owners: std::collections::HashMap::new(),
        duplicate_struct_defs: std::collections::HashMap::new(),
        struct_field_defaults: std::collections::HashMap::new(),
        enum_defs: std::collections::HashMap::new(),
        duplicate_enum_names: std::collections::HashSet::new(),
        enum_runtime_names: std::collections::HashMap::new(),
        enum_runtime_collision: None,
        data_exports: std::collections::HashSet::new(),
        global_data_symbols: std::collections::HashSet::new(),
        data_literals: std::collections::HashMap::new(),
        free_fn_symbols: std::collections::HashSet::new(),
        public_fn_symbols: std::collections::HashSet::new(),
        fn_arities: std::collections::HashMap::new(),
        fn_return_types: std::collections::HashMap::new(),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::collections::HashMap::new(),
        interface_param_defaults: std::collections::HashMap::new(),
        interface_decls: Vec::new(),
    }
}

/// The cross-module layout fingerprint must (a) be stable for identical inputs
/// regardless of map iteration order, and (b) change when any cross-module
/// signature/layout input changes. This is the invalidation core that stops a
/// stale wrong-binary reuse under entry-closure.
#[test]
fn test_cross_module_layout_fingerprint_sensitivity_and_stability() {
    // Two independently-built identical maps -> identical fingerprint (the fold
    // is order-independent, so nondeterministic HashMap order cannot bust it).
    let mut a = empty_import_map_result();
    a.fn_arities.insert("alpha".to_string(), 2);
    a.fn_arities.insert("beta".to_string(), 0);
    a.data_exports.insert("SOME_CONST".to_string());
    a.vtable_type_owners.insert("provider__Owned".to_string());
    a.vtable_symbols.insert(
        "provider__Owned".to_string(),
        "__vtable__provider__Owned__for__Marker".to_string(),
    );

    let mut b = empty_import_map_result();
    // Insert in a different order.
    b.data_exports.insert("SOME_CONST".to_string());
    b.vtable_type_owners.insert("provider__Owned".to_string());
    b.vtable_symbols.insert(
        "provider__Owned".to_string(),
        "__vtable__provider__Owned__for__Marker".to_string(),
    );
    b.fn_arities.insert("beta".to_string(), 0);
    b.fn_arities.insert("alpha".to_string(), 2);

    assert_eq!(
        cross_module_layout_fingerprint(&a),
        cross_module_layout_fingerprint(&b),
        "identical cross-module inputs must fingerprint identically regardless of insertion order"
    );

    // Changing a signature must change the fingerprint (else a dependent module
    // could stale-reuse an object built against the old signature).
    let mut c = a;
    c.fn_arities.insert("alpha".to_string(), 3);
    assert_ne!(
        cross_module_layout_fingerprint(&b),
        cross_module_layout_fingerprint(&c),
        "an arity change must change the cross-module layout fingerprint"
    );

    let before_header_change = cross_module_layout_fingerprint(&c);
    c.vtable_type_owners.insert("provider__OtherOwned".to_string());
    assert_ne!(
        before_header_change,
        cross_module_layout_fingerprint(&c),
        "a native object-header layout change must change the cross-module fingerprint"
    );
    let before_symbol_change = cross_module_layout_fingerprint(&c);
    c.vtable_symbols.insert(
        "provider__Owned".to_string(),
        "__vtable__provider__Owned__for__OtherMarker".to_string(),
    );
    assert_ne!(
        before_symbol_change,
        cross_module_layout_fingerprint(&c),
        "an externally linked vtable symbol change must invalidate dependent objects"
    );
}

/// The per-build manifest round-trips and names the changed component so a full
/// rebuild is reported with a concrete reason, not a mystery.
#[test]
fn test_global_build_fingerprint_manifest_roundtrip_and_reason() {
    let base = GlobalBuildFingerprint {
        producer: 0xAAAA_AAAA_AAAA_AAAA,
        opt_level: 0x1111_1111_1111_1111,
        entry_closure: 0x2222_2222_2222_2222,
        target: 0x3333_3333_3333_3333,
        linker_script: 0x4444_4444_4444_4444,
        layout: 0x5555_5555_5555_5555,
        instrumentation: 0x6666_6666_6666_6666,
    };
    let line = base.to_manifest_line();
    let parsed = GlobalBuildFingerprint::from_manifest_line(&line).expect("manifest line must parse");
    assert_eq!(parsed, base, "manifest round-trip must preserve all components");
    assert_eq!(
        base.changed_reason(&parsed),
        None,
        "identical fingerprints report no change"
    );

    let mut producer_changed = base;
    producer_changed.producer = 0xBBBB_BBBB_BBBB_BBBB;
    assert_eq!(
        producer_changed.changed_reason(&base),
        Some("compiler producer changed")
    );

    // `layout` is recorded for diagnostics but is neither a full-rebuild reason
    // nor part of the object key: interface changes are keyed per module
    // (`InterfaceSliceIndex`), so a layout-only difference must not claim a
    // full rebuild and must not perturb `combined()`.
    let mut layout_changed = base;
    layout_changed.layout = 0x9999_9999_9999_9999;
    assert_eq!(layout_changed.changed_reason(&base), None);
    assert_eq!(layout_changed.combined(), base.combined());

    let mut ls_changed = base;
    ls_changed.linker_script = 0xABCD_ABCD_ABCD_ABCD;
    assert_eq!(ls_changed.changed_reason(&base), Some("linker script changed"));
}

/// STALENESS REGRESSION GUARD (the critical test): with the safe-incremental
/// path on, a leaf body change reuses untouched modules (incrementality works),
/// but a CROSS-MODULE struct-layout change in module A rebuilds module B —
/// whose object bytes depend on A's field offsets via
/// `populate_global_struct_defs` — so B is never stale-reused.
/// (Granularity beyond two modules is pinned in `object_cache_slice_tests`.)
///
/// Red/green: with the legacy content-only key (`incremental_hardening=false`)
/// the struct-change build would leave module B cached (`cached >= 1`) and ship a
/// stale wrong binary. The hardened key drives `cached == 0`. Verified manually
/// that flipping the flag off makes the final assertion fail.
#[cfg(target_os = "linux")]
#[test]
fn test_incremental_hardening_invalidates_on_cross_module_struct_change() {
    let temp = tempfile::tempdir().unwrap();
    let source_dir = temp.path().join("src");
    std::fs::create_dir_all(&source_dir).unwrap();

    let module_a = source_dir.join("layout_a.spl");
    let module_b = source_dir.join("reader_b.spl");
    // Module A owns the shared struct; module B reads a field of it, so B's
    // codegen depends on A's field offsets (cross-module layout dependency).
    let write_a = |extra: bool| {
        let fields = if extra {
            "    pad: i64\n    extra: i64\n    tag: i64\n"
        } else {
            "    pad: i64\n    tag: i64\n"
        };
        std::fs::write(
            &module_a,
            format!("struct SharedLayout:\n{fields}\nfn shared_layout_origin() -> i64:\n    return 111\n"),
        )
        .unwrap();
    };
    write_a(false);
    std::fs::write(
        &module_b,
        "fn shared_layout_reader(p: SharedLayout) -> i64:\n    return p.tag\n",
    )
    .unwrap();

    let cache_dir = temp.path().join(".native_cache_incr");
    let archive = temp.path().join("libincr_probe.a");
    let make_config = || NativeBuildConfig {
        emit_archive: true,
        incremental: true,
        incremental_hardening: true,
        clean: false,
        no_mangle: false,
        cache_dir: Some(cache_dir.clone()),
        ..NativeBuildConfig::default()
    };
    let build = || {
        NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
            .config(make_config())
            .source_dir(source_dir.clone())
            .build()
            .expect("native build failed")
    };

    // Build 1: cold cache -> both modules compile fresh.
    let r1 = build();
    assert_eq!(r1.cached, 0, "cold build must not report cache hits");
    assert!(
        r1.compiled >= 2,
        "cold build must compile both modules, got {}",
        r1.compiled
    );

    // Build 2: leaf body-only change in A (constant), B untouched. B stays cached
    // -> incrementality is real (not a full rebuild on every edit).
    std::fs::write(
        &module_a,
        "struct SharedLayout:\n    pad: i64\n    tag: i64\n\nfn shared_layout_origin() -> i64:\n    return 222\n",
    )
    .unwrap();
    let r2 = build();
    assert!(
        r2.cached >= 1,
        "a leaf body change must still reuse the untouched module (incrementality lost): cached={}",
        r2.cached
    );

    // Build 3: CROSS-MODULE struct-layout change in A (insert a field before
    // `tag`, shifting B's read offset). B's interface slice covers
    // `SharedLayout` and the field name `tag`, so B is rebuilt -- never a stale
    // reuse. With only A and B in the closure that is a full miss. This is the
    // assertion the legacy content-only key fails.
    write_a(true);
    let r3 = build();
    assert_eq!(
        r3.cached, 0,
        "a cross-module struct-layout change must rebuild the dependent (no stale reuse); got cached={}",
        r3.cached
    );
}

/// The linker lane must FAIL CLOSED on an undefined runtime symbol.
///
/// Incident 2026-08-21: `rt_unwrap_or_trap` was emitted by codegen, defined by
/// nothing in the link, and silently tolerated -- leaving a NULL GOT slot that
/// SEGV'd every self-hosted stage binary on a three-line hello world while
/// `--version` answered cleanly. The fixture object below reproduces exactly
/// that shape: a `.o` that CALLS `rt_fixture_missing` with no provider anywhere.
#[test]
fn test_linker_fails_closed_on_undefined_runtime_symbol() {
    // Shared with test_bootstrap_stub_mode_*: that test sets
    // SIMPLE_STUB_MISSING_RT=1 process-wide, which is exactly the bypass this
    // check honours. Without the lock the two race and this one sees the
    // bypass.
    let _guard = no_stub_fallback_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let prev_stub = std::env::var("SIMPLE_STUB_MISSING_RT").ok();
    let prev_boot = std::env::var("SIMPLE_BOOTSTRAP").ok();
    std::env::remove_var("SIMPLE_STUB_MISSING_RT");
    std::env::remove_var("SIMPLE_BOOTSTRAP");

    let cc = super::tools::find_c_compiler();
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("fixture.c");
    std::fs::write(
        &src,
        "long rt_fixture_missing(long x);\nlong fixture_entry(long x) { return rt_fixture_missing(x); }\n",
    )
    .unwrap();
    let obj = temp.path().join("fixture.o");
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&src)
        .arg("-o")
        .arg(&obj)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let result = super::stubs::generate_stub_object(temp.path(), &[], &obj, &[], &imports);
    if let Some(v) = prev_stub {
        std::env::set_var("SIMPLE_STUB_MISSING_RT", v);
    }
    if let Some(v) = prev_boot {
        std::env::set_var("SIMPLE_BOOTSTRAP", v);
    }
    // On a platform whose final link rejects undefined symbols (windows-gnu:
    // `tolerates_unresolved_symbols() == false`) the preflight verdict is
    // deliberately deferred to that authoritative link (stubs.rs, WA-s2n7,
    // 2026-11-08, doc/08_tracking/bug/stage2_windows_gnu_112_undefined_rt_symbols_2026-11-08.md),
    // so there is nothing for this preflight to reject there.
    let target = super::effective_target();
    if !simple_common::platform::link_config::PlatformLinkConfig::for_target(&target).tolerates_unresolved_symbols() {
        assert!(
            result.is_ok(),
            "strict-final-link platforms defer the undefined-rt_* verdict to the linker; got: {result:?}"
        );
        return;
    }
    let err = result.expect_err("undefined rt_* symbol must be a hard link error, not a silent stub");
    assert!(
        err.contains("rt_fixture_missing"),
        "the verdict must NAME the symbol; got: {err}"
    );
    assert!(
        err.contains("SIMPLE_ALLOW_UNRESOLVED_RUNTIME"),
        "the verdict must state the escape hatch; got: {err}"
    );
}

#[cfg(not(target_os = "windows"))]
#[test]
fn test_generate_stub_object_rejects_undefined_user_symbol_not_in_imports() {
    let _guard = no_stub_fallback_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let cc = std::env::var("CC").unwrap_or_else(|_| "cc".to_string());
    if std::process::Command::new(&cc).arg("--version").output().is_err() {
        return;
    }

    let temp = tempfile::tempdir().unwrap();
    let main_c = temp.path().join("missing_name.c");
    let main_o = temp.path().join("missing_name.o");
    std::fs::write(
        &main_c,
        r#"
extern long _sffi_env_get(void);
extern long missing_answer(long x);
int main(void) {
    return (int)(_sffi_env_get() + missing_answer(5));
}
"#,
    )
    .unwrap();
    assert!(std::process::Command::new(&cc)
        .args(["-c", "-ffunction-sections", "-fdata-sections"])
        .arg(&main_c)
        .arg("-o")
        .arg(&main_o)
        .status()
        .unwrap()
        .success());

    let imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        import_map: std::sync::Arc::new(std::collections::HashMap::new()),
        ambiguous_names: std::sync::Arc::new(std::collections::HashSet::new()),
        runtime_shadow_exports: Default::default(),
        all_mangled: std::sync::Arc::new(std::collections::HashMap::new()),
        re_exports: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_impls: std::sync::Arc::new(std::collections::HashMap::new()),
        trait_method_names: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_type_owners: std::sync::Arc::new(std::collections::HashSet::new()),
        vtable_symbols: std::sync::Arc::new(std::collections::HashMap::new()),
        vtable_trait_redirects: std::sync::Arc::new(std::collections::BTreeMap::new()),
        struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        unique_struct_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_module_owners: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_struct_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        enum_defs: std::sync::Arc::new(std::collections::HashMap::new()),
        duplicate_enum_names: std::sync::Arc::new(std::collections::HashSet::new()),
        enum_runtime_names: std::sync::Arc::new(std::collections::HashMap::new()),
        data_exports: std::sync::Arc::new(std::collections::HashSet::new()),
        global_data_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        free_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        public_fn_symbols: std::sync::Arc::new(std::collections::HashSet::new()),
        fn_arities: std::sync::Arc::new(std::collections::HashMap::new()),
        fn_return_types: std::sync::Arc::new(std::collections::HashMap::new()),
        borrowed_params: Default::default(),
        readonly_params: Default::default(),
        method_param_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        struct_field_defaults: std::sync::Arc::new(std::collections::HashMap::new()),
        populate_global_struct_defs: false,
        populate_global_enum_defs: false,
    };

    let saved = [
        ("SIMPLE_NO_STUB_FALLBACK", std::env::var_os("SIMPLE_NO_STUB_FALLBACK")),
        ("SIMPLE_ALLOW_INTERNAL_STUBS", std::env::var_os("SIMPLE_ALLOW_INTERNAL_STUBS")),
        ("SIMPLE_BOOTSTRAP", std::env::var_os("SIMPLE_BOOTSTRAP")),
    ];
    std::env::remove_var("SIMPLE_NO_STUB_FALLBACK");
    std::env::remove_var("SIMPLE_ALLOW_INTERNAL_STUBS");
    std::env::remove_var("SIMPLE_BOOTSTRAP");

    let err_default = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports)
        .expect_err("undefined non-runtime symbols must not be fabricated as nil stubs");
    assert!(err_default.contains("_sffi_env_get"), "got: {err_default}");
    assert!(err_default.contains("missing_answer"), "got: {err_default}");

    std::env::set_var("SIMPLE_BOOTSTRAP", "1");
    let err_bootstrap = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports)
        .expect_err("undefined non-runtime user symbols must fail closed even under SIMPLE_BOOTSTRAP=1");
    assert!(err_bootstrap.contains("_sffi_env_get"), "got: {err_bootstrap}");
    assert!(err_bootstrap.contains("missing_answer"), "got: {err_bootstrap}");

    std::env::set_var("SIMPLE_ALLOW_INTERNAL_STUBS", "1");
    let allowed = super::stubs::generate_stub_object(temp.path(), &[], &main_o, &[], &imports);
    assert!(allowed.is_ok(), "SIMPLE_ALLOW_INTERNAL_STUBS=1 escape hatch failed: {allowed:?}");

    for (k, v) in saved {
        match v {
            Some(val) => std::env::set_var(k, val),
            None => std::env::remove_var(k),
        }
    }
}

// ---------------------------------------------------------------------------
// riscv64 mcp row: a `class`/`struct`/`extend` method's declared return type
// must reach `fn_return_types` under the qualified `"{Type}.{method}"` key.
//
// doc/08_tracking/bug/riscv64_erased_receiver_routes_class_method_to_rt_find_2026-08-31.md
//
// #202 added this capture for `Node::Impl` only. The three arms that declare
// methods INLINE were left without it, so `var reg = DispatchRegistry.new_for_test()`
// — a `class` with an inline `static fn` factory — had no row, the local was
// erased to `TypeId::ANY`, and MIR emitted a BARE `MethodCallStatic{"find"}`
// that codegen's builtin-collection heuristic routed to `rt_find`, trapping the
// riscv64 guest. Each assertion below FAILS before the `record_method_return_type`
// wiring in `imports.rs`.
// ---------------------------------------------------------------------------

#[test]
fn test_build_import_map_records_class_inline_static_factory_return_type() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let path = lib_root.join("mcp/dispatch.spl");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        &path,
        "class DispatchRegistry:\n    count: i64\n\n    static fn new_for_test() -> DispatchRegistry:\n        return DispatchRegistry(0)\n\n    me find(tool_name: text) -> i64:\n        return self.count\n",
    )
    .unwrap();

    let file_sources = vec![(path.clone(), std::fs::read_to_string(&path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);

    // The static factory: this row is what types the local and prevents ANY erasure.
    assert_eq!(
        result.fn_return_types.get("DispatchRegistry.new_for_test"),
        Some(&simple_parser::Type::Simple("DispatchRegistry".to_string())),
        "class inline `static fn` factory return type missing from fn_return_types"
    );
    // The `me` method is recorded under the same qualified scheme.
    assert_eq!(
        result.fn_return_types.get("DispatchRegistry.find"),
        Some(&simple_parser::Type::Simple("i64".to_string())),
        "class inline `me` method return type missing from fn_return_types"
    );
    // Bare function names share no namespace with the qualified keys.
    assert!(result.fn_return_types.get("new_for_test").is_none());
}

#[test]
fn test_build_import_map_records_struct_inline_method_return_type() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let path = lib_root.join("model/point.spl");
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(
        &path,
        "struct Point:\n    x: i64\n\n    static fn origin() -> Point:\n        return Point(0)\n\n    me get(k: i64) -> i64:\n        return self.x\n",
    )
    .unwrap();

    let file_sources = vec![(path.clone(), std::fs::read_to_string(&path).unwrap())];
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);

    assert_eq!(
        result.fn_return_types.get("Point.origin"),
        Some(&simple_parser::Type::Simple("Point".to_string())),
        "struct inline `static fn` factory return type missing from fn_return_types"
    );
    // `get` is another name in `is_bare_builtin_collection_method` — same defect class.
    assert_eq!(
        result.fn_return_types.get("Point.get"),
        Some(&simple_parser::Type::Simple("i64".to_string())),
        "struct inline `me get` return type missing from fn_return_types"
    );
}

// ---------------------------------------------------------------------------
// Same-named instance methods on sibling types must not collapse.
// doc/08_tracking/bug/native_cross_module_same_name_methods_collapse_to_one_impl_2026-09-13.md
// ---------------------------------------------------------------------------

fn ints_suffix_index() -> std::collections::HashMap<String, Vec<String>> {
    std::collections::HashMap::from([(
        "store".to_string(),
        vec![
            "lib__common__bytes__ints__U16le_dot_store".to_string(),
            "lib__common__bytes__ints__U32be_dot_store".to_string(),
        ],
    )])
}

fn mir_with_method_calls(names: &[&str]) -> crate::mir::MirModule {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "main".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    for name in names {
        func.blocks[0].instructions.push(crate::mir::MirInst::MethodCallStatic {
            dest: None,
            receiver: crate::mir::VReg(0),
            func_name: (*name).to_string(),
            args: vec![],
        });
    }
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);
    mir
}

fn mangled_method_names(mir: &crate::mir::MirModule) -> Vec<String> {
    mir.functions[0].blocks[0]
        .instructions
        .iter()
        .map(|inst| match inst {
            crate::mir::MirInst::MethodCallStatic { func_name, .. } => func_name.clone(),
            other => panic!("expected static method call, got {other:?}"),
        })
        .collect()
}

/// (a) Two sibling types with same-named instance methods each keep their own
/// target, so both bodies stay referenced and both get emitted.
#[test]
fn test_sibling_types_same_named_methods_each_resolve_to_their_own_owner() {
    let mut mir = mir_with_method_calls(&["U16le.store", "U32be.store"]);
    super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &ints_suffix_index(),
    );
    assert_eq!(
        mangled_method_names(&mir),
        vec![
            "lib__common__bytes__ints__U16le_dot_store".to_string(),
            "lib__common__bytes__ints__U32be_dot_store".to_string(),
        ],
        "same-named sibling methods collapsed onto one implementation"
    );
}

/// (b) A typed receiver whose own method is absent must NOT be bound to an
/// arbitrary same-named method of an unrelated type.
///
/// Scope note: a SINGLE same-named candidate still binds, because a struct
/// calling an inherited trait default legitimately reaches the resolver as
/// `Button.render` against the trait's lone `Widget.render`
/// (`qualified_enum_helpers_never_rebind_in_resolve_call_target` pins that).
/// What must never happen is choosing one of SEVERAL, which is the shape that
/// collapsed the six `ints.spl` types.
#[test]
fn test_qualified_receiver_never_falls_back_to_unrelated_candidates() {
    let suffix_index = std::collections::HashMap::from([(
        "store".to_string(),
        vec![
            "lib__common__bytes__ints__U32be_dot_store".to_string(),
            "lib__common__bytes__ints__U64be_dot_store".to_string(),
        ],
    )]);
    let mut mir = mir_with_method_calls(&["U16le.store"]);
    super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &suffix_index,
    );
    assert_eq!(
        mangled_method_names(&mir),
        vec!["U16le.store".to_string()],
        "qualified receiver was rebound to an unrelated type's method"
    );
}

/// (c) A bare (erased-receiver) name with more than one candidate must refuse
/// to bind rather than pick an arbitrary one.
#[test]
fn test_bare_method_with_multiple_candidates_refuses_to_bind() {
    let mut mir = mir_with_method_calls(&["store"]);
    let use_map = std::collections::HashMap::from([
        (
            "U16le.store".to_string(),
            "lib__common__bytes__ints__U16le_dot_store".to_string(),
        ),
        (
            "U32be.store".to_string(),
            "lib__common__bytes__ints__U32be_dot_store".to_string(),
        ),
    ]);
    super::mangle::mangle_mir(
        &mut mir,
        "app__entry",
        true,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &use_map,
        &ints_suffix_index(),
    );
    assert_eq!(
        mangled_method_names(&mir),
        vec!["store".to_string()],
        "an ambiguous bare method name was bound to an arbitrary candidate"
    );
}

#[test]
fn test_method_owner_matches_accepts_both_mangled_spellings() {
    assert!(super::mangle::method_owner_matches(
        "lib__common__bytes__ints__U16le_dot_store",
        "U16le"
    ));
    assert!(super::mangle::method_owner_matches(
        "lib__common__bytes__ints__U16le.store",
        "U16le"
    ));
    assert!(!super::mangle::method_owner_matches(
        "lib__common__bytes__ints__U32be_dot_store",
        "U16le"
    ));
    assert!(!super::mangle::method_owner_matches("store", "U16le"));
}

#[test]
#[cfg(windows)]
fn respell_strips_verbatim_prefix_from_every_link_argument() {
    // Replays the 2026-09-26 Stage 2 link failure: GNU ld reported
    // "cannot find \\_main_stub.o" because each object arrived verbatim.
    let mut cmd = std::process::Command::new("clang");
    cmd.arg(r"\\?\C:\repo\objects\_main_stub.o")
        .arg("-Wl,--allow-multiple-definition")
        .arg(r"\\?\C:\repo\objects\libspl_objects.a")
        .arg("-lkernel32")
        .env("SIMPLE_TEST_ENV", "kept")
        .current_dir(r"C:\repo");

    let respelled = super::tools::respell_args_for_external_tool(&cmd);
    let args: Vec<String> = respelled
        .get_args()
        .map(|a| a.to_string_lossy().into_owned())
        .collect();

    assert_eq!(
        args,
        vec![
            r"C:\repo\objects\_main_stub.o".to_string(),
            "-Wl,--allow-multiple-definition".to_string(),
            r"C:\repo\objects\libspl_objects.a".to_string(),
            "-lkernel32".to_string(),
        ],
        "every verbatim argument must be respelled; non-path flags must be untouched"
    );
    assert_eq!(respelled.get_program().to_string_lossy(), "clang");
    assert_eq!(
        respelled.get_current_dir().map(|d| d.to_string_lossy().into_owned()),
        Some(r"C:\repo".to_string()),
        "the working directory must survive the rebuild"
    );
    assert!(
        respelled.get_envs().any(|(k, v)| k == "SIMPLE_TEST_ENV"
            && v.map(|v| v.to_string_lossy().into_owned()) == Some("kept".to_string())),
        "explicit environment must survive the rebuild"
    );
}

#[test]
fn platform_c_symbols_are_never_aliased_to_simple_functions() {
    // Replays the 2026-09-27 Stage 2 link: winsock's `select` must NOT resolve
    // to lib__nogc_async_mut__async__combinators__select. Aliasing it defined a
    // global `select` against ws2_32's, crashed ld.lld 23.1.0, and would have
    // sent every socket select() into an async combinator had it linked.
    let mut defined = std::collections::HashSet::new();
    defined.insert("lib__nogc_async_mut__async__combinators__select".to_string());
    defined.insert("lib__common__text__trim".to_string());

    assert_eq!(
        super::stubs::resolve_defined_suffix_alias("select", &defined),
        None,
        "a platform C symbol must be left for the platform's import library"
    );

    // The legitimate case must still work: a bare Simple symbol with no
    // platform meaning still resolves by suffix.
    assert_eq!(
        super::stubs::resolve_defined_suffix_alias("trim", &defined),
        Some("lib__common__text__trim".to_string()),
        "non-platform bare symbols must still resolve"
    );
}

#[test]
fn windows_compat_aliases_reject_ambiguous_bare_names() {
    let defined = std::collections::HashSet::from([
        "lib__network__getaddrinfo".to_string(),
        "lib__io__printf".to_string(),
        "lib__async__select".to_string(),
        "lib__common__text__trim".to_string(),
        "lib__common__text__qualified".to_string(),
    ]);

    assert_eq!(
        super::stubs::resolve_windows_compat_alias("getaddrinfo", &defined),
        None,
        "an unlisted C import must not become a Simple trampoline"
    );
    for c_name in ["select", "_select", "printf", "_printf"] {
        assert_eq!(
            super::stubs::resolve_windows_compat_alias(c_name, &defined),
            None,
            "C import {c_name} must not become a Simple trampoline"
        );
    }
    assert_eq!(
        super::stubs::resolve_windows_compat_alias("trim", &defined),
        None,
        "bare names have no source provenance even when a Simple match exists"
    );
    assert_eq!(
        super::stubs::resolve_windows_compat_alias("text__qualified", &defined),
        Some("lib__common__text__qualified".to_string()),
        "qualified Simple aliases still resolve"
    );
}
#[test]
fn test_archive_weak_parser_macho_definitions_preserve_raw_names() {
    let output = "archive(member.o):\n0000000000000624 (__TEXT,__text) weak external _rt_heap_live_bytes\n0000000000000630 (__TEXT,__text) weak external _rt_heap_peak_bytes\n0000000000000640 (__DATA,__data) weak external automatically hidden _hidden\n";
    let actual = super::tools::parse_archive_weak_global_symbols(output, true);
    let expected = ["_rt_heap_live_bytes", "_rt_heap_peak_bytes", "_hidden"]
        .into_iter().map(str::to_string).collect();
    assert_eq!(actual, expected);
}

#[test]
fn test_archive_weak_parser_macho_rejects_strong_undefined_and_malformed() {
    let output = "0000000000000624 (__TEXT,__text) external _strong\n                 (undefined) weak external _reference\n0000000000000000 (undefined) weak external _reference_with_address\n---------------- (undefined) weak external _lto_reference\n0000000000000000 (__TEXT,__text) weak reference _weak_reference\n0000000000000000 (__TEXT,__text) weak external\narchive.o: (__TEXT,__text) weak external _header\n0000000000000000 (broken weak external _bad_section\n0000000000000000 (__TEXT,__text) weak external [unknown] _bad_annotation\n0000000000000000 (__TEXT,__text) weak external extra fields _bad\n";
    assert!(super::tools::parse_archive_weak_global_symbols(output, true).is_empty());
}

#[test]
fn test_archive_weak_parser_macho_accepts_lto_and_annotations() {
    let output = "---------------- (LTO,CODE) weak external _lto\n0000000000000010 (__TEXT,__text) weak external [no dead strip] _retained\n0000000000000020 (__TEXT,__text) [referenced dynamically] weak external automatically hidden [alt entry] _hidden\n";
    let actual = super::tools::parse_archive_weak_global_symbols(output, true);
    let expected = ["_lto", "_retained", "_hidden"]
        .into_iter().map(str::to_string).collect();
    assert_eq!(actual, expected);
}

#[test]
fn test_archive_weak_parser_elf_preserves_definition_and_reference_distinction() {
    let output = "00000000 W function\n00000000 V data\nW addressless\n00000000 T strong\n         w reference\n         v data_reference\n         U undefined\n";
    let actual = super::tools::parse_archive_weak_global_symbols(output, false);
    let expected = ["function", "data", "addressless"]
        .into_iter().map(str::to_string).collect();
    assert_eq!(actual, expected);
}


#[test]
fn native_import_alias_keeps_owner_across_method_and_free_function_collisions() {
    use crate::hir::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use std::sync::Arc;

    for (alias, local, expected) in [
        ("selected", "", "owner__normalize"),
        ("selected", "fn normalize(value: i64) -> i64:\n    -10\n", "owner__normalize"),
        ("selected", "fn selected(value: i64) -> i64:\n    -20\n", "main__selected"),
        ("custom_contains_key", "", "owner__normalize"),
    ] {
        let dir = crate::test_helpers::create_test_project();
        let root = dir.path().join("src");
        fs::create_dir_all(&root).unwrap();
        let entry = format!("use owner.{{normalize as {alias}}}\n{local}\nfn invoke() -> i64:\n    {alias}(41)\n\nfn invoke_value() -> i64:\n    val callable = {alias}\n    callable(41)\n");
        let sources: Vec<_> = [
            ("main.spl", entry.as_str()),
            ("owner.spl", "pub fn normalize(value: i64) -> i64:\n    value + 1\n"),
            ("decoy.spl", "pub fn normalize(value: i64) -> i64:\n    -30\n\nstruct Resolver:\n    marker: i64\n\n    fn normalize(value: i64) -> i64:\n        -40\n"),
        ].into_iter().map(|(name, source)| {
            let path = root.join(name);
            fs::write(&path, source).unwrap();
            (path, source.to_string())
        }).collect();
        let imports = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        let ast = simple_parser::Parser::new(&entry).parse().unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
        assert_eq!(use_map.get(alias).map(String::as_str), Some("owner__normalize"));
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, root.join("main.spl"));
        lowerer.set_lenient_types(true);
        lowerer.set_qualified_import_functions(Arc::new(use_map.clone()));
        let hir = lowerer.lower_module(&ast).expect("lower scoped import alias");
        let mut mir = crate::mir::lower_to_mir(&hir).expect("lower alias call to MIR");
        super::mangle::mangle_mir(&mut mir, "main", false, &imports.map,
            &imports.ambiguous, &use_map, &std::collections::HashMap::new());
        let invoke = mir.functions.iter().find(|function| function.name == "main__invoke").unwrap();
        let targets: Vec<_> = invoke.blocks.iter().flat_map(|block| &block.instructions).filter_map(|inst| {
            if let crate::mir::MirInst::Call { target, .. } = inst { Some(target.name()) } else { None }
        }).collect();
        assert!(targets.contains(&expected), "wrong alias owner for {alias} with {local:?}: {targets:?}");
        assert!(!targets.iter().any(|target| target.contains("Resolver")), "unrelated method captured alias");
        let value_function = mir.functions.iter().find(|function| function.name == "main__invoke_value").unwrap();
        let values: Vec<_> = value_function.blocks.iter().flat_map(|block| &block.instructions).filter_map(|inst| {
            if let crate::mir::MirInst::GlobalLoad { global_name, .. } = inst { Some(global_name.as_str()) } else { None }
        }).collect();
        assert!(values.contains(&expected), "function-value alias lost owner: {values:?}");
    }
}

#[test]
fn native_import_alias_outranks_builtin_heuristic_but_not_declared_extern() {
    use crate::hir::TypeId;
    use crate::mir::{CallTarget, MirFunction, MirInst, MirModule, Terminator, VReg};
    let alias = "custom_contains_key";
    let owner = "owner__normalize";
    let use_map = std::collections::HashMap::from([(alias.to_string(), owner.to_string())]);

    for is_extern in [false, true] {
        let mut mir = MirModule::new();
        if is_extern {
            mir.extern_fn_names.insert(alias.to_string());
        }
        let mut caller = MirFunction::new(
            "caller".to_string(), TypeId::VOID, simple_parser::Visibility::Private,
        );
        caller.blocks[0].instructions.extend([
            MirInst::Call { dest: None, target: CallTarget::Pure(alias.to_string()), args: vec![] },
            MirInst::InterpCall {
                dest: None, func_name: alias.to_string(), args: vec![], boxed_result: false,
            },
            MirInst::GlobalLoad { dest: VReg(0), global_name: alias.to_string(), ty: TypeId::I64 },
            MirInst::GlobalStore { global_name: alias.to_string(), value: VReg(0), ty: TypeId::I64 },
            MirInst::Call {
                dest: None, target: CallTarget::Pure("rt_file_rename".to_string()), args: vec![],
            },
        ]);
        caller.blocks[0].terminator = Terminator::Return(None);
        mir.functions.push(caller);
        super::mangle::mangle_mir(
            &mut mir, "main", false, &use_map, &std::collections::HashSet::new(),
            &use_map, &std::collections::HashMap::new(),
        );
        let expected = if is_extern { alias } else { owner };
        let instructions = &mir.functions[0].blocks[0].instructions;
        assert!(matches!(&instructions[0], MirInst::Call { target, .. } if target.name() == expected));
        assert!(matches!(&instructions[1], MirInst::InterpCall { func_name, .. } if func_name == expected));
        assert!(matches!(&instructions[2], MirInst::GlobalLoad { global_name, .. } if global_name == expected));
        assert!(matches!(&instructions[3], MirInst::GlobalStore { global_name, .. } if global_name == expected));
        assert!(matches!(&instructions[4], MirInst::Call { target, .. } if target.name() == "rt_file_rename"));
    }
}

#[test]
fn non_native_import_alias_keeps_original_callable_and_function_value() {
    use crate::hir::{HirExprKind, HirStmt, Lowerer};
    use crate::module_resolver::ModuleResolver;
    let dir = crate::test_helpers::create_test_project();
    let root = dir.path().join("src");
    fs::create_dir_all(&root).unwrap();
    fs::write(root.join("owner.spl"), "pub fn normalize(value: i64) -> i64:\n    value + 1\n").unwrap();
    let source = "use owner.{normalize as selected}\nfn invoke() -> i64:\n    selected(41)\nfn invoke_value() -> i64:\n    val callable = selected\n    callable(41)\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
    let hir = Lowerer::with_module_resolver(resolver, root.join("main.spl"))
        .lower_module(&ast).expect("non-native imported alias lowers without native map");
    let direct = hir.functions.iter().find(|f| f.name == "invoke").unwrap();
    let call = direct.body.iter().find_map(|stmt| match stmt {
        HirStmt::Expr(expr) | HirStmt::Return(Some(expr)) => Some(expr), _ => None,
    }).unwrap();
    assert!(matches!(&call.kind, HirExprKind::Call { func, .. }
        if matches!(&func.kind, HirExprKind::Global(name) if name == "normalize")));
    let value = hir.functions.iter().find(|f| f.name == "invoke_value").unwrap();
    assert!(value.body.iter().any(|stmt| matches!(stmt,
        HirStmt::Let { value: Some(expr), .. }
        if matches!(&expr.kind, HirExprKind::Global(name) if name == "normalize"))));
}

/// The pre-compile diagnostic names the changed global component (or states
/// that only interface slices can invalidate) so a wide rebuild is explained
/// before compilation starts (seed_global_interface_cache_rebuild_latency).
#[test]
fn test_global_build_fingerprint_describe_change_names_component() {
    let base = GlobalBuildFingerprint {
        producer: 1,
        opt_level: 2,
        entry_closure: 3,
        target: 4,
        linker_script: 5,
        layout: 6,
        instrumentation: 7,
    };
    assert!(base.describe_change(None).contains("no previous manifest"));
    assert_eq!(base.describe_change(Some(&base)), "global inputs unchanged");
    let mut producer = base;
    producer.producer = 9;
    assert_eq!(
        producer.describe_change(Some(&base)),
        "full rebuild expected: compiler producer changed"
    );
    let mut layout = base;
    layout.layout = 9;
    assert!(layout.describe_change(Some(&base)).contains("interface layout changed"));
}

/// bootstrap_imported_free_method_rebind_2026_10_12: a class method `free` and
/// an `extern fn free` collide on the bare name; the extern identity must win
/// regardless of module order.
#[test]
fn build_import_map_prefers_extern_identity_over_same_named_method_in_either_order() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("src");
    std::fs::create_dir_all(&root).unwrap();
    let builder = root.join("a_builder.spl");
    let abi = root.join("b_abi.spl");
    std::fs::write(
        &builder,
        "class Builder:\n    h: i64\n    fn free():\n        pass\n",
    )
    .unwrap();
    std::fs::write(&abi, "extern fn free(p: i64)\n").unwrap();
    let b = (builder.clone(), std::fs::read_to_string(&builder).unwrap());
    let a = (abi.clone(), std::fs::read_to_string(&abi).unwrap());
    for sources in [vec![b.clone(), a.clone()], vec![a, b]] {
        let result = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        assert_eq!(result.map.get("free").map(String::as_str), Some("free"));
    }
}

#[test]
fn suffix_index_keeps_leading_underscore_of_private_helper() {
    use super::imports::{build_suffix_index, resolve_by_suffix, suffix_of};
    let gate = "compiler__backend__introspection__elf_artifact_gate___u64".to_string();
    assert_eq!(suffix_of(&gate), Some("_u64"));
    assert_eq!(suffix_of("mod__Foo.bar"), Some("Foo.bar"));
    assert_eq!(suffix_of("a__b__c"), Some("c"));
    let mut all = std::collections::HashMap::new();
    all.insert("gate".to_string(), vec![gate]);
    let index = build_suffix_index(&all);
    assert!(index.get("u64").is_none());
    // An erased-receiver `.to_u64()` must not bind to the private `_u64`.
    assert_eq!(resolve_by_suffix("to_u64", &index), None);
}

#[test]
fn suffix_of_dot_escaped_private_method_never_splits_inside_dot_escape() {
    use super::imports::{build_suffix_index, resolve_by_suffix, suffix_of};
    let priv_method = "lib__common__exec_contract__profile_key__ProfileTable_dot__index_of".to_string();
    assert_eq!(suffix_of(&priv_method), Some("ProfileTable_dot__index_of"));
    assert_eq!(
        suffix_of("pkg__mod__Owner_dot___priv"),
        Some("Owner_dot___priv")
    );
    assert_eq!(suffix_of("a_dot_b__Foo"), Some("Foo"));
    assert_eq!(suffix_of("ProfileTable_dot__index_of"), None);
    assert_eq!(suffix_of("_dot__foo"), None);

    let mut all = std::collections::HashMap::new();
    all.insert("ProfileTable._index_of".to_string(), vec![priv_method]);
    let index = build_suffix_index(&all);
    assert!(index.get("index_of").is_none());
    assert!(index.get("_index_of").is_none());
    assert_eq!(resolve_by_suffix("str.last_index_of", &index), None);
}

#[test]
fn mangle_mir_preserves_text_last_index_of_even_with_profile_table_import() {
    let mut mir = crate::mir::MirModule::new();
    let mut func = crate::mir::MirFunction::new(
        "main".to_string(),
        crate::hir::TypeId::VOID,
        simple_parser::Visibility::Private,
    );
    func.blocks[0].instructions.push(crate::mir::MirInst::MethodCallStatic {
        dest: Some(crate::mir::VReg(1)),
        receiver: crate::mir::VReg(0),
        func_name: "str.last_index_of".to_string(),
        args: vec![],
    });
    func.blocks[0].instructions.push(crate::mir::MirInst::MethodCallStatic {
        dest: Some(crate::mir::VReg(2)),
        receiver: crate::mir::VReg(0),
        func_name: "last_index_of".to_string(),
        args: vec![],
    });
    func.blocks[0].terminator = crate::mir::Terminator::Return(None);
    mir.functions.push(func);

    let priv_method = "lib__common__exec_contract__profile_key__ProfileTable_dot__index_of".to_string();
    let import_map = std::collections::HashMap::from([
        ("ProfileTable._index_of".to_string(), priv_method.clone()),
    ]);
    let suffix_index = std::collections::HashMap::from([
        ("index_of".to_string(), vec!["other__mod__index_of".to_string()]),
        ("of".to_string(), vec!["other__mod__of".to_string()]),
        ("ProfileTable_dot__index_of".to_string(), vec![priv_method]),
    ]);
    super::mangle::mangle_mir(
        &mut mir,
        "lib__nogc_sync_mut__io__disk_bound",
        true,
        &import_map,
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &suffix_index,
    );

    match (&mir.functions[0].blocks[0].instructions[0], &mir.functions[0].blocks[0].instructions[1]) {
        (
            crate::mir::MirInst::MethodCallStatic { func_name: qual, .. },
            crate::mir::MirInst::MethodCallStatic { func_name: bare, .. },
        ) => {
            assert_eq!(qual, "str.last_index_of");
            assert_eq!(bare, "last_index_of");
        }
        other => panic!("expected static method calls, got {other:?}"),
    }
}

#[test]
fn core_c_vector_provider_pin_is_validated_and_scoped_to_the_loader_tu() {
    use super::tools::{
        core_c_vector_provider_pin, core_c_vector_provider_pin_define,
        core_c_vector_provider_pin_fingerprint,
    };
    let pin_a = "0e3f00aa11bb22cc33dd44ee55ff66aa77bb88cc99dd00ee11ff22aa33bb44cc";
    let pin_b = "f".repeat(64);
    assert_eq!(core_c_vector_provider_pin(None), Ok(None));
    assert_eq!(core_c_vector_provider_pin(Some("")), Ok(None));
    assert_eq!(core_c_vector_provider_pin(Some(pin_a)), Ok(Some(pin_a.to_string())));
    assert!(core_c_vector_provider_pin(Some(&pin_a.to_uppercase())).is_err());
    assert!(core_c_vector_provider_pin(Some(&pin_a[..63])).is_err());
    assert!(core_c_vector_provider_pin(Some("x".repeat(64).as_str())).is_err());
    // Define emitted only into runtime_simd_utf8.c, and only with a pin.
    assert_eq!(
        core_c_vector_provider_pin_define("runtime_simd_utf8.c", Some(pin_a)),
        Some(format!("-DSIMPLE_VECTOR_PROVIDER_PIN_HEX={pin_a}"))
    );
    assert_eq!(core_c_vector_provider_pin_define("runtime_native.c", Some(pin_a)), None);
    assert_eq!(core_c_vector_provider_pin_define("runtime_simd_utf8.c", None), None);
    // Archive reuse key differs with / without / per pin.
    let none = core_c_vector_provider_pin_fingerprint(None);
    let a = core_c_vector_provider_pin_fingerprint(Some(pin_a));
    let b = core_c_vector_provider_pin_fingerprint(Some(&pin_b));
    assert_ne!(none, a);
    assert_ne!(none, b);
    assert_ne!(a, b);
}

#[cfg(target_os = "linux")]
#[test]
fn test_freestanding_qualified_to_bare_does_not_alias_weak_undefined() {
    // ELF weak undefined is nm `w`, never a usable bare definition.
    let temp = tempfile::tempdir().unwrap();
    let cc = std::env::var("CC").unwrap_or_else(|_| "clang".to_string());
    let src = temp.path().join("weak_undefined.c");
    let obj = temp.path().join("weak_undefined.o");
    std::fs::write(&src, r#"
        extern long rt_io_tcp_bind(long) __attribute__((weak));
        extern long os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind(long);
        long caller_use(long x) {
            return (rt_io_tcp_bind ? rt_io_tcp_bind(x) : 0)
                + os__kernel__boot__tcp_baremetal_min__rt_io_tcp_bind(x);
        }
    "#).unwrap();
    assert!(std::process::Command::new(&cc).arg("-c").arg(&src)
        .arg("-o").arg(&obj).status().unwrap().success());
    let symbols = NativeProjectBuilder::read_global_symbol_types(&obj).unwrap();
    assert!(symbols.iter().any(|(kind, name)| kind == "w" && name == "rt_io_tcp_bind"));
    let aliases = NativeProjectBuilder::freestanding_qualified_to_bare_defsyms(&[obj], &[]).unwrap();
    assert_eq!(aliases, Vec::<(String, String)>::new());
}

/// `use lib.game_api as g` then `g.run(...)`: a whole-module alias must map
/// `g.run` to the module's owner exactly like `use lib.game_api` maps
/// `game_api.run`. Before the fix the Aliased arm only resolved `game_api` as
/// an item, so lowering failed `Unknown variable: g` and the module de-JITed.
/// doc/08_tracking/bug/jit_lowering_module_alias_and_panic_2026-07-02.md
#[test]
fn test_jitalias_module_alias_resolves_qualified_call() {
    let temp = tempfile::tempdir().unwrap();
    let src_root = temp.path().join("project/src");
    let lib_root = src_root.join("lib");
    let api_path = lib_root.join("game_api.spl");
    let other_path = lib_root.join("other_api.spl");
    let caller_path = lib_root.join("caller.spl");
    std::fs::create_dir_all(&lib_root).unwrap();
    std::fs::write(&api_path, "pub fn run(value: i64) -> i64:\n    value + 1\n").unwrap();
    std::fs::write(&other_path, "pub fn run(value: i64) -> text:\n    \"wrong\"\n").unwrap();
    std::fs::write(
        &caller_path,
        "use lib.game_api as g\n\nfn answer() -> i64:\n    val result = g.run(41)\n    result\n",
    )
    .unwrap();

    let paths = [&api_path, &other_path, &caller_path];
    let file_sources: Vec<_> = paths
        .iter()
        .map(|path| ((*path).clone(), std::fs::read_to_string(path).unwrap()))
        .collect();
    let imports = super::imports::build_import_map(&file_sources, std::slice::from_ref(&lib_root), &src_root);
    let ast = simple_parser::Parser::new(&std::fs::read_to_string(&caller_path).unwrap())
        .parse()
        .unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
    let selected = use_map.get("g.run").expect("module alias must resolve `g.run`");
    assert_eq!(
        imports.fn_return_types.get(selected),
        Some(&simple_parser::Type::Simple("i64".to_string()))
    );

    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_lenient_types(true);
    lowerer.set_global_fn_return_types(std::sync::Arc::new(imports.fn_return_types.clone()));
    lowerer.set_qualified_import_functions(std::sync::Arc::new(use_map));
    let lowered = lowerer.lower_module(&ast).expect("alias call must lower, not fail");
    let answer = lowered.functions.iter().find(|function| function.name == "answer").unwrap();
    let result = answer.locals.iter().find(|local| local.name == "result").unwrap();
    assert_eq!(result.ty, crate::hir::TypeId::I64);
}

/// `use shapes as g` then `g.Thing(b: 2, a: 1)`: the use map binds a class of
/// the aliased module under `g.Thing` like a free function, and the lowerer
/// emitted a call to the class symbol (Cranelift: "resolved to data/type
/// export"; LLVM: a binary that segfaults). The constructor must lower to the
/// same StructInit as `use shapes.{Thing}`, for the aliased module's own class
/// and not a same-named one elsewhere in the project.
/// doc/08_tracking/bug/seed_native_module_alias_constructor_2026-12-22.md
#[test]
fn native_module_alias_constructor_lowers_to_struct_init() {
    use crate::hir::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use std::sync::Arc;

    // `false`: no project struct tables (plain native-build); `true`: the
    // tables an `--entry-closure` build hands the lowerer.
    for with_struct_tables in [false, true] {
        let dir = crate::test_helpers::create_test_project();
        let root = dir.path().join("src");
        let entry = "use shapes as g\n\nfn build() -> i64:\n    val t = g.Thing(b: 2, a: 1)\n    t.a + g.run(41)\n";
        let sources: Vec<_> = [
            ("main.spl", entry),
            ("shapes.spl", "class Thing:\n    a: i64\n    b: i64\n\npub fn run(value: i64) -> i64:\n    value + 1\n"),
            ("decoy.spl", "class Thing:\n    z: text\n\npub fn run(value: i64) -> i64:\n    -1\n"),
        ]
        .into_iter()
        .map(|(name, source)| {
            let path = root.join(name);
            fs::write(&path, source).unwrap();
            (path, source.to_string())
        })
        .collect();
        let imports = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        let ast = simple_parser::Parser::new(entry).parse().unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
        assert_eq!(use_map.get("g.Thing").map(String::as_str), Some("shapes__Thing"));
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, root.join("main.spl"));
        lowerer.set_lenient_types(true);
        if with_struct_tables {
            lowerer.set_global_struct_defs(Arc::new(imports.struct_defs.clone()));
            lowerer.set_unique_global_struct_owners(Arc::new(imports.unique_struct_owners.clone()));
            lowerer.set_struct_module_owners(Arc::new(imports.struct_module_owners.clone()));
            lowerer.set_duplicate_global_struct_defs(Arc::new(imports.duplicate_struct_defs.clone()));
        }
        lowerer.set_qualified_import_functions(Arc::new(use_map.clone()));
        let hir = lowerer.lower_module(&ast).expect("alias constructor must lower");
        let mut mir = crate::mir::lower_to_mir(&hir).expect("lower alias constructor to MIR");
        super::mangle::mangle_mir(
            &mut mir,
            "main",
            false,
            &imports.map,
            &imports.ambiguous,
            &use_map,
            &std::collections::HashMap::new(),
        );
        let build = mir.functions.iter().find(|function| function.name == "main__build").unwrap();
        let instructions: Vec<_> = build.blocks.iter().flat_map(|block| &block.instructions).collect();
        let field_counts: Vec<_> = instructions
            .iter()
            .filter_map(|inst| match inst {
                crate::mir::MirInst::StructInit { field_values, .. } => Some(field_values.len()),
                _ => None,
            })
            .collect();
        let targets: Vec<_> = instructions
            .iter()
            .filter_map(|inst| match inst {
                crate::mir::MirInst::Call { target, .. } => Some(target.name()),
                _ => None,
            })
            .collect();
        assert_eq!(
            field_counts,
            [2],
            "g.Thing(..) must build shapes.Thing (2 fields) (struct tables: {with_struct_tables}); calls: {targets:?}"
        );
        assert!(
            !targets.iter().any(|target| target.contains("Thing")),
            "constructor lowered to a call of the class symbol (struct tables: {with_struct_tables}): {targets:?}"
        );
        assert!(targets.contains(&"shapes__run"), "g.run lost its owner: {targets:?}");
    }
}

/// `use shapes as g` then `g.Thing.make(5)`: `g.Thing` was lowered as a value
/// and became the receiver of a `MethodCallStatic`, so the static function got
/// that word as its first argument (LLVM printed a pointer-sized number for
/// the field `make` filled from `n`). It must lower to the same plain call as
/// `use shapes.{Thing}` then `Thing.make(5)`.
/// doc/08_tracking/bug/seed_llvm_module_alias_static_call_wrong_value_2026-12-23.md
#[test]
fn native_module_alias_static_call_lowers_as_a_plain_call() {
    use crate::hir::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use std::sync::Arc;

    const SHAPES: &str = "class Thing:\n    a: i64\n    b: i64\n\nimpl Thing:\n    static fn make(n: i64) -> Thing:\n        Thing(a: n, b: 0)\n";
    // (static calls, plain calls of `make` with their argument counts)
    let lower = |entry: &str| {
        let dir = crate::test_helpers::create_test_project();
        let root = dir.path().join("src");
        let sources: Vec<_> = [("main.spl", entry), ("shapes.spl", SHAPES)]
            .into_iter()
            .map(|(name, source)| {
                let path = root.join(name);
                fs::write(&path, source).unwrap();
                (path, source.to_string())
            })
            .collect();
        let imports = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        let ast = simple_parser::Parser::new(entry).parse().unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, root.join("main.spl"));
        lowerer.set_lenient_types(true);
        lowerer.set_qualified_import_functions(Arc::new(use_map.clone()));
        let hir = lowerer.lower_module(&ast).expect("static call must lower");
        let mir = crate::mir::lower_to_mir(&hir).expect("lower static call to MIR");
        let build = mir.functions.iter().find(|function| function.name == "build").unwrap();
        let mut static_calls = Vec::new();
        let mut plain_calls = Vec::new();
        for inst in build.blocks.iter().flat_map(|block| &block.instructions) {
            match inst {
                crate::mir::MirInst::MethodCallStatic { func_name, .. } if func_name.contains("make") => {
                    static_calls.push(func_name.clone())
                }
                crate::mir::MirInst::Call { target, args, .. } if target.name().contains("make") => {
                    plain_calls.push(args.len())
                }
                _ => {}
            }
        }
        (static_calls, plain_calls)
    };
    let direct = lower("use shapes.{Thing}\n\nfn build() -> i64:\n    val t = Thing.make(5)\n    t.a\n");
    assert_eq!(direct, (Vec::new(), vec![1]), "control: the selective import is a plain one-argument call");
    let aliased = lower("use shapes as g\n\nfn build() -> i64:\n    val t = g.Thing.make(5)\n    t.a\n");
    assert_eq!(aliased, direct, "g.Thing.make(5) must lower like Thing.make(5)");
}

/// Shadowed `alias.Type.static_fn(...)` when bare `Type` is bound to another
/// class must refuse the call instead of falling through to `MethodCallStatic`
/// (which hands the receiver word as the first parameter on LLVM).
/// doc/08_tracking/bug/seed_llvm_module_alias_static_call_wrong_value_2026-12-23.md
#[test]
fn native_module_alias_static_call_refuses_shadowed_bare_name() {
    use crate::hir::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use std::sync::Arc;

    const LOCAL: &str = "class Thing:\n    z: text\n    w: i64\n\n";
    const REMOTE: &str = "class Thing:\n    a: i64\n    b: i64\n\nimpl Thing:\n    static fn make(n: i64) -> Thing:\n        Thing(a: n, b: 0)\n";
    let lower = |entry: &str| {
        let dir = crate::test_helpers::create_test_project();
        let root = dir.path().join("src");
        let sources: Vec<_> = [
            ("main.spl", entry),
            ("a/shapes.spl", REMOTE),
            ("b/shapes.spl", LOCAL),
        ]
        .into_iter()
        .map(|(name, source)| {
            let path = root.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, source).unwrap();
            (path, source.to_string())
        })
        .collect();
        let imports = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        let ast = simple_parser::Parser::new(entry).parse().unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, root.join("main.spl"));
        lowerer.set_lenient_types(true);
        lowerer.set_qualified_import_functions(Arc::new(use_map));
        lowerer.lower_module(&ast)
    };

    for entry in [
        "use b.shapes.{Thing}\nuse a.shapes as g\n\nfn build() -> i64:\n    val t = g.Thing.make(5)\n    t.a\n".to_string(),
        format!("use a.shapes as g\n\n{LOCAL}fn build() -> i64:\n    val t = g.Thing.make(5)\n    t.a\n"),
    ] {
        let error = format!("{:?}", lower(&entry).err().expect("a bound bare name must refuse alias.Type.static_fn"));
        assert!(error.contains("already names another type"), "{error}");
    }
}

/// `alias.Type(...)` must never change what a bare `Type` means in the
/// module: a same-named class bound there (imported from a module with the
/// same file stem, or declared locally) refuses the construction, and a plain
/// `alias.fn(...)` call loads nothing.
#[test]
fn native_module_alias_constructor_never_rebinds_a_bare_name() {
    use crate::hir::Lowerer;
    use crate::module_resolver::ModuleResolver;
    use std::sync::Arc;

    const LOCAL: &str = "class Thing:\n    z: text\n    w: i64\n    v: i64\n\n";
    let lower = |entry: &str| {
        let dir = crate::test_helpers::create_test_project();
        let root = dir.path().join("src");
        let sources: Vec<_> = [
            ("main.spl", entry),
            ("a/util.spl", "class Thing:\n    a: i64\n    b: i64\n\npub fn run(value: i64) -> i64:\n    value + 1\n"),
            ("b/util.spl", LOCAL),
        ]
        .into_iter()
        .map(|(name, source)| {
            let path = root.join(name);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(&path, source).unwrap();
            (path, source.to_string())
        })
        .collect();
        let imports = super::imports::build_import_map(&sources, std::slice::from_ref(&root), &root);
        let ast = simple_parser::Parser::new(entry).parse().unwrap();
        let use_map = super::imports::build_use_map_from_ast(&ast, &imports.all_mangled, &imports.re_exports);
        let resolver = ModuleResolver::new(dir.path().to_path_buf(), root.clone());
        let mut lowerer = Lowerer::with_module_resolver(resolver, root.join("main.spl"));
        lowerer.set_lenient_types(true);
        lowerer.set_qualified_import_functions(Arc::new(use_map));
        lowerer.lower_module(&ast)
    };

    for entry in [
        "use b.util.{Thing}\nuse a.util as g\n\nfn build() -> i64:\n    val t = g.Thing(1, 2)\n    t.a\n".to_string(),
        format!("use a.util as g\n\n{LOCAL}fn build() -> i64:\n    val t = g.Thing(1, 2)\n    t.a\n"),
    ] {
        let error = format!("{:?}", lower(&entry).err().expect("a bound bare name must refuse the alias constructor"));
        assert!(error.contains("already names another type"), "{error}");
    }

    let hir = lower(&format!(
        "use a.util as g\n\n{LOCAL}fn build() -> i64:\n    val n = g.run(1)\n    val t = Thing(\"x\", 3, 4)\n    t.v + n\n"
    ))
    .expect("alias function call beside a local class");
    let mir = crate::mir::lower_to_mir(&hir).expect("lower to MIR");
    let build = mir.functions.iter().find(|function| function.name == "build").unwrap();
    let field_counts: Vec<_> = build
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|inst| match inst {
            crate::mir::MirInst::StructInit { field_values, .. } => Some(field_values.len()),
            _ => None,
        })
        .collect();
    assert_eq!(field_counts, [3], "the local Thing has three fields");
}

#[test]
fn text_opt_kept_when_source_parses() {
    let src = "fn f(s: text?) -> i64:\n    match s:\n        case Some(v): 1\n        case None: 0\n";
    assert_eq!(super::compiler::normalize_text_opt_if_unparseable(src), src);
}

#[test]
fn text_opt_rewritten_when_source_unparseable() {
    let src = "fn f(s: text?) -> ):\n";
    let out = super::compiler::normalize_text_opt_if_unparseable(src);
    assert_eq!(out, src.replace("text?", "text"));
    assert!(!out.contains("text?"));
}

#[test]
fn file_phase_timing_line_names_phase_seconds_and_file() {
    let line = super::compiler::phase_line("hir", 1.234, Path::new("a/b.spl"));
    assert_eq!(line, "[native-file-phase] hir=1.23s a/b.spl");
}

#[test]
fn file_phase_timer_only_advances_when_enabled() {
    let file = Path::new("a/b.spl");
    let mut off = super::compiler::FilePhaseTimer::with_enabled(file, false);
    let off_start = off.last_for_tests();
    off.mark("parse");
    assert_eq!(off.last_for_tests(), off_start);
    let mut on = super::compiler::FilePhaseTimer::with_enabled(file, true);
    let on_start = on.last_for_tests();
    std::thread::sleep(std::time::Duration::from_millis(2));
    on.mark("parse");
    assert!(on.last_for_tests() > on_start);
}

/// compiled_hir_module_form_use_bare_names_2026-11-19: an imported
/// function named by a symbol-form `use` and only address-taken (the
/// syscall_shim.spl workaround shape) must compile under LLVM.
#[cfg(feature = "llvm")]
#[test]
fn llvm_address_taken_symbol_form_import_compiles() {
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        src.join("provider.spl"),
        "@export(\"C\", name: \"ga_provider_fn\")\nfn ga_provider_fn() -> i64:\n    42\n",
    )
    .unwrap();
    fs::write(
        src.join("consumer.spl"),
        "use provider.{ga_provider_fn}\nfn keep() -> u64:\n    ga_provider_fn as u64\n",
    )
    .unwrap();
    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive)
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "llvm".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("address-taken import must compile under LLVM");
    assert_eq!(result.failed, 0);
}

/// extern_shadow_blocks_imported_fn_value_2026-11-20: a same-named
/// `extern fn` declared in ANOTHER module of the closure must not stop this
/// file's explicit `use` from binding an address-taken function value
/// (the syscall_shim.spl / netstack_init.spl shape). Covers zero- and
/// one-argument providers: arity is not the trigger.
#[cfg(feature = "llvm")]
#[test]
fn llvm_address_taken_import_survives_foreign_extern_shadow() {
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(src.join("pkg")).unwrap();
    fs::write(
        src.join("pkg/provider.spl"),
        "fn es_zero() -> i64:\n    42\nfn es_one(x: i64) -> i64:\n    x + 1\n",
    )
    .unwrap();
    fs::write(
        src.join("pkg/other.spl"),
        "extern fn es_zero() -> i64\nextern fn es_one(x: i64) -> i64\nfn other_use() -> i64:\n    es_zero() + es_one(1)\n",
    )
    .unwrap();
    fs::write(
        src.join("consumer.spl"),
        "use pkg.provider\nuse pkg.provider.{es_zero, es_one}\nfn keep() -> u64:\n    var total: u64 = 0\n    total = total + (es_one as u64)\n    total = total + (es_zero as u64)\n    total\n",
    )
    .unwrap();
    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive)
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "llvm".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("imported fn value must bind despite a foreign extern of the same name");
    assert_eq!(result.failed, 0);
}

#[test]
fn compiler_rt_builtins_env_override_selects_explicit_archive() {
    // clang 23 ships no riscv64 bare-metal builtins in its resource dir, so the
    // riscv64 kernel link lost __fixdfdi/__nedf2. An explicit clang-built
    // archive must win; a missing path must be ignored (fall back to clang).
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let dir = tempfile::tempdir().unwrap();
    let archive = dir.path().join("libclang_rt.builtins-riscv64.a");
    std::fs::write(&archive, b"!<arch>\n").unwrap();
    std::env::set_var("SIMPLE_COMPILER_RT_BUILTINS", &archive);
    let chosen = find_compiler_rt_builtins("riscv64-unknown-none-elf");
    let missing = dir.path().join("absent.a");
    std::env::set_var("SIMPLE_COMPILER_RT_BUILTINS", &missing);
    let fallback = find_compiler_rt_builtins("riscv64-unknown-none-elf");
    let gcc = dir.path().join("libgcc.a");
    std::fs::write(&gcc, b"!<arch>\n").unwrap();
    std::env::set_var("SIMPLE_COMPILER_RT_BUILTINS", &gcc);
    let gcc_pick = find_compiler_rt_builtins("riscv64-unknown-none-elf");
    std::env::remove_var("SIMPLE_COMPILER_RT_BUILTINS");
    assert_eq!(chosen, Some(archive));
    assert_ne!(fallback, Some(missing));
    assert_ne!(gcc_pick, Some(gcc));
}

/// Perf regression (bug seed_native_build_per_file_compile_minutes_windows_2026-11-23):
/// `build_use_map_from_ast` walks the whole `all_mangled` table per imported
/// name. On the full-CLI closure that cost 65% of all per-file CPU
/// (`pre_hir`, up to 190 s for one file). Run a wide table x many imports and
/// keep the module-qualified (`mod.fn`) binding intact. No wall-clock assert:
/// a time bound flakes on a loaded host, and the quadratic form still makes
/// this test visibly slow.
#[test]
fn build_use_map_wide_closure_stays_within_budget() {
    let mut all_mangled = std::collections::HashMap::new();
    for i in 0..20_000 {
        let name = format!("f{i}");
        let owners = vec![format!("pkg__m{}__{name}", i % 97), format!("other__m{}__{name}", i % 89)];
        all_mangled.insert(name, owners);
    }
    all_mangled.insert("helper".to_string(), vec!["pkg__m1__helper".to_string()]);
    let mut source = String::new();
    for m in 0..40 {
        source.push_str(&format!("use pkg.m{m}\n"));
    }
    source.push_str("fn main():\n    0\n");
    let ast = simple_parser::Parser::new(&source).parse().unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &all_mangled, &std::collections::HashMap::new());
    assert_eq!(use_map.get("m1.helper").map(String::as_str), Some("pkg__m1__helper"));
    assert_eq!(use_map.get("m3.f3").map(String::as_str), Some("pkg__m3__f3"));
    assert!(use_map.get("m3.f4").is_none());
}

/// The indexed module-key lookup must find the owners the exact-name scan
/// found when a segment's edge underscore fuses with the `__` separator:
/// a module named `impl_`, a module under `impl_`, and one under `p_dot`.
#[test]
fn build_use_map_module_import_keeps_underscore_edged_segments() {
    let mut all_mangled = std::collections::HashMap::new();
    for (name, owner) in [
        ("helper", "pkg__impl___helper"),
        ("inner", "pkg__impl___m__inner"),
        ("dotted", "pkg__p_dot__n__dotted"),
    ] {
        all_mangled.insert(name.to_string(), vec![owner.to_string(), format!("other__x__{name}")]);
    }
    let source = "use pkg.impl_\nuse pkg.impl_.m\nuse pkg.p_dot.n\nfn main():\n    0\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let use_map = super::imports::build_use_map_from_ast(&ast, &all_mangled, &std::collections::HashMap::new());
    assert_eq!(use_map.get("impl_.helper").map(String::as_str), Some("pkg__impl___helper"));
    assert_eq!(use_map.get("m.inner").map(String::as_str), Some("pkg__impl___m__inner"));
    assert_eq!(use_map.get("n.dotted").map(String::as_str), Some("pkg__p_dot__n__dotted"));
    assert!(use_map.get("m.helper").is_none());
}

/// The erased bare-`Some` guard and binder name user enums through the same
/// identity the qualified constructors stamp (`pkg.owner.Opt`), so a native
/// build refuses `Opt.Nope` and binds `Opt.Some(4)`'s payload.
/// seed_jit_any_match_bare_some_arm_takes_user_enum_unit_variant_2026-11-27
#[test]
fn erased_some_arm_user_enum_identity_survives_runtime_name_qualification() {
    let source = "enum Opt:\n    Some(i64)\n    Nope\n\nfn g(x) -> i64:\n    match x:\n        Some(v): return v\n        None: return -5\n    -9\n\nfn h(x) -> i64:\n    match x:\n        Some(v): return 1\n        _: return 2\n    -9\n\nfn main() -> i64:\n    g(Opt.Some(4)) * 10 + h(Opt.Nope)\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    mir.local_globals.insert("Opt".to_string());
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 42);
}

/// Same, for a local user `enum Option` (bare id 1 is never re-pointed, but
/// qualification stamps `pkg.owner.Option`) and a generic Some-owner.
#[test]
fn erased_some_arm_binds_user_option_and_generic_owner_after_qualification() {
    let source = "enum Opt:\n    Some(i64)\n    None\n\nenum Bi<T>:\n    Some(T)\n    None\n\nfn g(x) -> i64:\n    match x:\n        Some(v): return v\n        None: return -5\n    -9\n\nfn main() -> i64:\n    val b: Bi<i64> = Bi.Some(7)\n    g(Opt::Some(42)) * 10 + g(b)\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    for name in ["Opt", "Bi"] {
        mir.local_globals.insert(name.to_string());
    }
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 427);
}

/// The erased bare-`None` arm names user enums through the qualified identity
/// too, so a native build matches `Opt.None` and `Q.None` (a `None`-only enum).
/// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
#[test]
fn erased_none_arm_user_enum_identity_survives_runtime_name_qualification() {
    let source = "enum Opt:\n    Some(i64)\n    None\n\nenum Q:\n    Here(i64)\n    None\n\nfn g(x) -> i64:\n    match x:\n        Some(v): return v\n        None: return -5\n    -9\n\nfn q(x) -> i64:\n    match x:\n        None: return -6\n        Here(v): return v\n    -9\n\nfn main() -> i64:\n    g(Opt.Some(4)) * 1000 + g(Opt.None) * -100 + q(Q.None) * -10 + q(Q.Here(3))\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    for name in ["Opt", "Q"] {
        mir.local_globals.insert(name.to_string());
    }
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 4563);
}

/// The erased `f64?` boundary (Option `Some` -> tagged float) tests the
/// builtin Option identity, which native qualification must leave alone.
/// seed_jit_erased_f64_option_some_binds_raw_bits_2026-11-27
#[test]
fn erased_f64_option_some_boundary_survives_runtime_name_qualification() {
    let source = "enum Opt:\n    Some(i64)\n    None\n\nfn h(x) -> i64:\n    match x:\n        Some(v):\n            if v == 0.1:\n                return 1\n            return 3\n        None: return 4\n    5\n\nfn main() -> i64:\n    val a: f64? = Some(0.1)\n    val c: f64? = None\n    h(a) * 100 + h(c) * 10 + h(Opt.None)\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    mir.local_globals.insert("Opt".to_string());
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 144);
}

/// The bare `None` arm tests the stamp the constructors leave, so it carries no
/// enum id for qualification to re-point: None-first owners sharing a
/// discriminant still match exactly after qualification, and Result values
/// never do.
/// seed_jit_any_match_bare_none_arm_misses_user_enum_none_2026-11-27
#[test]
fn erased_none_arm_stamp_survives_runtime_name_qualification() {
    let source = "enum Q1:\n    None\n    A(i64)\n\nenum Q2:\n    None\n    B(i64)\n\nfn g(x) -> i64:\n    match x:\n        None: return 1\n        _: return 0\n    -9\n\nfn main() -> i64:\n    val ok: Result<i64, text> = Ok(3)\n    var s = 0\n    var i = 0\n    while i < 2:\n        s = s * 10000 + g(Q1.None) * 1000 + g(Q2.None) * 100 + g(Q2.B(4)) * 10 + g(ok)\n        i = i + 1\n    s\n";
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mut mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    for name in ["Q1", "Q2"] {
        mir.local_globals.insert(name.to_string());
    }
    super::mangle::qualify_enum_runtime_names(
        &mut mir,
        "pkg.owner_set",
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashMap::new(),
    )
    .unwrap();
    // One arm, one call, and nothing but the subject in it.
    let tests: Vec<usize> = mir
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter().flat_map(|b| b.instructions.iter()))
        .filter_map(|inst| match inst {
            crate::mir::MirInst::Call { target, args, .. } if target.name() == "rt_is_none_variant" => Some(args.len()),
            _ => None,
        })
        .collect();
    assert_eq!(tests, vec![1]);
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 11_001_100);
}

/// Typed `f64?` readers over an explicit `Some(x)` (the Option enum holding the
/// RAW IEEE bits) built as a real native archive and linked against the core-C
/// runtime: every reader must return `x` exactly. Bit `k` of the result marks
/// a mismatch; the denormals `4.9e-324`, `* 2.0` and `* 9.0` carry the low-3-bit
/// patterns 0b001 (TAG_HEAP) and 0b010 (TAG_FLOAT).
/// seed_jit_explicit_f64_option_some_typed_readers_lose_low_mantissa_bits_2026-11-27
#[cfg(target_os = "linux")]
#[test]
fn native_typed_f64_option_some_readers_keep_exact_bits_against_c_runtime() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        src.join("probe.spl"),
        concat!(
            "fn same(g: f64, w: f64) -> bool:\n    if w != w:\n        return g != g\n",
            "    if w == 0.0:\n        return g == 0.0 and (1.0 / g) == (1.0 / w)\n    g == w\n",
            "fn bit(ok: bool, k: i64) -> i64:\n    if ok:\n        return 0\n    k\n",
            "fn mk(x: f64) -> f64?:\n    return Some(x)\n",
            "fn readers(x: f64) -> i64:\n    var r = 0\n    val c: f64? = Some(x)\n",
            "    r = r + bit(same(c ?? 9.0, x), 1)\n",
            "    var iv = 9.0\n    if val v = c:\n        iv = v\n    r = r + bit(same(iv, x), 2)\n",
            "    r = r + bit(same(c.unwrap(), x), 4)\n",
            "    r = r + bit(same(mk(x) ?? 9.0, x), 8)\n",
            "    r\n",
            // `[f64].at` boxes the payload as a heap float: the C twin of
            // rt_option_float_bits must read that form too.
            "fn boxed(c: f64?, x: f64) -> i64:\n    var mv = 9.0\n    match c:\n        Some(v): mv = v\n        None: mv = 8.0\n",
            "    bit(same(c ?? 9.0, x), 1) + bit(same(mv, x), 2) + bit(same(c.unwrap(), x), 4)\n",
            "fn check() -> i64:\n    val ys: [f64] = [0.1, 0.2]\n",
            "    readers(0.1) + readers(4.9e-324 * 2.0) * 16 + readers(1e-300) * 4096 + boxed(ys.at(0), 0.1) * 65536 + (readers(4.9e-324) + readers(4.9e-324 * 9.0)) * 524288\n",
        ),
    )
    .unwrap();
    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "cranelift".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("native-project compilation");
    assert_eq!(result.failed, 0);
    let runtime = build_core_c_runtime_library(temp.path()).expect("real core-C runtime");
    let runner = temp.path().join("runner.c");
    fs::write(
        &runner,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t probe__check(void);\nint main(void) {\n    int64_t r = probe__check();\n    printf(\"mismatch=%lld\\n\", (long long)r);\n    return r != 0;\n}\n",
    )
    .unwrap();
    let executable = temp.path().join("probe");
    let link = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root_for_native_project_tests().join("src/runtime"))
        .arg(runner)
        .arg(archive)
        .arg(runtime)
        .args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let output = std::process::Command::new(executable).output().unwrap();
    assert!(
        output.status.success(),
        "typed f64? readers lost payload bits: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// Inline (tag, bits) typed `f64?` locals, built as a real native archive and
/// linked against the core-C runtime (the C twins of `rt_option_float_tag` /
/// `rt_option_float_pack`). Bit `k` of the result marks a mismatch. Covers the
/// nil-word denormal (`4.9e-324 * 3.0`, bits == 3), None vs Some(NaN), every
/// carrier (local, copy, return, param, struct field, array element, erased
/// generic), and the `unwrap_or` / `?` readers (`expect` is left to the JIT spec: the
/// core-C runtime has no `rt_expect_or_trap`).
/// seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27
/// seed_jit_f64_option_unwrap_or_expect_try_readers_lossy_2026-11-27
#[cfg(target_os = "linux")]
#[test]
fn native_inline_f64_option_carriers_and_readers_are_exact_against_c_runtime() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        src.join("probe.spl"),
        concat!(
            "struct Holder:\n    a: f64?\n",
            "fn same(g: f64, w: f64) -> bool:\n    if w != w:\n        return g != g\n",
            "    if w == 0.0:\n        return g == 0.0 and (1.0 / g) == (1.0 / w)\n    g == w\n",
            "fn bit(ok: bool, k: i64) -> i64:\n    if ok:\n        return 0\n    k\n",
            "fn mk(x: f64) -> f64?:\n    return Some(x)\n",
            "fn flat(x: f64) -> f64?:\n    return x\n",
            "fn thru(c: f64?) -> f64?:\n    c\n",
            "fn ident<T>(o: T?) -> T?:\n    o\n",
            "fn tryq(c: f64?) -> f64?:\n    val v = c?\n    Some(v)\n",
            "fn chk(x: f64) -> i64:\n    val c: f64? = Some(x)\n    var r = 0\n",
            "    r = r + bit(same(c ?? 9.0, x), 1)\n",
            "    r = r + bit(same(c.unwrap(), x), 2)\n",
            "    var iv = 9.0\n    if val v = c:\n        iv = v\n    r = r + bit(same(iv, x), 4)\n",
            "    var mv = 9.0\n    match c:\n        Some(v): mv = v\n        None: mv = 8.0\n    r = r + bit(same(mv, x), 8)\n",
            "    r = r + bit(c != nil, 16)\n",
            "    var d: f64? = None\n    r = r + bit(d == nil, 32)\n    d = c\n    r = r + bit(same(d ?? 9.0, x), 64)\n",
            "    d = nil\n    r = r + bit(same(d ?? 9.0, 9.0), 128)\n",
            "    val m: f64? = mk(x)\n    r = r + bit(same(m ?? 9.0, x), 256)\n",
            "    val p: f64? = thru(c)\n    r = r + bit(same(p ?? 9.0, x), 512)\n",
            "    val fl: f64? = flat(x)\n    r = r + bit(same(fl ?? 9.0, x), 1024)\n",
            "    val h = Holder(a: c)\n    r = r + bit(same(h.a ?? 9.0, x), 2048)\n",
            "    val xs: [f64?] = [c, None]\n    r = r + bit(same(xs[0] ?? 9.0, x), 4096)\n",
            "    val e1: f64? = xs[1]\n    r = r + bit(e1 == nil, 8192)\n",
            "    val g: f64? = ident(c)\n    r = r + bit(same(g ?? 9.0, x), 16384)\n",
            "    val u: f64 = c.unwrap_or(9.0)\n    r = r + bit(same(u, x), 32768)\n",
            "    val nn: f64? = None\n    r = r + bit(same(nn.unwrap_or(9.0), 9.0), 65536)\n",
            "    val nl: f64? = nil\n    val ud: f64 = nl.unwrap_or(x)\n    r = r + bit(same(ud, x), 262144)\n",
            // The same local escapes twice: both callees must see the value.
            "    r = r + bit(same(thru(c) ?? 9.0, x) and same(thru(c) ?? 9.0, x), 524288)\n",
            "    val t: f64? = tryq(c)\n    r = r + bit(same(t ?? 9.0, x), 131072)\n",
            "    r\n",
            "fn check() -> i64:\n    val nan = 0.0 / 0.0\n",
            "    chk(4.9e-324 * 3.0) + chk(0.1) + chk(nan) + chk(4.9e-324) + chk(4.9e-324 * 2.0) + chk(-0.0)\n",
        ),
    )
    .unwrap();
    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "cranelift".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("native-project compilation");
    assert_eq!(result.failed, 0);
    let runtime = build_core_c_runtime_library(temp.path()).expect("real core-C runtime");
    let runner = temp.path().join("runner.c");
    fs::write(
        &runner,
        "#include <stdint.h>\n#include <stdio.h>\nextern int64_t probe__check(void);\nint main(void) {\n    int64_t r = probe__check();\n    printf(\"mismatch=%lld\\n\", (long long)r);\n    return r != 0;\n}\n",
    )
    .unwrap();
    let executable = temp.path().join("probe");
    let link = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root_for_native_project_tests().join("src/runtime"))
        .arg(runner)
        .arg(archive)
        .arg(runtime)
        .args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let output = std::process::Command::new(executable).output().unwrap();
    assert!(
        output.status.success(),
        "inline f64? carriers/readers mismatch: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The one-word form of an escaping inline `f64?` local is built at the
/// ASSIGNMENT, like the one-word slot it replaces. Built lazily at the first
/// escaping read it belonged to the transient scope open at that read:
/// assigned outside a scope, first read inside one, read again after
/// `rt_transient_array_scope_end` returned a freed pointer (`b` and `k` read
/// 1081.0, a later allocation, instead of 1.25).
/// seed_typed_f64_option_some_heap_allocates_per_some_never_released_2026-11-27
#[test]
fn jit_inline_f64_option_word_outlives_the_scope_of_its_first_escaping_read() {
    let source = concat!(
        "extern fn rt_transient_array_scope_begin() -> bool\n",
        "extern fn rt_transient_array_scope_end() -> bool\n",
        "fn id(o: f64?) -> f64?:\n    o\n",
        "fn rd(o: f64?) -> f64:\n    o ?? -1.0\n",
        "fn churn(n: i64) -> f64:\n    var t = 0.0\n    var xs: [f64?] = []\n    var i = 0\n",
        "    while i < n:\n        xs.push(Some(i.to_f64() + 1000.0))\n        i = i + 1\n",
        "    for x in xs:\n        t = t + (x ?? 0.0)\n    t\n",
        "fn main() -> i64:\n    val c: f64? = Some(1.25)\n",
        "    rt_transient_array_scope_begin()\n    val a = rd(id(c))\n    rt_transient_array_scope_end()\n",
        "    val t = churn(2000)\n    val b = rd(id(c))\n    val k = id(c)\n    var r = 0\n",
        "    if a != 1.25:\n        r = r + 1\n    if b != 1.25:\n        r = r + 2\n",
        "    if (k ?? -2.0) != 1.25:\n        r = r + 4\n    if t != 3999000.0:\n        r = r + 8\n    r\n",
    );
    let ast = simple_parser::Parser::new(source).parse().unwrap();
    let mut lowerer = crate::hir::Lowerer::new();
    lowerer.set_strict_mode(false);
    lowerer.set_lenient_types(true);
    let lowered = lowerer.lower_module(&ast).expect("module should lower");
    let mir = crate::mir::lower_to_mir(&lowered).expect("module should reach MIR");
    let main = mir.functions.iter().find(|f| f.name == "main").expect("main");
    assert!(
        main.locals.iter().any(|l| l.name == "c$word"),
        "the escaping local keeps a one-word slot"
    );
    let mut jit = crate::codegen::JitCompiler::new_static().expect("static JIT");
    jit.compile_module(&mir).expect("JIT compilation");
    assert_eq!(unsafe { jit.call_i64_void("main").expect("JIT execution") }, 0);
}

#[test]
fn test_cross_module_vtable_trait_redirect_fingerprint_sensitivity() {
    let mut a = empty_import_map_result();
    a.vtable_trait_redirects.insert(
        "SecondTrait".to_string(),
        vec![(
            "__vtable__traits__Widget__for__FirstTrait".to_string(),
            "__vtable__traits__Widget__for__SecondTrait".to_string(),
        )],
    );
    let mut b = empty_import_map_result();
    b.vtable_trait_redirects.insert(
        "SecondTrait".to_string(),
        vec![(
            "__vtable__traits__Widget__for__FirstTrait".to_string(),
            "__vtable__traits__Widget__for__SecondTrait".to_string(),
        )],
    );
    assert_eq!(
        cross_module_layout_fingerprint(&a),
        cross_module_layout_fingerprint(&b),
        "identical cross-module vtable redirects must fingerprint identically"
    );

    b.vtable_trait_redirects
        .get_mut("SecondTrait")
        .unwrap()
        .push((
            "__vtable__traits__Other__for__FirstTrait".to_string(),
            "__vtable__traits__Other__for__SecondTrait".to_string(),
        ));
    assert_ne!(
        cross_module_layout_fingerprint(&a),
        cross_module_layout_fingerprint(&b),
        "changing cross-module vtable redirects must invalidate dependent objects"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn native_split_unit_second_trait_vtable_redirect_dispatches_correctly() {
    let _guard = runtime_bundle_env_lock().lock().unwrap_or_else(|e| e.into_inner());
    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();
    fs::write(
        src.join("traits.spl"),
        concat!(
            "pub trait FirstTrait:\n    fn alpha() -> i64\n",
            "pub trait SecondTrait:\n    fn beta() -> i64\n",
            "pub struct Widget:\n    v: i64\n",
            "impl FirstTrait for Widget:\n    fn alpha() -> i64:\n        self.v + 1\n",
        ),
    )
    .unwrap();
    fs::write(
        src.join("second_impl.spl"),
        concat!(
            "use traits.{Widget, SecondTrait}\n",
            "impl SecondTrait for Widget:\n    fn beta() -> i64:\n        self.v + 2\n",
        ),
    )
    .unwrap();
    fs::write(
        src.join("caller.spl"),
        concat!(
            "use traits.{Widget, FirstTrait, SecondTrait}\n",
            "fn call_first(f: FirstTrait) -> i64:\n    f.alpha()\n",
            "fn call_second(s: SecondTrait) -> i64:\n    s.beta()\n",
            "fn run_probe() -> i64:\n    val w = Widget(v: 40)\n    call_first(w) * 100 + call_second(w)\n",
        ),
    )
    .unwrap();

    let archive = temp.path().join("probe.a");
    let result = NativeProjectBuilder::new(temp.path().to_path_buf(), archive.clone())
        .source_dir(src)
        .config(NativeBuildConfig {
            emit_archive: true,
            backend: "cranelift".to_string(),
            num_threads: Some(1),
            ..Default::default()
        })
        .build()
        .expect("split-unit second-trait native-project compilation");
    assert_eq!(result.failed, 0);

    let runtime = build_core_c_runtime_library(temp.path()).expect("real core-C runtime");
    let runner = temp.path().join("runner.c");
    fs::write(
        &runner,
        r#"
#include <stdint.h>
#include <stdio.h>
extern int64_t caller__run_probe(void);
int main(void) {
    int64_t got = caller__run_probe();
    printf("got=%lld\n", (long long)got);
    return got == 4142 ? 0 : 1;
}
"#,
    )
    .unwrap();
    let executable = temp.path().join("probe");
    let link = std::process::Command::new(find_c_compiler())
        .arg("-I")
        .arg(repo_root_for_native_project_tests().join("src/runtime"))
        .arg(runner)
        .arg(archive)
        .arg(runtime)
        .args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm", "-o"])
        .arg(&executable)
        .output()
        .unwrap();
    assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
    let output = std::process::Command::new(executable).output().unwrap();
    assert!(
        output.status.success(),
        "split-unit second-trait dispatch failed: {}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

/// The core-C archive is reused while its listed inputs are unchanged, so a
/// crypto header missing from the list keeps old cipher code in a warm cache.
/// Only the crypto headers are pinned: about 100 other headers the runtime
/// includes are not in the list either.
#[test]
fn core_c_cache_inputs_cover_the_crypto_headers() {
    let source = include_str!("tools.rs");
    let start = source.find("fn build_c_runtime_library(").unwrap();
    let list = &source[start..start + source[start..].find("\n    ];").unwrap()];
    let runtime = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../runtime");
    let mut pending = vec!["runtime_crypto_sffi_v2_impl.h".to_string()];
    let mut seen = Vec::new();
    while let Some(header) = pending.pop() {
        assert!(list.contains(&format!("\"{header}\",")), "{header} is not a cache input");
        for line in fs::read_to_string(runtime.join(&header)).unwrap().lines() {
            if let Some(rest) = line.trim().strip_prefix("#include \"") {
                let name = rest.split('"').next().unwrap().to_string();
                if !seen.contains(&name) && name != header {
                    pending.push(name);
                }
            }
        }
        seen.push(header);
    }
    assert!(seen.len() >= 2, "only {seen:?} checked");
}

/// Bug: `seed_native_mut_reference_to_aliased_struct_stops_2026-12-25`
/// The import map decides each `&mut` parameter's kind in the callee's own
/// module, so type aliases (including chained aliases, array aliases, and
/// imported/re-exported aliases) and colliding struct/class names across
/// modules resolve accurately without relying on a flat bare-name table.
#[test]
fn build_import_map_resolves_borrowed_param_kind_in_callee_module() {
    use crate::hir::lower::BorrowedParam;

    let temp = tempfile::tempdir().unwrap();
    let src = temp.path().join("src");
    fs::create_dir_all(&src).unwrap();

    let mod_a = src.join("mod_a.spl");
    let mod_b = src.join("mod_b.spl");
    let mod_c = src.join("mod_c.spl");
    let facade = src.join("facade.spl");

    let mod_a_src = r#"
pub struct Slot:
    n: i64

pub struct Item:
    v: i64

pub type P = Slot
pub type Q = P
pub type IntList = [i64]

pub fn turn_alias(s: &mut P):
    s = Slot(n: s.n + 1)

pub fn turn_chain(s: &mut Q):
    s = Slot(n: s.n + 2)

pub fn push_alias(xs: &mut IntList):
    xs.push(1)

pub fn turn_item_struct(it: &mut Item):
    it = Item(v: it.v + 1)
"#;
    let mod_b_src = r#"
pub class Item:
    v: i64

pub type C = Item

pub fn turn_item_class(it: &mut Item):
    it = Item(v: it.v + 1)

pub fn turn_class_alias(it: &mut C):
    it = Item(v: it.v + 1)
"#;
    let facade_src = "export use mod_a.{P}\n";
    let mod_c_src = r#"
use mod_a.{Slot as LocalSlot}
use facade.{P}

pub fn turn_imported_alias(s: &mut LocalSlot):
    s.n = s.n + 1

pub fn turn_facade_alias(s: &mut P):
    s.n = s.n + 1
"#;

    fs::write(&mod_a, mod_a_src).unwrap();
    fs::write(&mod_b, mod_b_src).unwrap();
    fs::write(&facade, facade_src).unwrap();
    fs::write(&mod_c, mod_c_src).unwrap();

    let file_sources = vec![
        (mod_a, mod_a_src.to_string()),
        (mod_b, mod_b_src.to_string()),
        (facade, facade_src.to_string()),
        (mod_c, mod_c_src.to_string()),
    ];
    let result = super::imports::build_import_map(&file_sources, &[src.clone()], &src);

    assert_eq!(
        result.borrowed_params.functions.get("mod_a__turn_alias"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_a__turn_chain"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_a__push_alias"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_a__turn_item_struct"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_b__turn_item_class"),
        Some(&vec![Some(BorrowedParam::WriteBack)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_b__turn_class_alias"),
        Some(&vec![Some(BorrowedParam::WriteBack)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_c__turn_imported_alias"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
    assert_eq!(
        result.borrowed_params.functions.get("mod_c__turn_facade_alias"),
        Some(&vec![Some(BorrowedParam::InPlace)])
    );
}

#[test]
fn two_star_imports_of_one_function_are_rejected_and_precedence_rules_hold() {
    let temp = tempfile::tempdir().unwrap();
    let project_root = temp.path().join("proj");
    let src = project_root.join("src");
    fs::create_dir_all(&src).unwrap();

    let nodes_path = src.join("nodes.spl");
    let other_path = src.join("other.spl");
    let plain_path = src.join("plain.spl");
    let facade_path = src.join("nodes_facade.spl");

    let nodes_src = "pub fn owner_len() -> i64:\n    10\npub fn only_nodes() -> i64:\n    7\n";
    let other_src = "pub fn owner_len() -> i64:\n    20\n";
    let plain_src = "fn owner_len() -> i64:\n    30\n";
    let facade_src = "export use nodes.{owner_len}\n";

    fs::write(&nodes_path, nodes_src).unwrap();
    fs::write(&other_path, other_src).unwrap();
    fs::write(&plain_path, plain_src).unwrap();
    fs::write(&facade_path, facade_src).unwrap();

    let file_sources = vec![
        (nodes_path.clone(), nodes_src.to_string()),
        (other_path.clone(), other_src.to_string()),
        (plain_path.clone(), plain_src.to_string()),
        (facade_path.clone(), facade_src.to_string()),
    ];
    let imports = super::imports::build_import_map(&file_sources, &[src.clone()], &src);
    let mod_imports = ModuleImports {
        inherited_default_symbols: std::sync::Arc::new(imports.inherited_default_symbols.clone()),
        import_map: std::sync::Arc::new(imports.map.clone()),
        ambiguous_names: std::sync::Arc::new(imports.ambiguous.clone()),
        runtime_shadow_exports: std::sync::Arc::new(imports.runtime_shadow_exports.clone()),
        all_mangled: std::sync::Arc::new(imports.all_mangled.clone()),
        re_exports: std::sync::Arc::new(imports.re_exports.clone()),
        trait_impls: std::sync::Arc::new(imports.trait_impls.clone()),
        trait_method_names: std::sync::Arc::new(imports.trait_method_names.clone()),
        vtable_type_owners: std::sync::Arc::new(imports.vtable_type_owners.clone()),
        vtable_symbols: std::sync::Arc::new(imports.vtable_symbols.clone()),
        vtable_trait_redirects: std::sync::Arc::new(imports.vtable_trait_redirects.clone()),
        struct_defs: std::sync::Arc::new(imports.struct_defs.clone()),
        unique_struct_owners: std::sync::Arc::new(imports.unique_struct_owners.clone()),
        struct_module_owners: std::sync::Arc::new(imports.struct_module_owners.clone()),
        duplicate_struct_defs: std::sync::Arc::new(imports.duplicate_struct_defs.clone()),
        enum_defs: std::sync::Arc::new(imports.enum_defs.clone()),
        duplicate_enum_names: std::sync::Arc::new(imports.duplicate_enum_names.clone()),
        enum_runtime_names: std::sync::Arc::new(imports.enum_runtime_names.clone()),
        data_exports: std::sync::Arc::new(imports.data_exports.clone()),
        global_data_symbols: std::sync::Arc::new(imports.global_data_symbols.clone()),
        free_fn_symbols: std::sync::Arc::new(imports.free_fn_symbols.clone()),
        public_fn_symbols: std::sync::Arc::new(imports.public_fn_symbols.clone()),
        fn_arities: std::sync::Arc::new(imports.fn_arities.clone()),
        fn_return_types: std::sync::Arc::new(imports.fn_return_types.clone()),
        borrowed_params: std::sync::Arc::new(imports.borrowed_params),
        readonly_params: std::sync::Arc::new(imports.readonly_params.clone()),
        method_param_defaults: std::sync::Arc::new(imports.method_param_defaults.clone()),
        struct_field_defaults: std::sync::Arc::new(imports.struct_field_defaults.clone()),
        populate_global_struct_defs: true,
        populate_global_enum_defs: true,
    };

    let compile_case = |filename: &str, body: &str| -> Result<Vec<u8>, String> {
        let path = src.join(filename);
        fs::write(&path, body).unwrap();
        super::compiler::compile_file_to_object(
            body,
            &path,
            &project_root,
            &src,
            &src,
            &[src.clone()],
            false,
            "cranelift",
            crate::optimizations::NativeOptimizationLevel::None,
            true,
            &mod_imports,
            &None,
            &None,
        )
    };

    // 1. Two star imports bringing distinct definitions of `owner_len`: refused in BOTH orders.
    for (idx, order) in [
        "use nodes.*\nuse other.*\nfn main() -> i64:\n    owner_len()\n",
        "use other.*\nuse nodes.*\nfn main() -> i64:\n    owner_len()\n",
    ]
    .iter()
    .enumerate()
    {
        let err = compile_case(&format!("ambig_{idx}.spl"), order)
            .expect_err("two star imports of distinct `owner_len` must be refused");
        assert!(err.contains("ambiguous call to `owner_len`"), "got: {err}");
    }

    // 2. Unused ambiguous name is allowed.
    compile_case(
        "unused_ok.spl",
        "use nodes.*\nuse other.*\nfn main() -> i64:\n    only_nodes()\n",
    )
    .expect("unused ambiguous glob function must compile");

    // 3. Caller's own function takes precedence over both star imports.
    compile_case(
        "own_wins.spl",
        "use nodes.*\nuse other.*\nfn owner_len() -> i64:\n    99\nfn main() -> i64:\n    owner_len()\n",
    )
    .expect("own function must beat ambiguous star imports");

    // 4. Explicit named import beats star imports regardless of order.
    for (idx, body) in [
        "use nodes.{owner_len}\nuse other.*\nfn main() -> i64:\n    owner_len()\n",
        "use other.*\nuse nodes.{owner_len}\nfn main() -> i64:\n    owner_len()\n",
    ]
    .iter()
    .enumerate()
    {
        let ast = simple_parser::Parser::new(body).parse().unwrap();
        let (use_map, ambig) = super::imports::build_use_map_with_glob_ambiguities(
            &ast,
            &imports.all_mangled,
            &imports.re_exports,
            &imports.free_fn_symbols,
            &imports.public_fn_symbols,
            &imports.global_data_symbols,
        );
        assert_eq!(use_map.get("owner_len").map(String::as_str), Some("nodes__owner_len"));
        assert!(!ambig.contains_key("owner_len"));
        compile_case(&format!("explicit_wins_{idx}.spl"), body).expect("explicit import must resolve ambiguity");
    }

    // 5. Two routes to the same definition (direct + re-export facade) are not ambiguous.
    for (idx, body) in [
        "use nodes.*\nuse nodes_facade.*\nfn main() -> i64:\n    owner_len()\n",
        "use nodes_facade.*\nuse nodes.*\nfn main() -> i64:\n    owner_len()\n",
    ]
    .iter()
    .enumerate()
    {
        let ast = simple_parser::Parser::new(body).parse().unwrap();
        let (use_map, ambig) = super::imports::build_use_map_with_glob_ambiguities(
            &ast,
            &imports.all_mangled,
            &imports.re_exports,
            &imports.free_fn_symbols,
            &imports.public_fn_symbols,
            &imports.global_data_symbols,
        );
        assert_eq!(use_map.get("owner_len").map(String::as_str), Some("nodes__owner_len"));
        assert!(!ambig.contains_key("owner_len"));
        compile_case(&format!("same_def_{idx}.spl"), body).expect("same definition via two routes must compile");
    }

    // 6. `pub fn` beats non-`pub fn` across two star imports in either order.
    for (idx, body) in [
        "use nodes.*\nuse plain.*\nfn main() -> i64:\n    owner_len()\n",
        "use plain.*\nuse nodes.*\nfn main() -> i64:\n    owner_len()\n",
    ]
    .iter()
    .enumerate()
    {
        let ast = simple_parser::Parser::new(body).parse().unwrap();
        let (use_map, ambig) = super::imports::build_use_map_with_glob_ambiguities(
            &ast,
            &imports.all_mangled,
            &imports.re_exports,
            &imports.free_fn_symbols,
            &imports.public_fn_symbols,
            &imports.global_data_symbols,
        );
        assert_eq!(use_map.get("owner_len").map(String::as_str), Some("nodes__owner_len"));
        assert!(!ambig.contains_key("owner_len"));
        compile_case(&format!("pub_wins_{idx}.spl"), body).expect("pub fn must beat non-pub fn");
    }
}

#[test]
fn private_glob_import_single_provider_data_binds_use_map_without_functions() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().canonicalize().unwrap();
    let src_root = root.join("project/src");
    let app_root = src_root.join("app");
    std::fs::create_dir_all(&app_root).unwrap();

    let owner_path = app_root.join("owner.spl");
    let unrelated_path = app_root.join("unrelated.spl");
    let facade_path = app_root.join("facade.spl");
    let filler_path = app_root.join("filler.spl");
    let facade_filler_path = app_root.join("facade_filler.spl");
    let ambig_path = app_root.join("ambig.spl");

    std::fs::write(
        &owner_path,
        "var _tab: Dict<text, i64> = {}\nstruct _Hidden:\n    x: i64\nfn _secret() -> i64:\n    1\npub fn owner_ok() -> i64:\n    _tab.len()\n",
    )
    .unwrap();
    std::fs::write(
        &unrelated_path,
        "var _tab: Dict<text, i64> = {}\npub fn other_ok() -> i64:\n    _tab.len()\n",
    )
    .unwrap();
    std::fs::write(&facade_path, "export use app.owner.*\n").unwrap();
    std::fs::write(
        &filler_path,
        "use app.owner.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
    )
    .unwrap();
    std::fs::write(
        &facade_filler_path,
        "use app.facade.*\npub fn fill():\n    _tab = {}\n    _tab[\"a\"] = 1\n",
    )
    .unwrap();
    std::fs::write(
        &ambig_path,
        "use app.owner.*\nuse app.unrelated.*\npub fn both() -> i64:\n    owner_ok() + other_ok()\n",
    )
    .unwrap();

    let file_sources = [
        &owner_path,
        &unrelated_path,
        &facade_path,
        &filler_path,
        &facade_filler_path,
        &ambig_path,
    ]
    .into_iter()
    .map(|path| (path.clone(), std::fs::read_to_string(path).unwrap()))
    .collect::<Vec<_>>();
    let result = super::imports::build_import_map(&file_sources, std::slice::from_ref(&src_root), &src_root);

    // `_tab` is globally ambiguous because both `owner` and `unrelated` define it.
    assert!(result.ambiguous.contains("_tab"));
    assert!(!result.map.contains_key("_tab"));

    let expected_owner_tab = format!("{}___tab", module_prefix_from_path(&owner_path, &src_root));
    let hidden_type_sym = format!("{}___Hidden", module_prefix_from_path(&owner_path, &src_root));
    assert!(result.global_data_symbols.contains(&expected_owner_tab));
    assert!(
        !result.global_data_symbols.contains(&hidden_type_sym),
        "private struct type metadata must never enter global_data_symbols"
    );

    // Single-provider glob import binds `_tab` data export but never `_secret` fn or `_Hidden` struct.
    let filler_ast = simple_parser::Parser::new(&std::fs::read_to_string(&filler_path).unwrap())
        .parse()
        .unwrap();
    let (filler_use, _) = super::imports::build_use_map_with_glob_ambiguities(
        &filler_ast,
        &result.all_mangled,
        &result.re_exports,
        &result.free_fn_symbols,
        &result.public_fn_symbols,
        &result.global_data_symbols,
    );
    assert_eq!(filler_use.get("_tab"), Some(&expected_owner_tab));
    assert!(!filler_use.contains_key("_secret"));
    assert!(!filler_use.contains_key("_Hidden"));

    // 1-hop `export use` facade forwards single-provider `_tab` data export too, never `_Hidden`.
    let facade_ast = simple_parser::Parser::new(&std::fs::read_to_string(&facade_filler_path).unwrap())
        .parse()
        .unwrap();
    let (facade_use, _) = super::imports::build_use_map_with_glob_ambiguities(
        &facade_ast,
        &result.all_mangled,
        &result.re_exports,
        &result.free_fn_symbols,
        &result.public_fn_symbols,
        &result.global_data_symbols,
    );
    assert_eq!(facade_use.get("_tab"), Some(&expected_owner_tab));
    assert!(!facade_use.contains_key("_secret"));
    assert!(!facade_use.contains_key("_Hidden"));

    // Multi-provider glob import leaves `_tab` out of `use_map` (fail-closed).
    let ambig_ast = simple_parser::Parser::new(&std::fs::read_to_string(&ambig_path).unwrap())
        .parse()
        .unwrap();
    let (ambig_use, _) = super::imports::build_use_map_with_glob_ambiguities(
        &ambig_ast,
        &result.all_mangled,
        &result.re_exports,
        &result.free_fn_symbols,
        &result.public_fn_symbols,
        &result.global_data_symbols,
    );
    assert!(!ambig_use.contains_key("_tab"));
}
