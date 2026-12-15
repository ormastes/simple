# Plan 10: Simple `release/1.0.0` — Windows Native & Host-Anchored GPU/Vulkan Resolution

> **Saved Plan Baseline:** `ormastes/simple`, `release/1.0.0` @ `d76bcb30f138cd9d5e224712c0f5d9b5a31bf112` (synced 2026-12-15 KST)
> **Host Replan:** [plan10_windows_native_host_replan_2026-12-15.md](plan10_windows_native_host_replan_2026-12-15.md)
> **Master Plan Linkage:** [unresolved_todo_bug_resolution_plan_2026-12-11.md](unresolved_todo_bug_resolution_plan_2026-12-11.md)
> **Machine Inventory:** [plan10_windows_native_inventory_2026-12-15.sdn](plan10_windows_native_inventory_2026-12-15.sdn)
> **Sibling Plans:** [Plan 2](plan2_p0_p1_release_priority_parallel_2026-12-11.md) · [Plan 3](plan3_special_environment_bootstrap_2026-12-11.md) · [Plan 4](plan4_common_bootstrap_linux_plan_2026-12-11.md) · [Plan 5](plan5_windows_two_lane_execution_2026-12-12.md) · [macOS](macos_two_lane_execution_plan_2026-12-12.md) · [Plan 7](plan7_phase3_tool_bugfix_verification_closure_2026-12-14.md) · [Plan 8](plan8_compiler_interpreter_verification_completion_2026-12-14.md) · [Plan 9](plan9_unclassified_records_classify_route_resolve_2026-12-15.md)

**Pinned cohort:** 29 target records (`7 open bugs`, `18 bugs awaiting verification`, `1 TODO awaiting verification`, `3 other verification TODOs`) + `12` prerequisites outside the cohort = **41 distinct records** (`26 bugs + 15 todos`).

## Scope and Cohort Partition

| Queue | Open bugs | Bugs awaiting verification | TODOs awaiting verification | Other verification TODOs | Prerequisites outside cohort | Total |
|---|---:|---:|---:|---:|---:|---:|
| Windows candidate | 4 | 7 | 0 | 1 | 8 | 20 |
| Windows / exact ABI and target | 1 | 8 | 0 | 0 | 0 | 9 |
| Native Windows | 0 | 0 | 0 | 1 | 2 | 3 |
| windows native | 0 | 0 | 1 | 1 | 1 | 3 |
| Intel Gen12 · retain vendor fixture | 0 | 1 | 0 | 0 | 0 | 1 |
| Linux hosted WM · glyph/display fixture | 1 | 0 | 0 | 0 | 0 | 1 |
| Physical 8K · host and display gate | 1 | 0 | 0 | 0 | 0 | 1 |
| Physical 8K · no proxy or headless pass | 0 | 1 | 0 | 0 | 0 | 1 |
| Specific GPU/display; select actual fixture | 0 | 0 | 0 | 0 | 1 | 1 |
| Vulkan swapchain · Windows AMD candidate | 0 | 1 | 0 | 0 | 0 | 1 |
| **Total** | **7** | **18** | **1** | **3** | **12** | **41** |

## Shared Execution and Closure Rules

1. **Refresh and claim correctly.** Re-read merged Bug DB and canonical TODO DB, original report/spec, active claims, and PRs before starting. Retain one lead per tracker/ID. Claim `open` bugs via `scripts/check/bug-claim.shs show <id> --intent for_fixing --session plan10-win-20261215` before editing source.
2. **Use the right producer.** Consume existing qualified producers (`rc.75` P3 MSVC `native-build`, `rc.71` P4 MSVC `full_cli`, or P1 Rust seed strictly for diagnostic/SSpec runs when permitted). Check source-commit ancestry before attributing post-build fixes to an older producer. Never substitute P1 seed execution for Stage 2/3/4 acceptance.
3. **Open bug -> fix and link verification.** Confirm the defect and owner, implement only the minimal root fix, attach reproducer and prevention SPipe specs (`close_evidence reproducer=... prevention=...`), and synchronize `Status:` in any corresponding `doc/08_tracking/bug/<id>.md`.
4. **Waiting verification -> run missing acceptance, not implementation.** Preserve `HOLD` rows (`todo:1156`, `todo:1220`, `todo:931`, `todo:1098`) and active claims (`todo:919`) without unauthorized feature expansion.
5. **Require original hardware and evidence.** Enumeration alone, CPU/software rendering, D3D instead of Vulkan, Xvfb/headless, and silent fallback are **not** closure proof for Vulkan WSI, physical 8K, Intel Gen12, or native Linux WM records.
6. **Preserve budgets and honest remainder.** Keep native vs. emulated measurements separate; unknown remains `unknown`; report exact terminal, `verification_pending`, `open`, `blocked/hold`, and transferred counts after every wave.

## Exact 41-Record Register

| Wave | ID | Priority | DB State (pin) | Queue | Component (v2) | Owner Ref |
|---|---|---:|---|---|---|---|
| `P10-W1` | `bug:engine2d_vulkan_swapchain_registry_disconnect_2026-08-11` | P3 | `verification_pending` | Vulkan swapchain · Windows AMD candidate | `app_lib.ui` | `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl` |
| `P10-W1` | `bug:engine2d_vulkan_physical_display_8k_gate_2026-08-12` | P2 | `open` | Physical 8K · host and display gate | `infrastructure.ci` | `scripts/check/check-engine2d-vulkan-window-8k.shs` |
| `P10-W1` | `bug:engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31` | P3 | `verification_pending` | Physical 8K · no proxy or headless pass | `infrastructure.ci` | `scripts/check/check-engine2d-vulkan-window-8k.shs` |
| `P10-W1` | `bug:cmdstream_boundary_no_intel_gpu_on_capture_host_2026-08-11` | P3 | `verification_pending` | Intel Gen12 · retain vendor fixture | `simpleos.driver` | `src/os/drivers/gpu/board_vulkan/backend_intel_gen12.spl` |
| `P10-W1` | `bug:hosted_wm_glyph_oracle_uncalibratable_2026-08-01` | P2 | `open` | Linux hosted WM · glyph/display fixture | `infrastructure.ci` | `scripts/check/check-linux-hosted-wm-live-window-evidence.shs` |
| `P10-W1` | `todo:1327` | P2 | `open` (Dependency) | Specific GPU/display; select actual fixture | `infrastructure.ci` | `scripts/check/check-engine2d-vulkan-window-8k.shs` |
| `P10-W2` | `bug:windows_materialized_consumer_head_inventory_bound_2026-11-08` | P1 | `verification_pending` | Windows / exact ABI and target | `infrastructure.ci` | `scripts/check/lib/bootstrap-stage3/authority.shs` |
| `P10-W2` | `bug:windows_native_checkout_symlinks_materializer_contract_2026_10_12` | P1 | `verification_pending` | Windows / exact ABI and target | `infrastructure.ci` | `scripts/setup/materialize-symlinks-windows.shs` |
| `P10-W2` | `bug:windows_production_dynamic_backend_provider_incomplete_2026-10-05` | P1 | `open` | Windows / exact ABI and target | `runtime.abi_sffi` | `src/runtime/runtime_backend_plugin.c` |
| `P10-W2` | `bug:windows_runtime_file_publish_noreplace_long_path_2026-09-14` | P1 | `verification_pending` | Windows / exact ABI and target | `runtime.abi_sffi` | `src/runtime/runtime.c` |
| `P10-W2` | `bug:BUG-WIN-HIR-WORKER-DIAGNOSTICS-20261010` | P1 | `verification_pending` | Windows candidate | `toolchain.cli` | `src/app/cli/native_build_main.spl` |
| `P10-W2` | `bug:bootstrap_rust_toolchain_sysroot_resolution_2026-09-08` | P1 | `verification_pending` | Windows candidate | `infrastructure.ci` | `scripts/check/lib/bootstrap-stage3/authority.shs` |
| `P10-W2` | `bug:msvc_multidrive_retention_loses_stage2_evidence_2026_11_30` | P1 | `fix-implemented-verification-pending` | Windows candidate | `infrastructure.ci` | `.github/workflows/windows-build.yml` |
| `P10-W2` | `bug:windows_bootstrap_cmp_authority_missing` | P1 | `verification_pending` | Windows candidate | `infrastructure.ci` | `scripts/check/lib/bootstrap-stage3/authority.shs` |
| `P10-W2` | `bug:windows_core_http_client_unavailable_2026_10_27` | P1 | `verification_pending` | Windows candidate | `runtime.abi_sffi` | `src/runtime/runtime_native.c` |
| `P10-W2` | `todo:931` | P1 | `blocked` | Windows candidate | `testing.test_runner` | `test/01_unit/bootstrap/todo_acceptance/windows_bootstrap_evidence_spec.spl` |
| `P10-W3` | `bug:jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` | P2 | `open` | Windows candidate | `toolchain.bootstrap_seed` | `src/compiler_rust/compiler/csrc/jit_sandbox_trampoline.c` |
| `P10-W3` | `bug:windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` | P2 | `open` | Windows candidate | `toolchain.bootstrap_seed` | `scripts/setup/llvm-toolchain-env.shs` |
| `P10-W3` | `bug:windows_bug_shard_owner_check_perf_2026_12_07` | P2 | `open` | Windows candidate | `infrastructure.ci` | `scripts/check/bug-db-shard.shs` |
| `P10-W3` | `bug:native_build_coordinator_silent_death_before_link_windows_2026-12-14` | P2 | `open` | Windows candidate | `toolchain.cli` | `src/app/cli/native_build_main.spl` |
| `P10-W4` | `bug:armv7_windows_backend_plugin_target_rejected_2026_10_26` | P2 | `verification_pending` | Windows / exact ABI and target | `compiler.backend` | `src/compiler/70.backend/backend_plugin/builtin_adapter.spl` |
| `P10-W4` | `bug:bootstrap-builder-owner-native-string-methods-2026-09-30` | P2 | `verification_pending` | Windows / exact ABI and target | `core_lib.io` | `src/lib/nogc_sync_mut/io/windows_process_owner.spl` |
| `P10-W4` | `bug:windows_extern_census_symbol_sources_2026-11-07` | P2 | `verification_pending` | Windows / exact ABI and target | `infrastructure.ci` | `scripts/check/extern-backing-census.shs` |
| `P10-W4` | `bug:windows_stage_runnable_pe_admission_2026-11-07` | P2 | `verification_pending` | Windows / exact ABI and target | `infrastructure.ci` | `scripts/check/check-stage-binaries-runnable.shs` |
| `P10-W4` | `bug:windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07` | P2 | `verification_pending` | Windows / exact ABI and target | `infrastructure.ci` | `scripts/check/check-no-unresolved-runtime-symbols.shs` |
| `P10-W4` | `bug:native_build_inprocess_link_access_violation_2026-11-05` | P2 | `verification_pending` | Windows candidate | `compiler.backend` | `src/compiler/70.backend/backend/runtime_compiler.spl` |
| `P10-W4` | `bug:windows_env_snapshot_drops_explicit_empty_2026_11_10` | P2 | `verification_pending` | Windows candidate | `runtime.abi_sffi` | `src/runtime/runtime_native.c` |
| `P10-W4` | `todo:1156` | P3 | `verification_pending` (HOLD) | windows native | `runtime.abi_sffi` | `src/lib/common/fs/host_path.spl` |
| `P10-W4` | `todo:1220` | P3 | `open` (HOLD) | windows native | `runtime.abi_sffi` | `scripts/check/check-windows-gnu-stage2-symbols.shs` |
| `P10-W4` | `todo:1098` | P3 | `blocked` | Native Windows | `testing.spipe` | `test/03_system/app/orchestrator/feature/caret_desktop_ssh_gateway_spec.spl` |
| `P10-W5` | `todo:1136` | P1 | `blocked` (Dependency) | Native Windows | `toolchain.bootstrap_seed` | `doc/08_tracking/todo/release_1_0_0_bootstrap_benchmark_handover_remaining_2026-12-10.md` |
| `P10-W5` | `todo:986` | P1 | `blocked` (Dependency) | Native Windows | `platform.linux` | `doc/03_plan/release/1.0.0/release_maintenance_phase1_batch1_2026-12-07.md` |
| `P10-W5` | `todo:1245` | P1 | `open` (Dependency) | Windows candidate | `infrastructure.ci` | `.github/workflows/windows-build.yml` |
| `P10-W5` | `todo:919` | P1 | `blocked` (Dependency, claimed) | Windows candidate | `toolchain.cli` | `test/03_system/check/windows_release_1_0_0_native_verification_acceptance_spec.spl` |
| `P10-W5` | `todo:1470` | P2 | `open` (Dependency) | Windows candidate | `testing.spipe` | `scripts/check/bug-db-shard.shs` |
| `P10-W5` | `todo:344` | P2 | `blocked` (Dependency) | Windows candidate | `core_lib.collections` | `doc/08_tracking/todo/profile_switchable_container_platform_qualification_2026-09-28.md` |
| `P10-W5` | `todo:1152` | P2 | `open` (Dependency) | windows native | `developer_tools.caret` | `test/03_system/app/llm_caret/caret_workbench_e2e_spec.spl` |
| `P10-W5` | `bug:windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` | P3 | `blocked` (Dependency) | Windows candidate | `compiler.driver` | `src/compiler/80.driver/driver.spl` |
| `P10-W5` | `todo:1370` | P3 | `open` (Dependency) | Windows candidate | `toolchain.bootstrap_seed` | `doc/08_tracking/bug/db/pipeline_execution_single_file_project_hint_temp_sources_fails_win_2026-12-13.sdn` |
| `P10-W5` | `todo:332` | P3 | `blocked` (Dependency) | Windows candidate | `testing.test_runner` | `doc/08_tracking/todo/simple_build_test_abnormality_windows_job_receipt_2026-08-24.md` |
| `P10-W5` | `todo:475` | P3 | `blocked` (Dependency) | Windows candidate | `toolchain.cli` | `doc/03_plan/platform/container/simple_container_remaining_work.md` |
