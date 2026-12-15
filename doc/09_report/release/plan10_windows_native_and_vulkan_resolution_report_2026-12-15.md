# Plan 10 Final Resolution Report — Windows Native & Host-Anchored GPU/Vulkan Resolution (2026-12-15)

- **Baseline Pin:** `release/1.0.0` @ `9cb5cd1f775ece0c23849bf61f3c0f16b70c6ff9` / synchronized baseline `d76bcb30f138cd9d5e224712c0f5d9b5a31bf112`
- **Completed Through:** Wave `P10-W4` merged commit `225e1a6333ec4d7f76899fb5c274ce4697709095` (`PR #17556`), plus Wave `P10-W5` finalization
- **Cohort Scope:** `41` records total — `29` target records (`7` open bugs, `18` `verification_pending` bugs, `1` `verification_pending` TODO, `3` other verification TODOs) plus `12` prerequisite Dependency records
- **Premature Closures:** `0` (`41/41` records upgraded to `confidence=reviewed` with v2 `*_classification`, `*_blockers`, and verified `bug_acceptance_receipts` where passing checks executed)

## Host Hardware & Toolchain Profile

- **Physical Host:** `windows-x86_64`, display mode `2560 x 1440 @ 60 Hz`
- **Display Adapter:** `NVIDIA GeForce GT 705` (Fermi `GF119`, driver `23.21.13.9135`)
- **Vulkan ICD Status:** `0` hardware Vulkan ICDs (`vkEnumeratePhysicalDevices` returned `ERROR_INITIALIZATION_FAILED`); no AMD GPU, no Intel Gen12 GPU, no physical 8K sink, and no Linux X11/Wayland WM
- **Compilers & Runtimes:** `llvm-mingw-20260922-ucrt-x86_64` (`x86_64-w64-mingw32-clang`, `armv7-w64-mingw32-clang`, `i686-w64-mingw32-clang`), `llvm-msvc-23.1.1` `clang-cl.exe`, P3 MSVC `simple-stage3-1.0.0-rc.75-windows-x86_64-msvc.exe` (`c6a67125d50e`), deployed P4 MSVC `bin/release/x86_64-pc-windows-msvc/simple.exe` (`rc.71` pre-Dec-14 `8d226d6a95bd`), and Rust bootstrap seed `seed-head-3c097fbc\simple.exe` (`3c097fbc2aa6eb28acdd24d14a2aea245a132183`); `bin/release/x86_64-pc-windows-gnu/simple.exe` is absent on this host

## Landed Wave PR Ledger (`release/1.0.0`)

| Wave | Scope | PR | Merge Commit | Receipt / Artifact |
|---|---|---|---|---|
| `P10-W0` | Host replan, 41-record inventory, v2 candidate triage | `#17470` | `af333ecd6e911e80386cddc0b4bf0a882b2bd184` | `doc/03_plan/release/1.0.0/plan10_windows_native_host_replan_2026-12-15.md` |
| `P10-W1` | 6 GPU/display records (`setup-gui-web-2d-vulkan-env.ps1` fail-closed fix) | `#17490` | `43c8fd56d1a8828587443853154f58abca7f1891` | `doc/09_report/release/plan10_w1_vulkan_display_host_receipts_2026-12-15.md` |
| `P10-W2` | 9 P1 Windows bugs + `todo:931` (`runtime_backend_plugin.c` UCRT `memcpy` fix, WinHTTP/long-path C selfchecks) | `#17528` | `6c1e2e2c5a9956f210b06627c62b2f7b81c709df` | `doc/09_report/release/plan10_w2_windows_p1_receipts_2026-12-15.md` |
| `P10-W3` | 4 P2 open bugs (MSVC `clang-cl` 6-case VEH trampoline selfcheck, CU-015 specs, LLVM activation sync) | `#17550` | `185effdc771ec5da12198d4f0c70c10c2765a867` | `doc/09_report/release/plan10_w3_windows_p2_fixes_receipts_2026-12-15.md` |
| `P10-W4` | 7 P2 `verification_pending` bugs + `todo:1156` / `todo:1220` / `todo:1098` (core-C env snapshot `20/20` & `8/8`) | `#17556` | `225e1a6333ec4d7f76899fb5c274ce4697709095` | `doc/09_report/release/plan10_w4_windows_p2_verify_receipts_2026-12-15.md` |
| `P10-W5` | 11 prerequisite dependencies audited (`todo:919` active claim preserved) + inventory & report rollup | `work/plan10-w5-prereq-audit-final-report-20261215` | `HEAD` (W5 PR) | `doc/09_report/release/plan10_windows_native_and_vulkan_resolution_report_2026-12-15.md` |

## Surgical Source Fixes & Verification Artifacts Landed

1. **`scripts/setup/setup-gui-web-2d-vulkan-env.ps1` (`P10-W1` / `#17490`):** Enforced fail-closed `vulkaninfo` device-enumeration verification so 0-ICD hosts (`GT 705`) cannot silently pass Vulkan WSI setup.
2. **`src/runtime/runtime_backend_plugin.c` (`P10-W2` / `#17528`):** Replaced deprecated `strcpy` calls with `memcpy` for UCRT `-Werror,-Wdeprecated-declarations`; `sh test/01_unit/compiler/backend_plugin/backend_plugin_v1_windows_bridge_test.shs` passed (`exit 0`), alongside `dynamic_real_descriptor_spec.spl` (`2/2`), `dynamic_aot_admitted_parity_spec.spl` (`3/3`), and `dynamic_loader_spec.spl` (`7/7`).
3. **Core-C & Runtime Win32 Selfchecks (`P10-W2`–`P10-W4`):**
   - `rt_windows_file_publish_selfcheck.c`: `cases=5 checks=97 failures=0`; `windows_long_path_publish_noreplace_spec.spl` `3/3` PASS.
   - `rt_http_winhttp_loopback_selfcheck.c`: `rt_http_winhttp_loopback_selfcheck: PASS`; `windows_core_http_client_provider_spec.spl` `3/3` PASS.
   - `jit_sandbox_trampoline.c` (`clang-cl 23.1.1 /std:c11 /Od`): `PASS trampoline_msvc_selfcheck: 6 cases` + CU-015 specs `test/02_integration/compiler/jit_sandbox_windows_veh_fault_guard_reproducer_spec.spl` & `jit_sandbox_windows_veh_fault_guard_prevention_spec.spl` + manuals (`92/100`, `0` blockers).
   - `rt_windows_env_snapshot_selfcheck.c` (`x86_64-w64-mingw32-clang` 23-file core-C build): `windows_env_snapshot: PASS (20 checks, 0 failures)` and `--failures` `windows_env_snapshot_failures: PASS (8 checks, 0 failures)`; `windows_env_snapshot_explicit_empty_spec.spl` `4/4` PASS.
4. **SPipe Gate Specs & Manuals:**
   - `test/03_system/check/plan10_windows_host_vulkan_replan_inventory_spec.spl` + manual
   - `test/03_system/check/plan10_w2_windows_p1_gate_receipts_spec.spl` + manual (`2/2` PASS, `90/100`, `0` blockers)
   - `test/03_system/check/plan10_w4_windows_p2_gate_receipts_spec.spl` + manual (`2/2` PASS, `90/100`, `0` blockers)
   - `doc/06_spec` holds `0` executable `*_spec.spl` files.

## Merged Bug DB Snapshot (`sh scripts/check/bug-db-shard.shs count` at `225e1a6333ec`)

- **Closed:** `2689` (`1` Important, `36` P0, `639` P1, `1024` P2, `988` P3, `1` P4)
- **Unresolved:** `866` (`1` Important `verification_pending`; `7` P0 `verification_pending`; `1` P1 `deferred`, `5` P1 `fix-implemented-verification-pending`, `12` P1 `open`, `171` P1 `verification_pending`; `2` P2 `blocked`, `2` P2 `fix-implemented-verification-pending`, `67` P2 `open`, `312` P2 `verification_pending`; `7` P3 `blocked`, `149` P3 `open`, `130` P3 `verification_pending`)

## Final 41-Record Ledger & Operator Handoff Queues

- **Status transition executed:** `bug:windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` moved `open` -> `verification_pending` (`P10-W3` / `#17550`) after selftest (`4/4`), live GNU-first `llvm-toolchain-env.shs`, and `llvm_env_mingw_precedence_spec.spl` (`3/3`) passed.
- **No premature closures:** All remaining `40` records retained their non-terminal status (`verification_pending` / `open` / `blocked`), with all `41/41` upgraded from `candidate` to `reviewed` and bound to exact `*_blockers`:
  - **Physical GPU / Display Lab Queue (`6` records, `P10-W1`):** `bug:engine2d_vulkan_swapchain_registry_disconnect_2026-08-11`, `bug:engine2d_vulkan_physical_display_8k_gate_2026-08-12`, `bug:engine2d_vulkan_window_8k_gate_is_device_present_proxy_2026-08-31`, `todo:1327` -> physical Vulkan-capable GPU + physical 8K sink (`xrandr`/Win32 8K); `bug:cmdstream_boundary_no_intel_gpu_on_capture_host_2026-08-11` -> Intel Gen12 adapter; `bug:hosted_wm_glyph_oracle_uncalibratable_2026-08-01` -> Linux X11/Wayland hosted WM.
  - **Windows GNU Stage 2–4 Bootstrap & P4 Deployment Queue (`20` records across `P10-W2` / `P10-W4` / `P10-W5`):** `todo:919`, `todo:1136`, `todo:931`, `todo:1370`, `9` W2 P1 bugs (`P10-W2`), `6` W4 P2 bugs (`P10-W4`: `armv7`, `bootstrap-builder-owner-native-string-methods`, `windows_extern_census_symbol_sources`, `windows_stage_runnable_pe_admission`, `native_build_inprocess_link_access_violation`, `windows_env_snapshot_drops_explicit_empty`), and `windows_llvm_activation_msvc_clang_shadows_llvm_mingw_i686_2026-11-22` (`P10-W3` release lane confirmation). Active claim `antigravity-win-rel100-736605f6` on `todo:919` was preserved untouched.
  - **Quiet-Host MSVC / Performance / Observer Queue (`4` records across `P10-W3` / `P10-W5`):** `bug:jit_sandbox_native_windows_fault_guard_stub_aborts_test_process_2026-12-13` (quiet MSVC `>40 GiB` RAM headroom for `cargo test`), `bug:windows_bug_shard_owner_check_perf_2026_12_07` (quiet-host `xxhsum` timing vs Lane A budget), `bug:native_build_coordinator_silent_death_before_link_windows_2026-12-14` (`todo:1278` full 1713-module observer run), and `bug:windows_mcp_native_build_blocked_at_hir_entry_2026-09-01` (32-worker HIR contention / process-shared AST).
  - **Owner Decision / External Host / Policy Queues (`11` records across `P10-W4` / `P10-W5`):** `todo:1220` (owner decision on 11 Win32 CLI symbols), `todo:1156` (Windows rebuilt seed/CLI path-duality acceptance), `todo:1098` (enrolled SSH server `todo:457`), `todo:1152` (native Windows Caret `smux_send_text` run), `todo:1245` (multi-drive Windows MSVC retention CI runner), `todo:986` (WSL `ubuntu-p2` filesystem recovery), `todo:1470` (Windows+BSD shard refusal simulation), `todo:344` (`todo:341` container gate), `todo:332` (Windows Job Object qualification host), `todo:475` (Windows single-file `simple check` std tooling parity), and `bug:windows_unresolved_runtime_guard_ignores_pe_import_owners_2026-11-07` (`Restricted` PowerShell ExecutionPolicy on `.ps1` selftest + full PE symbol artifact).
  - **Total Partition Check:** `6 + 20 + 4 + 11 = 41` records (`100%` of Plan 10 cohort; `0` closures).
