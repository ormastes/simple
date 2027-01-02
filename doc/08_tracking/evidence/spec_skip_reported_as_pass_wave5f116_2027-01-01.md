# Evidence: Wave 5F116 Non-OS `test/03_system/` Printed-Skip Burn-Down

- **Bug ID:** `spec_skip_reported_as_pass_2026-11-19` (P2, status remains `open` for remaining OS/QEMU-build and other backlog)
- **Date:** 2027-01-01
- **Branch:** `work/fix-system-spec-printed-skip-wave5f116-20261231`
- **Base Commit (`origin/release/1.0.0`):** `d61852c02f8d938e6e650e6c2b72d8beb455b6d9`
- **Host:** `linux_x86_64`
- **Runner Binary:** `bin/simple` (`sha256: ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
- **Execution Command Pattern:** `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 bin/simple test <spec>`

## Scope and Audit Summary

Audited all non-OS `test/03_system/` specs for printed-skip and silent-return guards (`test/*/os/**` and `src/os/` untouched; `test/01_unit/` and `test/02_integration/` untouched):

1. **Converted 23 non-OS `test/03_system/` spec files:**
   - **101 net-new `skip(exact_title, reason)` + `return` sites** replacing vacuous printed skips (`print "SKIP: ..."`, `print "[skip] ..."`, `print "... skipping ..."`) and silent platform-guard returns (`if not is_macos(): return`, `if not is_windows(): return`, `if not ready(): return`, `if result.is_ok():`).
   - **5 existing mismatched-title `skip(...)` sites normalized** to match the exact enclosing `it` title (`macos_seatbelt_benchmark_v1_spec.spl`: 1, `windows_container_benchmark_v1_spec.spl`: 1, `kv260_simpleos_boot_silicon_spec.spl`: 3) with leftover `print "... SKIP ..."` / vacuous assertions removed and immediate `return` added.
   - **13 post-connect `remote_jit` failure sites converted to real failing assertions** (`expect("<prefix>: ...").to_equal("")`) instead of silent printed skips after a device or simulator had already connected:
     - `test/03_system/feature/app/remote_jit/ghdl_rv32_jit_e2e_spec.spl`: 1 (`simulation failed`)
     - `test/03_system/feature/app/remote_jit/qemu_arm_jit_e2e_spec.spl`: 4 (`manager creation failed` x2, `execution failed` x2)
     - `test/03_system/feature/app/remote_jit/stm32h7_jit_e2e_spec.spl`: 4 (`manager failed` x2, `exec failed` x2)
     - `test/03_system/feature/app/remote_jit/stm32wb_jit_e2e_spec.spl`: 4 (`manager failed` x2, `exec failed` x2)
   - **1 mixed-responsibility example split cleanly:** `test/03_system/app/hardware/feature/riscv_gen2_scalar_control_projection_spec.spl` split into host-only RV32/RV64 VHDL projection compilation (always runs and passes) and external GHDL VHDL-2008 analysis (honestly skips when `ghdl` is absent).

2. **Audited and intentionally left untouched (verified not unconverted `it`-body printed skips):**
   - `test/03_system/tools/daemon_sdk/daemon_sdk_lock_system_spec.spl`, `test/03_system/tools/dap/*` (4 files), `test/03_system/tools/lint/*` (3 files), `test/03_system/tools/lsp/lib_nogc_sync_lsp_spec.spl`: all `it`/`slow_it` bodies were already converted to `skip(...)` in `lane-a44` and `lane-c102`; remaining `print "SKIP: ..."` lines live solely in top-level `_check_release_binary()` / `_check_process_exists_works()` helpers outside examples.
   - `test/03_system/acceptance/*`, `test/03_system/feature/usage/{tensor_interface,vhdl,vulkan}_spec.spl`, `test/03_system/gui/gui_entry_engine2d_virtio_spec.spl`: already invoke `skip(...)` or `pending(...)` + `return`.
   - `test/03_system/gpu_lane/metal_vm_executor_conformance_spec.spl`, `test/03_system/gpu/vulkan_glyph_outline_raster_renderdoc_spec.spl`, `test/03_system/gui/draw_backend_matrix/proc_draw_combo_spec.spl`, `test/03_system/wm/*`: diagnostic/disclosure output or real contract assertions, not vacuous printed skips.
   - SimpleOS baremetal QEMU kernel-building specs (`browser_in_qemu*_spec.spl`, `browser_runtime_in_qemu_spec.spl`, `engine2d_in_qemu_spec.spl`, `js_runtime*_in_qemu_spec.spl`, `engine2d_primitives_spec.spl`, `gui_entry_engine2d_wm_simple_web_spec.spl`, `sys_gui_001/002/006`, `wm_input_qemu_smoke_spec.spl`): require invoking `os.qemu_runner.build_os` / `build_os_with_backend` baremetal kernel compilation, deferred out of this non-build lane so zero HIR/MIR/OBJ builds occur.

## Live Sequential BEFORE vs AFTER Results (23 Modified Specs)

| # | Spec Path | BEFORE (P/F/S) | AFTER (P/F/S) | Notes |
|---|---|---|---|---|
| 1 | `test/03_system/app/container/feature/macos_seatbelt_benchmark_v1_spec.spl` | 3 / 0 / 1 | 0 / 0 / 4 | 3 silent non-Darwin returns converted; 1 mismatched skip title fixed |
| 2 | `test/03_system/app/container/feature/native_macos_app_sandbox_live_spec.spl` | 5 / 0 / 0 | 2 / 0 / 3 | 3 macOS-only examples now skip; 2 host-independent contract tests still pass |
| 3 | `test/03_system/app/container/feature/pure_appcontainer_confinement_v1_spec.spl` | 6 / 0 / 0 | 0 / 0 / 6 | 6 Windows-only examples now skip honestly on Linux |
| 4 | `test/03_system/app/container/feature/windows_container_benchmark_v1_spec.spl` | 2 / 0 / 2 | 0 / 0 / 4 | 2 silent non-Windows returns converted; 1 mismatched skip title fixed |
| 5 | `test/03_system/app/hardware/feature/kv260_simpleos_boot_silicon_spec.spl` | 0 / 0 / 3 | 0 / 0 / 3 | 3 skip titles aligned to exact `it` titles; vacuous post-skip checks removed + `return` |
| 6 | `test/03_system/app/hardware/feature/riscv_gen2_scalar_control_projection_spec.spl` | 1 / 0 / 0 | 1 / 0 / 1 | Split into host-only projection (pass) + GHDL analysis (skip when GHDL absent) |
| 7 | `test/03_system/check/gui_low_res_readability_spec.spl` | 5 / 0 / 0 | 0 / 0 / 5 | 5 evidence.env-gated examples now skip when artifact absent |
| 8 | `test/03_system/feature/app/remote_baremetal/remote_baremetal_qemu_hello_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 | 4 QEMU/GHDL ELF-gated examples converted |
| 9 | `test/03_system/feature/app/remote_jit/ch32v307_jit_e2e_spec.spl` | 5 / 1 / 0 | 0 / 1 / 5 | 11 printed-skip branches converted; 1 real fixture failure preserved |
| 10 | `test/03_system/feature/app/remote_jit/ghdl_rv32_jit_e2e_spec.spl` | 3 / 0 / 0 | 0 / 0 / 3 | 3 GHDL absence skips + 1 post-connect simulation failure assertion |
| 11 | `test/03_system/feature/app/remote_jit/qemu_arm_jit_e2e_spec.spl` | 4 / 0 / 0 | 1 / 0 / 3 | 7 absence/connect skips + 4 post-connect manager/exec failure assertions |
| 12 | `test/03_system/feature/app/remote_jit/qemu_rv32_jit_e2e_spec.spl` | 3 / 0 / 0 | 2 / 0 / 1 | 3 toolchain/ELF skips; 2 host-satisfied examples remain passing |
| 13 | `test/03_system/feature/app/remote_jit/stm32h7_jit_e2e_spec.spl` | 2 / 0 / 2 | 0 / 0 / 4 | 4 absence/connect skips + 4 post-connect manager/exec failure assertions |
| 14 | `test/03_system/feature/app/remote_jit/stm32wb_jit_e2e_spec.spl` | 2 / 0 / 2 | 0 / 0 / 4 | 4 absence/connect skips + 4 post-connect manager/exec failure assertions |
| 15 | `test/03_system/feature/app/remote_jit/trace32_stm32h7_jit_e2e_spec.spl` | 4 / 0 / 0 | 1 / 0 / 3 | 3 TRACE32 absence skips; 1 fixture discovery test remains passing |
| 16 | `test/03_system/feature/app/remote_jit/trace32_stm32wb_jit_e2e_spec.spl` | 4 / 0 / 0 | 1 / 0 / 3 | 3 TRACE32 absence skips; 1 fixture discovery test remains passing |
| 17 | `test/03_system/feature/baremetal/collections_qemu_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 | 4 QEMU/ELF absence skips |
| 18 | `test/03_system/feature/baremetal/compressed_logging_spec.spl` | 5 / 0 / 0 | 0 / 0 / 5 | 5 QEMU/V3-ELF absence skips |
| 19 | `test/03_system/feature/baremetal/ghdl_riscv32_semihost_spec.spl` | 12 / 0 / 1 | 3 / 0 / 10 | 10 GHDL/ELF/ls absence skips; 3 negative/contract examples remain passing |
| 20 | `test/03_system/feature/baremetal/hello_riscv32_semihost_spec.spl` | 11 / 0 / 0 | 0 / 0 / 11 | 11 QEMU/ELF absence skips |
| 21 | `test/03_system/feature/baremetal/scheduler_qemu_spec.spl` | 4 / 0 / 0 | 0 / 0 / 4 | 4 unbuilt-ELF absence skips |
| 22 | `test/03_system/gui/engine2d_gpu_offload_contract_spec.spl` | 9 / 5 / 0 | 8 / 5 / 1 | 1 Metal-unavailable skip with proper shutdown cleanup; 5 pre-existing failures preserved |
| 23 | `test/03_system/gui/sys_gui_005_cleanup_lifecycle_spec.spl` | 3 / 0 / 0 | 1 / 0 / 2 | 4 missing-entry/disabled/no-QEMU skips; 1 baselines-dir example remains passing |
| **Total** | **23 specs** | **101 / 6 / 11 (118)** | **20 / 6 / 93 (119)** | **82 false passes eliminated; 0 real failures hidden** |

## Static Audit and Governance Gates

- `sh scripts/check/check-spec-vacuity.shs <23 modified specs>`: `PASS -- 23 spec(s) checked, 0 new vacuous finding(s), 0 returned skip texts`
- Automated skip-title and return audit across all 23 modified specs: `specs=23 total_skip_sites=116 post_connect_fail_assertions=13 errors=0`
- SDN reseal via `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/bug/db/spec_skip_reported_as_pass_2026-11-19.sdn` with stale `.csm` removed (single `.csm` verified).
