# Wave 5f114 Printed-Skip Backlog Burn-Down Evidence (2026-12-31)

- Bug ID: `spec_skip_reported_as_pass_2026-11-19`
- Shard: `doc/08_tracking/bug/db/spec_skip_reported_as_pass_2026-11-19.sdn`
- Status: `open` (remaining `test/03_system/` and OS printed-skip backlog stays open)
- Target branch base: `origin/release/1.0.0` (`d61852c02f8d938e6e650e6c2b72d8beb455b6d9`)
- Host: `linux_x86_64` (llvmpipe Vulkan ICD present, Liberation Sans present, `clang`/`ld.lld`/`llvm-objcopy`/`qemu-system-arm`/`qemu-system-riscv32`/`gdb` present; no ROCm DLLs, no `openocd`, no `wlink`, no `ghdl`, no ST-LINK V3, no `gdb-multiarch`, no Windows)
- Runner binary: `/home/yoon/dev/simple/bin/simple` (`sha256=ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`)
- Execution policy: sequential `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 /home/yoon/dev/simple/bin/simple test <spec>`

## Summary

Converted 92 remaining non-frozen, non-OS printed-skip sites across 25 specs in `test/01_unit/` (9 files) and `test/02_integration/` (16 files):

- 75 environment/platform/runtime-unavailable printed-skip guard sites converted to `skip(name, reason)` + `return` (using `use std.nogc_sync_mut.spec.{skip}` matching precedent commit `cc60cbe377bdb27b0119da99862d00744c0dc65d`).
- 17 post-connect hardware/simulator execution and register-read failure branches in `test/02_integration/remote_jit/` converted from `print "[skip] ..."` / `print("SKIP: ...")` to `expect("...").to_equal("")` failures, matching precedent commits `6645e6613c` and `82d03b78a1` (once a device or simulator has connected, subsequent execution/register-read failures must fail rather than silently pass).
- On this host, 47 previously fake-passed examples now report genuine `skipped` verdicts (`failed == 0` for all newly converted skips), while all host-available specs (Vulkan llvmpipe, Liberation Sans, symlinks, `rt_heap_live_bytes`, ARM cross-compile) still run and pass with zero false skips.

## Per-Spec Verification Table (Before vs After)

| Spec | Sites Converted | Before (P/F/S) | After (P/F/S) | Notes |
|---|---:|---|---|---|
| `test/01_unit/compiler/semantics/rt_criticality_blob_stream_spec.spl` | 1 skip | 5 / 0 / 0 | 5 / 0 / 0 | Live heap counter present; runs and passes |
| `test/01_unit/lib/editor/extensions/runtime_security_spec.spl` | 2 skip | 22 / 0 / 0 | 22 / 0 / 0 | Symlinks present on Linux; runs and passes |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_first_frame_barrier_prevention_spec.spl` | 1 skip | 2 / 0 / 0 | 2 / 0 / 0 | Vulkan llvmpipe present; runs and passes |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_font_atlas_overflow_parity_spec.spl` | 2 skip | 2 / 0 / 0 | 2 / 0 / 0 | Vulkan llvmpipe present; runs and passes |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_font_lcd_trailer_cache_pixel_parity_spec.spl` | 1 skip | 1 / 0 / 0 | 1 / 0 / 0 | Vulkan llvmpipe present; runs and passes |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_single_pass_readback_checksum_spec.spl` | 1 skip | 2 / 0 / 0 | 2 / 0 / 0 | Vulkan llvmpipe present; runs and passes |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_text_advances_clip_parity_spec.spl` | 5 skip | 7 / 0 / 0 | 7 / 0 / 0 | Vulkan llvmpipe present; absent-ICD probe verified 2 / 0 / 5 |
| `test/01_unit/lib/gc_async_mut/slang/model_executor/pure/tensor_ops_rocm_spec.spl` | 12 skip | 12 / 0 / 0 | 0 / 0 / 12 | 12 fake passes flipped to genuine skips |
| `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_size_switch_retention_spec.spl` | 3 skip | 4 / 0 / 0 | 4 / 0 / 0 | Liberation Sans present; absent-font probe verified 3 skip-in-body |
| `test/02_integration/compiler/c_backend_e2e_spec.spl` | 15 skip | 15 / 0 / 0 | 0 / 0 / 15 | 15 fake passes flipped to genuine skips |
| `test/02_integration/compiler/cache/phase2_phase3_compatibility_manifest_spec.spl` | 1 skip | 15 / 0 / 0 | 14 / 0 / 1 | 1 Windows-only fake pass flipped to genuine skip |
| `test/02_integration/lib/database_atomic_spec.spl` | 1 skip | 11 / 0 / 0 | 10 / 0 / 1 | 1 fake pass flipped to genuine skip |
| `test/02_integration/lib/database_e2e_spec.spl` | 5 skip | 6 / 1 / 0 | 3 / 1 / 3 | 3 fake passes flipped to genuine skips; 1 pre-existing failure unchanged |
| `test/02_integration/lib/persistence_intensive_spec.spl` | 3 skip | 21 / 0 / 0 | 18 / 0 / 3 | 3 fake passes flipped to genuine skips |
| `test/02_integration/lib/protocol_intensive_spec.spl` | 7 skip | 54 / 0 / 0 | 47 / 0 / 7 | 7 fake passes flipped to genuine skips |
| `test/02_integration/remote_jit/arduino_r4_composite_runner_spec.spl` | 3 skip, 4 fail | 0 / 0 / 4 | 0 / 0 / 4 | Connect errors skip; post-connect op errors fail |
| `test/02_integration/remote_jit/ch32v307_composite_runner_spec.spl` | 1 skip | 0 / 1 / 4 | 0 / 1 / 4 | SDI serial permission-denied skips; 1 pre-existing missing ELF failure unchanged |
| `test/02_integration/remote_jit/esp32_composite_runner_spec.spl` | 4 skip, 5 fail | 0 / 0 / 4 | 0 / 0 / 4 | Connect errors skip; post-connect op errors fail |
| `test/02_integration/remote_jit/ghdl_rv32_composite_runner_spec.spl` | 2 fail | 5 / 0 / 2 | 5 / 0 / 2 | Post-connect exec failures fail instead of printing skip |
| `test/02_integration/remote_jit/qemu_arm_composite_runner_spec.spl` | 2 fail | 0 / 0 / 2 | 0 / 0 / 2 | Post-connect exec failures fail instead of printing skip |
| `test/02_integration/remote_jit/qemu_rv32_composite_runner_spec.spl` | 2 skip | 1 / 0 / 0 | 0 / 0 / 1 | 1 fake pass flipped to genuine skip (no target-aware RISC-V GDB) |
| `test/02_integration/remote_jit/qemu_rv32_library_semihost_spec.spl` | 1 skip | 2 / 0 / 0 | 1 / 0 / 1 | 1 fake pass flipped to genuine skip (ELF fixture absent) |
| `test/02_integration/remote_jit/qemu_rv32_raw_injected_regression_spec.spl` | 2 fail | 0 / 0 / 2 | 0 / 0 / 2 | Post-connect exec failures fail instead of printing skip |
| `test/02_integration/remote_jit/stm32h7_composite_runner_spec.spl` | 2 fail | 0 / 0 / 1 | 0 / 0 / 1 | Post-connect register-read failures fail instead of printing skip |
| `test/02_integration/remote_jit/stm32h7_e2e_jit_spec.spl` | 4 skip | 4 / 0 / 0 | 1 / 0 / 3 | 3 fake passes flipped to genuine skips; host ARM cross-compile still passes |

## Absent-Prerequisite Negative Probes

To confirm helper-backed `skip(name, reason)` guards report genuine `skip in body` when prerequisites are absent:

- Scratch copy of `vulkan_text_advances_clip_parity_spec.spl` with `LVP_ICD` redirected to `/nonexistent/lvp_icd.json`: `outcome=OK declared>=7 executed=7 passed=2 failed=0 skipped=5`.
- Scratch copy of `font_atlas_size_switch_retention_spec.spl` with `SANS` redirected to `/nonexistent/LiberationSans.ttf`: all 3 `no_face(...)` examples reported `skip in body` (`skipped=3`).

## Vacuity Gate

- `sh scripts/check/check-spec-vacuity.shs <25 modified specs>`: `PASS -- 25 spec(s) checked, 0 new vacuous finding(s), 0 returned skip texts`.
