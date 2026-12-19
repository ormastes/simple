# Carbon Parallel Fix & Review Plan on `release/1.0.0` (ARM64 Linux `spark-f0ce`)

**Date:** 2026-12-19  
**Planner & Workers:** `Gemini Carbon (High)`  
**Target Branch:** `release/1.0.0`  
**Host Environment:** `linux_aarch64_gb10` (`spark-f0ce`, NVIDIA GB10 GPU with CUDA 13.0 + Vulkan)

---

## Goals & Lane Decomposition

1. **Unblock `[G-P4A-DYN-SPY-SANITY]` & Build Tip Stage-4 CLI (`W1-A: w1-stage4`)**
   - Invoke `/home/yoon/dev/wt-rel100-goal/rc74-spk/bin/simple-runtime` directly (fixing wrapper `SIMPLE_BINARY` vs `/proc/self/exe` mismatch in `native_build_producer_binding.spl`) with `file -> obj` default build mode.
   - Advance through Stage-4 `P4a` (`cli-debug-xray` + `dynlib-backends`) and `P4b` (`simple` release + `simple_test_runner`).

2. **Fix Portable Windows-Targeted Code Doable on Linux (`W1-B: w1-win-portable`)**
   - `#1332` (`gpu_glyph_rasterization_gpu_deferred_no_device_2026-09-06`): Capture and headlessly replay Vulkan glyph outline-to-coverage `.rdc` in RenderDoc on NVIDIA GB10 -> **CU-015 closed**.
   - `#975` (`src/runtime/runtime_process.c`): Implement stream-2 (`stderr`) readiness in both `#ifdef _WIN32` (`PeekNamedPipe`) and POSIX `simple_piped_owner_wait_readable_v1` + fix standalone C selfcheck linkage -> `verification_pending`.
   - `#475` (`src/app/check/`): Add portable demand-driven module surface resolver/loader for single-file `simple check` -> `verification_pending` (awaiting native Windows confirmation).
   - `#767`, `#297`, `#1356`: Re-verify portable specs (`coff_link_spec` 48/48 PASS, `gpu_provider_probes_spec` 6/6 PASS) and document silent post-codegen `native-build` stages.

3. **Fix Rust Seed Compiler Bugs (`W1-C: w1-seed`)**
   - `#797`, `#1002`, `#1226`, `#1428`, `#934`, `#1391` in `src/compiler_rust/**`.

4. **Fix Pure-Simple JS Engine & WASM Bugs (`W1-D: w1-js-wasm`)**
   - `#712`, `#718`, `#717`, `#706`, `#707`, `#708` in `src/lib/nogc_sync_mut/js/**`.

5. **Fix GPU, Concurrent Mutex & Font Rasterization (`W1-E: w1-gpu-rt`)**
   - `#1351` (`src/lib/nogc_sync_mut/concurrent/mutex.spl`): Allocation-free native AOT tagged scalar decode (`rt_value_as_int`, 0 `rt_enum_new` allocs across 64 pairs) -> **CU-015 closed**.
   - `#1421` (`src/runtime/runtime_font.c`): Bounds-checked OpenType `fvar` + `avar` + `gvar` multi-weight instancing for Noto Sans SC -> **CU-015 closed**.
   - `#801`: Live GB10 Vulkan `vulkan_named_retry_spec` 4/4 PASS + `vulkan_create_device_retry_spec` 8/8 PASS -> **closed**.
   - `#511` & `#1334`: Fix `E1003` at `engine.spl:4295` and `>256`-run SFNT eviction array release.
   - `#1549`: Confirm `gen-api-registry.shs` removes `rt_exception_*` rows cleanly; document unrelated repo-wide `check-rt-api-groups.shs` drift.

---

## Integration & Carbon Review Protocol

- Parallel lanes never write directly to shared `todo_db.sdn` or `doc/08_tracking/bug/db/*`.
- Each wave merges onto a fresh branch rebased on `origin/release/1.0.0`, reseals all `.sdn` sidecar `.xxh3_*.csm` files, runs all repo gates (`check-sdn-crc32-sealed.shs`, `check-bug-close-evidence.shs`, `check-bug-status-consistency.shs`, `check-sdn-row-shape.shs`, `check-todo-db-ids.shs`, `check-tracking-db-unique-ids.shs`, `direct-env-runtime-guard.shs`), and passes an independent `Gemini Carbon (High)` exact-head diff review (`P0=0`, `P1=0`) before `gh pr merge --admin --merge`.
