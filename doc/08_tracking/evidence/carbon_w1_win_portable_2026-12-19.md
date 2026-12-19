# Carbon Wave 1 Lane W1-B Evidence — Windows-Portable Fixes & GB10 RenderDoc Closure (`2026-12-19`)

- **Lane:** `W1-B` (`w1-win-portable`)
- **Worktree:** `/home/yoon/dev/wt-rel100-carbon/w1-win-portable`
- **Base Commit:** `b9d4e0ff05204922aa151ec802df0bfc1152034c`
- **Host Environment:** `linux_aarch64_gb10` (`spark-f0ce`, Linux ARM64 + NVIDIA GB10 native Vulkan + RenderDoc `/home/yoon/toolchains/renderdoc/build`)
- **Temp Dir Policy:** `TMPDIR=/home/yoon/dev/wt-rel100-carbon/tmp` (no `/dev/shm` usage)
- **Tooling Digests:**
  - Tip Rust Seed (`stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`):
    `/home/yoon/dev/wt-rel100-goal/cargo-target/bootstrap/simple`
    `artifact_digest=0cb9ed9fc4352e7dfad98d71c350ffdb7ec021d69284029c5c8938936d1774a2`
  - Phase 3b Pure-Simple (`stage=phase3b`, `execution_mode=native`):
    `/home/yoon/dev/wt-rel100-goal/rc74-spk/bin/simple`
    `artifact_digest=2c12e3656fa2a91ca5082d2d4fca37a417a45bd502e51f6f928c53196c128222`

---

## 1. TODO `#975` — Split Piped-Process `stderr` Readiness (`runtime_process.c` & Standalone C Selfcheck)

### Root Cause & Fix
1. **`src/runtime/runtime_process.c` (`#ifdef _WIN32` and `#else` POSIX `simple_piped_owner_wait_readable_v1`):**
   - Both the Windows (`#ifdef _WIN32`, around line 1633) and POSIX (`#else`, around line 2834) implementations of `simple_piped_owner_wait_readable_v1` predated `rt_process_spawn_piped_split_v1` and unconditionally returned `PIPED_WAIT_NOT_PIPED_V1` (`-3`) whenever `stream == PIPED_STREAM_STDERR_V1` (`2`).
   - Updated both `#ifdef _WIN32` and POSIX `#else` paths to inspect `slot->stderr_read` / `slot->stderr_state` (Windows) and `slot->stderr_fd` / `slot->stderr_state` (POSIX) when `stream == PIPED_STREAM_STDERR_V1`:
     - Non-split children (`stderr_read == NULL` / `stderr_fd < 0`) continue returning `PIPED_WAIT_NOT_PIPED_V1` (`-3`).
     - Split children (`rt_process_spawn_piped_split_v1`) duplicate `stderr_read` under `win_piped_lock` and wait via `win_piped_wait_handle_v1` (`PeekNamedPipe` + high-resolution waitable timer) on Windows, and `poll`/`select` on `stderr_fd` on POSIX, returning `PIPED_WAIT_TIMEOUT_V1` (`0`), `PIPED_WAIT_READY_V1` (`1`, including EOF), or `PIPED_WAIT_UNKNOWN_V1` (`-2`) after `rt_process_close_piped`.
2. **`src/runtime/test/process_piped_split_stdin_close_selfcheck.c`:**
   - Added `_GNU_SOURCE` guard on Linux and standalone single-TU link providers for `rt_child_set_pdeathsig` (`prctl(PR_SET_PDEATHSIG, signo)` on Linux) and `simple_local_unix_origin_v1` so standalone C selfcheck compilation links cleanly without requiring multi-file runtime link inputs.
   - Added live assertions exercising `rt_process_wait_readable_v1` on stream `2` (`stderr`) for non-split (`-3`), split pre-EOF timeout (`0`), split readable after stdin close (`1`), split at EOF (`1`), and post-close (`-2`).

### Verification Receipts
- **Standalone C selfcheck compile + run (`linux_aarch64_gb10`):**
  - Command: `cc -std=gnu11 -O2 -Wall -Wextra -Werror -pthread -Isrc/runtime src/runtime/test/process_piped_split_stdin_close_selfcheck.c -o "$TMPDIR/process_piped_split_stdin_close_selfcheck" && "$TMPDIR/process_piped_split_stdin_close_selfcheck"`
  - Result: **0 warnings / 0 errors**, `artifact_digest=f131b5a3eef75d2c6bb4f44a163cffb30dead7f414e684946e237759d24a51f5`, output `process_piped_split_stdin_close_selfcheck: PASS` (`rc=0`).
- **C runtime syntax audit (`scripts/check/check-c-runtime-compiles-push.shs`):**
  - Both `src/runtime/runtime_process.c` and `src/runtime/test/process_piped_split_stdin_close_selfcheck.c` compiled cleanly (`0` errors).
- **Simple unit & integration specs (`linux_aarch64_gb10`, tip seed):**
  - `test/01_unit/lib/nogc_sync_mut/io/process_piped_stderr_bytes_spec.spl`: **6/6 PASS** (`executed=6 passed=6 failed=0`).
  - `test/02_integration/lib/io/process_piped_env_timeout_spec.spl`: **6/6 PASS** (`executed=6 passed=6 failed=0`, confirming non-split `stderr_not_piped == -3` regression safety).
- **Tracking v2 Honesty Transition:**
  - Transitioned `#975` from `blocked` -> `verification_pending` (since the `#ifdef _WIN32` `PeekNamedPipe` stderr wait path was implemented and reviewed in C source on Linux ARM64, awaiting native Windows live execution + macOS Stage-4 interpreter check).

---

## 2. TODO `#475` — Single-File `simple check <file.spl>` Demand-Driven Module Surface Loader

### Root Cause & Fix
1. **Root Cause:**
   - `src/app/check/main.spl` invoked `simple_semantic_check_source(source, path)`, which instantiated `HirLowering.with_filename(path)` with an empty `ModuleSurfacesByName.empty()`. Any single-file `simple check <file.spl>` containing selective `use std...{...}`, `use compiler...{...}`, or `--source-root` imports failed with `error[E1010]: missing module surface for <mod>`.
   - Additionally, `src/app/check/import_warnings.spl` split paths exclusively on `/` without normalizing Windows `\` separators, and `src/app/check/main.spl:37` compared non-optional `get_args()` (`[text]`) against `nil` (`E-TYPE-NIL-COMPARE`).
2. **Portable Fix (`src/app/check/**`):**
   - Added `src/app/check/module_path_resolver.spl`: normalizes Windows `\` to `/` across target paths, `SIMPLE_LIB`, and `--source-root` entries; resolves `std.*` / `lib.*` across `SOURCE_ROOT_STD_FAMILY_ORDER_ALL_V1` (including mirror layouts), `compiler.*` / `linker.*` across numbered tier directories (`NN.layer`) and `_`-prefixed transparent subdirectories, relative imports (`.`, `..`, `self`, `super`), and bare stdlib / `--source-root` modules; and extracts body-stripped dependency outlines (`parse_dependency_module_fast`) with full-parse fallback for fast interpreted surface loading.
   - Added `src/app/check/semantic_surface_loader.spl`: demand-driven BFS `ModuleSurfaceBuilder` registration (`add_parsed_canonical` under path-derived logical name + `add_alias_canonical_identity` for import/package spellings), transitive `export use` / `export` route completion (with `module_surface_placeholder_from_source_v1` overflow safety so `selected export glob has no configured target` never fires), and imported symbol pre-binding on `HmInferContext` (`Const`, `Variable`, `Function`, `Struct`, `Class`, `Enum`, `EnumVariant`, `TypeAlias`, `Method`) while keeping genuinely nonexistent selective imports (`use zzmod.sub.{thing}`) failing with `E1010` and unresolved names failing with `E1001`/`E1002`.
   - Updated `src/app/check/main.spl` and `src/app/check/import_warnings.spl`, and added regression spec `test/01_unit/app/check/check_single_file_std_surface_spec.spl`.

### Verification Receipts
- `test/01_unit/app/check/check_single_file_std_surface_spec.spl`: **4/4 PASS** (selective `std.common.fs.host_path`, `gpu_provider_probes.spl` single-file CLI check, Windows `\` `--source-root` normalization, and `E1010` preservation on nonexistent `zzmod.sub`).
- Single-file `simple check` self-check on all modified/created check modules (`src/app/check/{main,import_warnings,module_path_resolver,semantic_surface_loader}.spl`) + historical `#475` reproducer `src/compiler/80.driver/scv/store.spl`: **0 errors** (`Semantic check passed with complete syntax and semantic coverage`).
- `test/01_unit/app/check/check_multifile_transient_scope_spec.spl`: **4/4 PASS**.
- `test/02_integration/app/diagnostics/check_diagnostics_contract_spec.spl`: **23/23 PASS**.
- `sh scripts/check/check-io-runtime-facade-imports.shs --selftest` and full scan: **PASS** (`3423` imported names across `1286` files).
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: **STATUS: PASS**.
- **Tracking v2 Honesty Transition:**
  - `#475` has `applicability=platform_specific` (`host_os=windows`) and `crit_475_single_file_check_std` (`route_ref=windows_cli`, `policy=all_required_routes`). Added portable criterion `crit_475_single_file_check_std_portable` with passing `linux_aarch64_gb10` receipts and transitioned `#475` from `blocked` -> `verification_pending` for native `windows_cli` confirmation.

---

## 3. TODO `#1332` & Bug `gpu_glyph_rasterization_gpu_deferred_no_device_2026-09-06` — Native Vulkan RenderDoc `.rdc` Capture & Headless Replay Closure on NVIDIA GB10

### Capture, Replay, and Reference Comparison
- **Host Hardware & Tools:** `linux_aarch64_gb10` (`NVIDIA GB10` native Vulkan ICD) + RenderDoc `/home/yoon/toolchains/renderdoc/build` (`renderdoccmd` + `librenderdoc.so`, `VK_LAYER_RENDERDOC_Capture` v1.36).
- **Live 9-Case Vulkan Glyph Outline Rasterization (`test/03_system/gpu/vulkan_glyph_outline_raster_spec.spl`):**
  - **3/3 PASS** (`VK_GLYPH_RASTER_VERDICT device=NVIDIA GB10 worst_max_diff=1 tolerance=1 failed_cases=0 PASS`; all 9 glyph/size cases `A`, `g`, `at` at `16x32`, `24x48`, `37x61` returned `source=device_readback`, `unwritten=0`, `mismatches_gt1=0`).
- **In-Application RenderDoc Capture (`test/fixtures/gpu/renderdoc_vulkan_glyph_outline_capture.spl`):**
  - Bracketed the pinned `spirv_glyph_outline_coverage()` compute dispatch on glyph `A` at `37x61` (`156` outline edges, `out_size = 37 * 61 * 4 = 9028` bytes, `0xFFFFFFFF` unwritten sentinel) with `renderdoc_start_capture_for_device` / `renderdoc_end_capture_for_device` via `rdoc_capture_simple_vulkan`.
  - Retained replayable `.rdc` artifact at `test/fixtures/gpu/renderdoc/vulkan_glyph_outline_coverage_gb10.rdc`:
    - Size: `10,309` bytes
    - Magic: `RDOC` (`0x52 0x44 0x4f 0x43`)
    - SHA-256: `7c7d3860fed711fa13b34e197ba5a530ceea8595a11961b279f31b7be2dc702c`
- **Headless RenderDoc Replay & Buffer Diff (`scripts/tool/renderdoc-replay-buffer-dump.cpp` + `test/03_system/gpu/vulkan_glyph_outline_raster_renderdoc_spec.spl`):**
  - `replay_driver=Vulkan`, `replay_actions=4`, `replay_draws=0`, `replay_dispatches=1`, `replay_last_event=16`, `replay_buffer_0_bytes=9028`, `replay_status=pass`.
  - Pixel-by-pixel comparison over all `2,257` `int32` coverage samples (`37x61`):
    - `lit=1103`, `unwritten=0`
    - vs live Vulkan `device_readback`: **`0` differing samples (`vs_live_diffs=0`)**
    - vs CPU `_hires_glyph_coverage` reference: **`max_diff=0 <= 1` (`vs_cpu_max_diff=0`, `vs_cpu_gt1=0`)**
  - `test/03_system/gpu/vulkan_glyph_outline_raster_renderdoc_spec.spl`: **2/2 PASS** (`executed=2 passed=2 failed=0`).
- **Closure Eligibility (Tracking v2 §9 + CU-015):**
  - Bug shard `doc/08_tracking/bug/db/gpu_glyph_rasterization_gpu_deferred_no_device_2026-09-06.sdn` already holds passing macOS Metal receipts on `crit_metal_glyph_outline_and_gputrace` (`metal_glyph_native_probe_macos_c6140b8f53e1`, `metal_glyph_spec_macos_c6140b8f53e1`) and explicitly specifies `linux-windows-vulkan-renderdoc` ("Linux or Windows Vulkan host") for `crit_vulkan_native_renderdoc_rdc`.
  - Both distinct `_spec.spl` files pass (`reproducer`: `test/03_system/gpu/vulkan_glyph_outline_raster_spec.spl` 3/3 PASS; `prevention`: `test/03_system/gpu/vulkan_glyph_outline_raster_renderdoc_spec.spl` 2/2 PASS).
  - Closed TODO `#1332` (`new_status: 'closed'`, `disposition: 'completed'`) and emitted `"closed_bugs"` entry in `w1-win-portable.json` for coordinator shard closure + CRC32 reseal.

---

## 4. TODOs `#297`, `#299`, `#300` — DirectX SFFI & GPU Provider Probes Honesty Audit

- Inspected `src/lib/nogc_sync_mut/gpu/engine2d/sffi_directx.spl`, `src/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes.spl`, and `src/runtime/spl_directx/{spl_directx.h,spl_directx_linux_dxvk.c}`:
  - **`#297` (`rt_d3d12_*`):** No D3D12 runtime provider exists in `src/runtime/`; `api_level` honestly remains `d3d11-dxvk`.
  - **`#299` (`rt_directx_create_fence` / `rt_directx_wait_fence`):** `spl_directx_linux_dxvk.c` only uses internal per-batch `D3D11_QUERY_EVENT` inside `spl_dx_submit_batch`; standalone fence token externs do not yet exist in `src/runtime/`, and `gpu_provider_probes_spec.spl:73,136` pins `fence_token_available == (is_windows() and report.available)`.
  - **`#300` (D3D11 timestamp queries):** `D3D11_QUERY_TIMESTAMP` / `D3D11_QUERY_TIMESTAMP_DISJOINT` externs are not yet implemented in `spl_directx` or `runtime_directx_core.c`; `device_timestamps_available` remains `false` without fabricating ticks.
- **Fresh Tip Verification (`linux_aarch64_gb10`, tip seed):**
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/gpu_provider_probes_spec.spl`: **6/6 PASS**
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_directx_spec.spl`: **34/34 PASS**
  - `test/01_unit/lib/common/gpu/engine2d/gpu_provider_conformance_spec.spl`: **9/9 PASS**
- Kept `#297` honestly `blocked` on Windows DirectX 12 runtime externs with refreshed tip receipts. *(Post-rebase integration note: `#299` and `#300` were already closed on `origin/release/1.0.0` by Windows PR #18504 `950ef18c09c2` before Wave 1A merged; integration preserved their `closed`/`completed` state and excluded them from the Wave 1A payload.)*

---

## 5. TODO `#767` — Pure-Simple COFF Weak-Fallback Acceptance (`coff_link_spec.spl`)

- Inspected `src/compiler/70.backend/linker/coff/coff_directives.spl:191`: COFF `.drectve` / `-alternatename:` weak-fallback collection is gated by `@when(os = "windows" or feature = "coff")`, enabled portably on Linux via `SIMPLE_FEATURES=coff`.
- Executed on `linux_aarch64_gb10` tip seed:
  - Command: `SIMPLE_FEATURES=coff SIMPLE_LIB=/home/yoon/dev/wt-rel100-carbon/w1-win-portable/src /home/yoon/dev/wt-rel100-goal/cargo-target/bootstrap/simple test test/01_unit/compiler/backend/linker/coff_link_spec.spl --mode=interpreter`
  - Result: **48/48 PASS** (`declared>=48 executed=48 passed=48 failed=0`).
- Replaced the prior false-negative `fail` seed receipt `rcpt_s2w2l2e_767_seed_probe_20261218` (which had omitted `SIMPLE_FEATURES=coff`) with the `48/48 PASS` receipt while keeping `#767` honestly `blocked` on `blk_s2w2l2e_767_stage4_coff` (`stage4_full_cli_coff` admission).

---

## 6. TODO `#1356` — Read-Only Diagnosis of Windows Stage-3b `native-build` Post-Codegen Hang (`900s`)

### Exact Post-Codegen Execution Chain (Read-Only Analysis for W1-A / Windows)
In `doc/08_tracking/bug/db/native_build_tiny_probe_compile_hang_900s_2026-12-13.sdn`, the Windows `x86_64-pc-windows-gnu` Stage-3b 7-line probe printed `[codegen] 1/1 rss_mib=823 elapsed_s=1` (`src/compiler/80.driver/driver_aot_native_output.spl:4245` `log_codegen_progress_module_done`) and then produced **zero stdout for 899 seconds** until killed at `900s`.

Tracing `src/compiler/80.driver/driver_aot_native_output.spl` -> `cache/initializer_link_capture_v1.spl` -> `driver_build/native_link_receipt_v1.spl` -> `70.backend/backend/llvm_native_link_orchestrator.spl`, every step between `[codegen] 1/1` and process exit is **silent by default** unless `SIMPLE_COMPILER_TRACE=1` / `SIMPLE_BUILD_TRACE=1` is set:

1. **Per-capsule receipt verification & initializer capture (`driver_aot_native_output.spl:3360-3433`, `initializer_object_capture_v1.spl:14-65`):**
   - Computes SHA-256 of the executing compiler binary (`ctx.kernel_image_digest_provider()`) and builds `MirInitializerObjectReceiptV1` inside a transient scope.
2. **Build cache serialization (`driver_aot_native_output.spl:3491-3501`):**
   - `build_cache.save()` writes `.simple/build_cache` + reverse-reference index (silent unless `SIMPLE_BUILD_TRACE=1` logs `aot:native_compile:cache_save:start/done`).
3. **Shadow link-receipt toolchain SHA-256 sweep (`native_link_receipt_v1.spl:225-266, 312-329`):**
   - When `SIMPLE_LINK_RECEIPT` is unset, it defaults to `"shadow"` mode and runs `_observed_link_key_v1` **before and after** linking:
     - Hashes the full linker binary (`ld.lld.exe`, ~80–130 MB), C driver binary (`clang.exe`/`gcc.exe`, ~100–160 MB), CRT objects (`find_crt_files` spawning `gcc -print-file-name=...`), and up to 26 implicit/system libraries (`LINK_IMPLICIT_LIBRARIES_V1`, lines 159-163).
4. **Pre-link COFF / `nm` extern-fabrication scan (`llvm_native_link.spl:146-225`):**
   - `hosted_check_no_fabricated_extern_definitions` scans COFF symbols via `coff_scan_symbols_only`; if any `IMAGE_SYM_CLASS_WEAK_EXTERNAL` symbol or archive input is present, spawns `nm --defined-only -S` via unbounded `process_run`.
5. **Hosted C runtime & entry-point compilation + final link (`llvm_native_link_orchestrator.spl:532-586, 980+`):**
   - `compile_runtime_objects(...)` (`70.backend/backend/runtime_compiler.spl`) invokes `hosted_cc` (`clang`/`gcc`) via `process_run` (`io_runtime.spl:72-73` -> `process_run_bounded(cmd, args, 0, -1)` with `timeout_ms = 0`, i.e. unbounded wait!) across all C runtime translation units when no prebuilt `allow_mingw_archive` cache hits, followed by `compile_entry_point_c_with_receipt_v2` and `link_to_native_with_engine`.
   - On Windows, either (a) cold serial `clang`/`gcc` compilation of ~20–30 C runtime files + double toolchain binary SHA-256 hashing under Windows Defender real-time scanning, or (b) an inherited pipe handle keeping `process_run_bounded(..., timeout_ms=0)` blocked on stdout/stderr EOF in a `gcc`/`collect2`/`ld.lld` child process explains a silent >899s stall after `[codegen] 1/1`.

### Recommended Windows Diagnostic Command for Lane W1-A
Run the 7-line probe on Windows with:
```sh
SIMPLE_COMPILER_TRACE=1 SIMPLE_BUILD_TRACE=1 SIMPLE_LINK_RECEIPT=0 \
  bin/release/x86_64-pc-windows-gnu/simple.exe native-build --clean \
  --source test/fixtures --entry <probe.spl> -o <probe.exe>
```
- `SIMPLE_COMPILER_TRACE=1` & `SIMPLE_BUILD_TRACE=1` print `[NATIVE]`, `aot:native_compile:cache_save:*`, and `[LLVM-LINK] step 1/2/...` timestamps directly to stdout.
- `SIMPLE_LINK_RECEIPT=0` bypasses the shadow toolchain/library SHA-256 scan (`_toolchain_digests_v1`), immediately isolating whether the stall is in `_toolchain_digests_v1` / `find_crt_files` vs `compile_runtime_objects` / `link_to_native_with_engine`.
