# Physical Windows x86-64 (Zen 5 AVX-512) SIMD & W7-STDLIB Verification Report

**Date:** 2026-12-07  
**Host Hardware:** AMD Ryzen AI Max+ PRO 495 w/ Radeon 8065S (x86-64-v4: SSE2, AVX2, AVX-512F/DQ/CD/BW/VL)  
**OS / Toolchain:** Windows (`x86_64-w64-windows-gnu`, `x86_64-pc-windows-msvc`), LLVM/Clang (`llvm-mingw-20260922-ucrt-x86_64`), LLD

## 1. Defects Found and Fixed

1. **Windows MSVC / `_M_X64` SIMD Target & Intrinsics Guards:**
   - `src/runtime/providers/vector/vector_level_dispatch.c`: Added `_MSC_VER && _M_X64` CPUID/XGETBV/`_BitScanForward` probing and `_M_X64` arch guards (avoiding `<stdlib.h>` under `clang --target=x86_64-pc-windows-msvc -ffreestanding`), enabling Windows MSVC targets to probe L1..L4 instead of failing `OS_UNSUPPORTED_ARCH`.
   - `src/runtime/providers/vector/text_level_dispatch.c`: Added `_M_X64` alongside `__x86_64__` in dispatcher target guards.
   - `src/runtime/providers/vector/bitmap_avx512.c` & `src/runtime/providers/vector/http_avx512.c`: Added `_M_X64` (`_BitScanForward64` in `http_avx512.c`) and `SIMPLE_VECTOR_TARGET_AVX512F`/`BW` guards.
   - `src/runtime/providers/vector/lexical_mask_kernels.c`: Enabled AVX2 and AVX-512BW lexical mask kernels on `(defined(__x86_64__) || defined(_M_X64))`.
2. **Compiler `x86_64-v4` Auto-Vectorize Level:**
   - `src/compiler/60.mir_opt/mir_opt/auto_vectorize_target.spl`: Handled `x86_64-v4` triple prefix in `auto_vectorize_level_for_target`.
3. **`W7-STDLIB` & `W5-C` Hardcoded `.so` Provider Path on Non-Linux Hosts:**
   - `src/lib/nogc_sync_mut/database/index.spl` (`_index_ensure_vector_session`): Replaced hardcoded `build/providers/simple_vector_provider_levelled.so` (and `.sha256`) with `platform_lib_extension()` so Windows discovers `.dll`, macOS discovers `.dylib`, and Linux discovers `.so`.
   - `test/02_integration/lib/simd_zero_app_change_db_http_spec.spl` and `test/05_perf/qualification/http_keepalive_vector_spec.spl`: Updated default provider artifact check to use `platform_lib_extension()`.
4. **Windows Portability in SIMD Specs:**
   - `test/01_unit/runtime/simd_x86_linux_win_spec.spl`, `test/01_unit/runtime/simd_lexical_provider_cross_target_spec.spl`, and `test/02_integration/compiler/simd_tag_llvm_metadata_spec.spl`: Replaced Linux-hardcoded tool paths, shell commands, `/dev/null`, and `get_home_dir()` (which returns raw `i64` under interpreter fallback) with `env_get("USERPROFILE")` / `env_get("HOME")`, `get_temp_dir()`, `find_llvm_tool()`, host-aware DSO extension (`dll`/`dylib`/`so`), and `NUL` on Windows.

## 2. Live Physical Zen 5 AVX-512 Verification Results

### 2.1 Levelled Vector Provider Benchmark & Parity (`cap0..cap4`)

Executed via `vector_level_bench.exe`, `vector_level_parity_selftest.exe`, and `vector_text_level_parity.exe` against `simple_vector_provider_levelled[_capN].dll` (`x86_64-w64-windows-gnu`):

| Cap | Reported Level | Reason | `cpuid_level` | Bitmap AND 1Mbit (SIMD vs Scalar) | HTTP CRLF 1MiB (SIMD vs Scalar) | Bitmap/HTTP Parity Cases | Text Parity Checks |
|-----|----------------|--------|---------------|-----------------------------------|---------------------------------|--------------------------|--------------------|
| cap0 | L0 | `cap:0` | 4 | refused parity-checked | refused parity-checked | 1,223,212 (rc=0) | 478,508 (rc=0) |
| cap1 (SSE2) | L1 | `cap:1` | 4 | 2414 ns vs 5413 ns (**2.2x**) | 20261 ns vs 106374 ns (**5.3x**) | 1,223,212 (rc=0) | 2,154,075 (rc=0) |
| cap2 (x86-64-v2) | L2 | `cap:2` | 4 | 2310 ns vs 5797 ns (**2.5x**) | 19499 ns vs 119930 ns (**6.2x**) | 1,223,212 (rc=0) | 2,154,075 (rc=0) |
| cap3 (AVX2) | L3 | `cap:3` | 4 | 2054 ns vs 5760 ns (**2.8x**) | 12824 ns vs 121630 ns (**9.5x**) | 1,223,212 (rc=0) | 2,154,075 (rc=0) |
| cap4 (AVX-512) | L4 | `max` | 4 | 2054 ns vs 5955 ns (**2.9x**) | 7467 ns vs 108770 ns (**14.6x**) | 1,223,212 (rc=0) | 2,154,075 (rc=0) |

### 2.2 Hosted Win32 Live Harness & MSVC Windows Gate

- `src/runtime/test/simd_x86_win_live_test.c`: `SIMD_X86_WIN_LIVE=pass dll_level=4 reason=max e2d_cases=808 dll_bitmap_cases=272 dll_http_cases=768 lex_cases=18 lex_prov=2` (`live_rc=0`).
- `scripts/check/check-vector-provider-windows.shs`: `host_avx512f_flag=1`, `PASS 3 checked: baseline ISA guard, AVX512 kernel emission, DLL export surface` (`win_rc=0`).
- `clang --target=x86_64-pc-windows-msvc -ffreestanding -std=c11 -O2 -Wall -Wextra -Werror` on `vector_level_dispatch.c`, `bitmap_avx512.c`, `http_avx512.c`: exit `0`.

### 2.3 Simple Unit, Integration, and Qualification Specs (`--mode=interpreter`, with live AVX-512 `build/providers/simple_vector_provider_levelled.dll`)

| Spec | Result |
|------|--------|
| `test/01_unit/runtime/simd_x86_linux_win_spec.spl` | **4/4 passed** (0 failed, rc=0) |
| `test/01_unit/runtime/simd_lexical_provider_cross_target_spec.spl` | **4/4 passed** (0 failed, rc=0) |
| `test/01_unit/compiler/mir_opt/simd_cross_target_plumbing_spec.spl` | **5/5 passed** (0 failed, rc=0) |
| `test/02_integration/compiler/simd_tag_llvm_metadata_spec.spl` | **4/4 passed** (0 failed, rc=0) |
| `test/02_integration/lib/simd_zero_app_change_db_http_spec.spl` | **4/4 passed** (0 failed, rc=0, live DLL active) |
| `test/05_perf/qualification/http_keepalive_vector_spec.spl` | **4/4 passed** (0 failed, rc=0, live DLL active) |

### 2.4 Gates

- `scripts/build/build-carbon-libs.shs --check-versions`: `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)`.
- `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`.
- `doc/06_spec` `*_spec.spl` count: `0`.
