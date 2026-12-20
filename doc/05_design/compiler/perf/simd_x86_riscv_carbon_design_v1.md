# Carbon Design v1 — Cross-ISA Vector Providers & `runtime_simd_dispatch`

**Date:** 2026-12-07 (KST)
**Status:** Active (Wave 7 Lane `W7-X86`)
**Plan:** [simd_x86_riscv_carbon_plan_2026-12-07.md](../../../03_plan/compiler/perf/simd_x86_riscv_carbon_plan_2026-12-07.md)

---

## 1. Architecture Overview

The SIMD acceleration stack separates **baseline-safe capability probing and dispatch** from **level-isolated vector kernels** across two complementary runtime layers:

```mermaid
flowchart LR
    A["App / Stdlib Callers (DB, HTTP, Text, Engine2D)"] --> B["Baseline Static Runtime (runtime_simd_dispatch.c / utf8.c)"]
    B -->|"Pinned SHA-256 DSO (query + apply v1)"| C["Levelled Vector Provider (vector_level_dispatch.c)"]
    B -->|"CPUID + XCR0 / getauxval + prctl"| D["Engine2D Target-Attributed Kernels"]
    C --> C1["x86-64 L1/L2: bitmap_sse2.c, http_sse2.c"]
    C --> C2["x86-64 L3: bitmap_avx2.c, http_avx2.c"]
    C --> C3["x86-64 L4: bitmap_avx512.c, http_avx512.c"]
    C --> C4["ARM64 NEON/SVE & RISC-V RVV"]
    D --> D1["x86-64: sse2 / avx2 / engine2d_fill_u32_avx512 / engine2d_blend_span_avx512"]
    D --> D2["RISC-V rv64gc: rt_simd_has_rvv() -> target('arch=+v')"]
    D --> D3["ARM64: NEON engine2d_blend_lanes_neon"]
```

---

## 2. Levelled Vector Provider Design (`src/runtime/providers/vector/`)

### 2.1 Explicit x86-64 Kernel Objects
Prior builds used auto-vectorized `vector_level_portable.c` for x86-64 L1–L3 bitmap kernels and omitted x86-64 HTTP kernels below L4 (`-`), causing HTTP `FIND_BYTE` / `FIND_CRLF` to fall back to `FEATURE_UNAVAILABLE` on SSE2 and AVX2 hosts.

Wave 7 `W7-X86` replaces those placeholders with four explicit C11 freestanding kernels:

| File | Level & Flags | Vector Width | Key Safety & Portability Invariants |
|---|---|---|---|
| `bitmap_sse2.c` | L1 (`-march=x86-64`), L2 (`-march=x86-64-v2`) | 128-bit (`__m128i`, 4 `u32`/iter) | `_mm_loadu_si128` / `_mm_and_si128` / `_mm_or_si128`; scalar tail for `words % 4`; `#if defined(__x86_64__) \|\| defined(_M_X64)` |
| `http_sse2.c` | L1 (`-march=x86-64`), L2 (`-march=x86-64-v2`) | 128-bit (`__m128i`, 16 B/iter) | `FIND_BYTE`: `bytes - i >= 16`; `FIND_CRLF`: `bytes - i >= 17` so shifted LF load (`input + i + 1`) never over-reads span; `_BitScanForward` (MSVC) / `__builtin_ctz` (GNU/Clang) |
| `bitmap_avx2.c` | L3 (`-march=x86-64-v3`) | 256-bit (`__m256i`, 8 `u32`/iter) | `__attribute__((target("avx2")))` on GNU/Clang; `_mm256_loadu_si256` / `_mm256_and_si256` / `_mm256_or_si256`; scalar tail for `words % 8` |
| `http_avx2.c` | L3 (`-march=x86-64-v3`) | 256-bit (`__m256i`, 32 B/iter) | `__attribute__((target("avx2")))` on GNU/Clang; `FIND_BYTE`: `bytes - i >= 32`; `FIND_CRLF`: `bytes - i >= 33` (zero over-read past span end) |

### 2.2 ABI, Pinning & Zero-Init Invariants
- `scripts/bootstrap/build-vector-provider.shs` and `scripts/check/check-vector-provider-levels.shs` wire the exact same object set (`bitmap_sse2.c`/`http_sse2.c` on L1/L2, `bitmap_avx2.c`/`http_avx2.c` on L3, `bitmap_avx512.c`/`http_avx512.c` on L4) and rename symbols via `-Dsimple_bitmap_kernel=simple_bitmap_kernel_l<N>` / `-Dsimple_http_kernel=simple_http_kernel_l<N>`.
- `vector_level_dispatch.c` stays compiled at baseline (`-march=x86-64 -fno-vectorize -fno-slp-vectorize`), probes `CPUID` leaves `1`, `7`, `0x80000001` and `XGETBV(0)` (`0x6` for AVX/AVX2, `0xE6` for AVX-512), and caches `selected_level` atomically with `selected_reason`.
- No provider kernel TU uses `_Thread_local`, `__thread`, `__attribute__((constructor))`, or libc headers, preserving identical `.CRT$X*`-free and `.tls$`-free footprints on Windows PE `.dll` and ELF `.so`.

---

## 3. `runtime_simd_dispatch` Design (`src/runtime/runtime_simd_dispatch.h` & `.c`)

### 3.1 x86-64 AVX-512 Gating & Engine2D Kernels
- **Stateless predicate (`runtime_simd_dispatch.h`):**
  - `simd_x86_avx512_features_from_raw(max_leaf, leaf1_ecx, leaf7_ebx, xcr0)` verifies `max_leaf >= 7`, AVX (`leaf1_ecx` bit 28), XSAVE+OSXSAVE (`leaf1_ecx` bits 26|27), `xcr0 & 0xE6 == 0xE6` (via `simd_x86_avx512_os_state_usable_from_raw`), and `leaf7_ebx` bits `16` (AVX512F -> bit 0), `30` (AVX512BW -> bit 1), `17|28|31` (DQ+CD+VL -> bit 2).
  - `simd_detect_avx512f()` and `simd_detect_avx512bw()` work on GNU/Clang (`!_MSC_VER`) via `__get_cpuid`/`__get_cpuid_count`/`xgetbv` and on MSVC (`_MSC_VER`) via `__cpuid`/`__cpuidex`/`_xgetbv(0)`, respecting `SIMPLE_RUNTIME_FORCE_NO_AVX512` and `SIMPLE_RUNTIME_FORCE_NO_X86_XSTATE`.
  - Public query `bool rt_simd_has_avx512(void)` returns `true` when AVX-512F + AVX-512BW + OS XSTATE `0xE6` are usable.
- **Engine2D AVX-512 fill (`engine2d_fill_u32_avx512`):**
  - Annotated `SIMPLE_RUNTIME_TARGET_AVX512F` (`__attribute__((target("avx512f")))` on GNU/Clang).
  - Broadcasts boxed 64-bit ARGB pixel with `_mm512_set1_epi64(color)`, stores 8 pixels per `_mm512_storeu_si512`, drains 4-pixel / 2-pixel / scalar remainders, and records a single `engine2d_record_simd_row_hit()` per call (`n >= 8` enters AVX-512; `n < 8` falls through to AVX2/SSE2).
- **Engine2D AVX-512 blend (`engine2d_blend_span_avx512`):**
  - Annotated `SIMPLE_RUNTIME_TARGET_AVX512BW` (`__attribute__((target("avx512f,avx512bw")))` on GNU/Clang).
  - Loads 16 `int64_t` pixel slots via two `_mm512_loadu_si512` loads, unboxes `>> shift` (`0` or `3`), packs 16 x 32-bit pixels with `_mm512_cvtepi64_epi32` + `_mm512_inserti64x4`, executes Chrome/Skia opaque-destination `div255r` / `(d*(256-a))>>8` math across 32 x 16-bit lanes (`lo`/`hi`), masks `sa == 255` and `sa == 0` via `__mmask16` opmasks (`_mm512_mask_mov_epi32`), patches translucent-destination lanes (`~(m255 | m0 | dop)`) through `engine2d_blend_u32`, and stores 16 `int64_t` slots (`_mm512_cvtepu32_epi64`). Remainder `< 16` pixels chains to `engine2d_blend_lanes_avx2` (`>= 8`) and the scalar tail.

### 3.2 Dynamic RISC-V RVV Dispatch for Generic `rv64gc` Binaries
- **`rt_simd_has_rvv()`:** Probes `getauxval(AT_HWCAP)` bit `('V' - 'A')` and, when `<sys/prctl.h>` is available on Linux >= 6.5, confirms `prctl(PR_RISCV_V_GET_CONTROL)` has not disabled V (`(control & 3) != 1`).
- **`SIMPLE_RUNTIME_TARGET_RVV` (`__attribute__((target("arch=+v")))`):**
  - When compiled with `-march=rv64gcv` (`__riscv_vector` defined), `engine2d_fill_u32_rvv`, `engine2d_copy_u32_rvv`, and `engine2d_blend_lanes_rvv` use `<riscv_vector.h>` intrinsics and are gated at runtime by `rt_simd_has_rvv()`.
  - When compiled as a generic portable `rv64gc` binary (`!defined(__riscv_vector)`, `__riscv_xlen == 64`), `engine2d_fill_u32_rvv` and `engine2d_copy_u32_rvv` emit `.option push; .option arch, +v; vsetvli/vmv/vle64/vse64; .option pop` inside `SIMPLE_RUNTIME_TARGET_RVV` functions, gated by `rt_simd_has_rvv()`, while `engine2d_blend_lanes_rvv` chains cleanly to the exact scalar blend loop when `<riscv_vector.h>` is absent (e.g. Clang 18 `rv64gc`).

---

## 4. Compiler Metadata & Zero-Cost `@simd` Contract

- Compiler frontend/MIR/backend (`compiler.types.simd_capabilities`, `compiler.backend.native.x86_64_simd`) keeps capability evaluation purely declarative and metadata-driven.
- Runtime dispatch tables (`SimdTextDispatch`, `runtime_simd_dispatch.c`) require zero compiler flags above architecture baseline (`-march=x86-64`, `-march=rv64gc`, `-march=armv8-a`) for ordinary Simple apps, guaranteeing single-binary portability across heterogeneous x86-64 and RISC-V fleets without compile-time overhead.
