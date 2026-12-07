# Carbon Plan — Cross-ISA SIMD for x86-64 (Linux/Windows) & RISC-V RVV

**Date:** 2026-12-07 (KST)
**Status:** Active (Wave 7 Lane `W7-X86`)
**Base Branch:** `release/1.0.0`
**Architecture & Detail Design:** [simd_x86_riscv_carbon_design_v1.md](../../../05_design/compiler/perf/simd_x86_riscv_carbon_design_v1.md)
**Carbon Master Replan:** [simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md](simple_performance_and_resource_qualification_carbon_review_replan_2026-12-07.md)

---

## 1. Objective & Carbon DOD Alignment

Deliver high-throughput, fail-closed SIMD acceleration for **HTTP parsing**, **database row-bitmap queries**, **UTF-8/text operations**, and **Engine2D / Web rendering** across **x86-64 Linux**, **x86-64 Windows (MinGW COFF/PE & MSVC)**, and **RISC-V 64-bit Linux (`rv64gc` + dynamic `RVV`)**, with:

1. **Zero application code changes:** Existing DB (`PureDatabase`), HTTP (`http_core` / `simd_scan`), text (`runtime_simd_utf8.c`), and `Engine2D` / browser-engine callers invoke the exact same public APIs and receive the fastest CPU+OS-admitted ISA path transparently.
2. **Zero compiler slowdown & zero slim-core closure growth:** Heavy SIMD kernels reside strictly in `src/runtime/` and `src/runtime/providers/vector/` (SHA-256-pinned levelled DSO + runtime dynamic dispatch). `CLI_MAIN_CLOSURE_CEILING` (`1669`) and `DEFAULT_COMPOSITION_CLOSURE_CEILING` (`26`) stay untouched; `@simd` metadata imposes zero extra compiler passes on non-SIMD modules.
3. **Zero static constructors & zero TLS in vector provider objects:** Every provider object compiles cleanly as freestanding C11 without `.init_array`, `.ctors`, `.CRT$X*`, or `.tls$`, so baseline binaries never execute above-baseline instructions or pay load-time TLS setup on unsupported CPUs.

---

## 2. Scope & Cross-ISA Coverage Matrix

| Domain | x86-64 L1 (`x86-64`) | x86-64 L2 (`x86-64-v2`) | x86-64 L3 (`x86-64-v3`) | x86-64 L4 (`x86-64-v4`) | RISC-V 64 (`rv64gc` / `rv64gcv`) |
|---|---|---|---|---|---|
| **HTTP `FIND_BYTE` / `FIND_CRLF`** | `http_sse2.c` (16 B/iter) | `http_sse2.c` (16 B/iter) | `http_avx2.c` (32 B/iter) | `http_avx512.c` (64 B/iter) | `http_rvv.c` (`vsetvl_e8m1`) |
| **DB Bitmap `AND_U32` / `OR_U32`** | `bitmap_sse2.c` (4 u32/iter) | `bitmap_sse2.c` (4 u32/iter) | `bitmap_avx2.c` (8 u32/iter) | `bitmap_avx512.c` (16 u32/iter) | `bitmap_rvv.c` (`vsetvl_e32m1`) |
| **Text UTF-8 / Case / Search** | `text_level_kernels.c` (`W=16` SSE2) | `text_level_kernels.c` (`W=16` SSE4.2/POPCNT) | `text_level_kernels.c` (`W=32` AVX2) | `text_level_kernels.c` (`W=64` AVX-512BW) | `text_level_kernels.c` (RVV) |
| **Engine2D Fill / Copy / Blend** | `engine2d_*_sse2` (4 px blend, 2 px fill) | `engine2d_*_sse2` | `engine2d_*_avx2` (8 px blend, 4 px fill) | `engine2d_fill_u32_avx512` & `engine2d_blend_span_avx512` (16 px blend, 8 px fill) | `rt_simd_has_rvv()` + `target("arch=+v")` (`engine2d_fill_u32_rvv` / `copy` / `blend`) |

*ARM64 (`aarch64`) NEON/SVE/SVE2 paths in `bitmap_neon.c`, `http_neon.c`, `bitmap_sve.c`, `http_sve.c`, and `runtime_simd_dispatch.c` remain untouched and fully preserved.*

---

## 3. Zero-App-Change & Zero-Compiler-Slowdown Contract

### 3.1 Zero Application Code Changes
- **DB & HTTP:** `simd_scan.spl`, `http_core.spl`, and `PureDatabase` dispatch through `rt_db_bitmap_*`, `rt_simd_find_byte_span`, and the SHA-256-pinned `simple_vector_provider_levelled.<so|dll>` (`simple_provider_query_v1` / `simple_vector_apply_v1`). Replacing x86-64 L1/L2/L3 portable stubs with explicit `bitmap_sse2.c`/`http_sse2.c` and `bitmap_avx2.c`/`http_avx2.c` upgrades every existing caller automatically.
- **Web Rendering & Engine2D:** `Engine2D` (`rt_engine2d_simd_fill_*`, `rt_engine2d_simd_copy_*`, `rt_engine2d_simd_blend_*`, `rt_engine2d_blend_const_span_pct_u32`) executes inside `runtime_simd_dispatch.c`. Adding CPUID+XCR0 (`0xE6`)-gated `engine2d_fill_u32_avx512` and `engine2d_blend_span_avx512` plus `rt_simd_has_rvv()`-gated `target("arch=+v")` hooks accelerates both x86-64 Linux/Windows and generic RISC-V `rv64gc` binaries at runtime with zero `.spl` changes.

### 3.2 Zero Compiler Slowdown (`@simd` Metadata Contract)
- `@simd` annotations and `compiler.types.simd_capabilities` record eligibility facts statically without scanning every AST/MIR node in modules that do not opt in.
- Static compiler runtime objects (`runtime_simd_utf8.c`, `runtime_simd_case.c`, `runtime_simd_search.c`, `runtime_simd_dispatch.c` baseline functions) stay strictly at the baseline ISA (`-march=x86-64`, `-march=rv64gc`, `-march=armv8-a`).
- Compiler build latency (`≤500 ms` fresh-app warm-lib target) and `CLI_MAIN_CLOSURE_CEILING` (`1669`) receive `0` regression from runtime SIMD expansion.

---

## 4. Delivery & Qualification Gates

1. **ISA & Init/TLS Gates (`scripts/check/check-vector-provider-levels.shs`):**
   - `x86_64` L1/L2 objects contain `xmm` SIMD instructions and zero `ymm`/`zmm`; L3 objects contain `ymm` and zero `zmm`; L4 objects contain `zmm`; baseline dispatchers contain zero `[yz]mm`/`kmov`.
   - Every ELF, COFF, and Mach-O object contains zero constructors (`.init_array`, `.ctors`, `.CRT$X*`, `__mod_init_func`) and zero TLS (`.tdata`, `.tbss`, `.tls$`, `Type: TLS`).
   - Negative ISA & init/TLS fixtures continue to fail closed.
2. **Cross-Target Windows PE/COFF Gate (`test/01_unit/runtime/simd_x86_linux_win_spec.spl`):**
   - Cross-compile all L1..L4 provider TUs and Engine2D freestanding dispatch for `--target=x86_64-w64-windows-gnu`, link a PE `.dll` via `lld`, and verify exports + zero `.CRT$X*`/`.tls$` via `llvm-readobj` and `llvm-objdump`.
   - Note: runtime Windows execution is marked `unavailable` on Linux ARM64 hosts without `wine`; static PE/COFF gates and source compatibility with `_MSC_VER` / GNU `target(...)` are verified directly.
3. **Freestanding QEMU Parity Gate (`src/runtime/test/simd_x86_qemu_freestanding_test.c` & `test/02_integration/runtime/simd_x86_qemu_parity_spec.spl`):**
   - Static freestanding x86-64 ELF binary (`_start` + Linux `sys_write`/`sys_exit`) verifies bit-exact parity against scalar oracles for Bitmap, HTTP, `text_level_kernels.c`, and `Engine2D` fill/blend under `qemu-x86_64 -cpu qemu64`, `-cpu Haswell`, and `-cpu max`, plus capped `SIMPLE_VECTOR_MAX_LEVEL=1`.
   - Where QEMU 11.1.1 TCG lacks AVX-512 emulation (`CPUID[7,0].EBX.avx512f` unsupported), `-cpu max` verifies safe CPUID+XCR0 fallback (`level=3 reason=cpu-missing:avx512f`) alongside synthetic raw predicate verification (`simd_x86_avx512_features_from_raw`).
4. **Repository Audits:**
   - `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
