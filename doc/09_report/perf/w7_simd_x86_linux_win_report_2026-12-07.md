# Wave 7 (`W7-X86`) Report — Carbon SIMD Plan/Design, x86-64 Linux & Windows Providers, Engine2D AVX-512 & Dynamic RVV Dispatch

**Date:** 2026-12-07 (KST)
**Branch:** `work/perf-w7-simd-x86-linux-win-20261207` (base `origin/release/1.0.0`)
**Host:** `spark-f0ce` (`aarch64-unknown-linux-gnu`), `clang 23.1.0`, `lld`, `qemu-x86_64 v11.1.1`, `clang-18` (for `riscv64` probe)

---

## 1. Delivered Artifacts

| Artifact | Purpose |
|---|---|
| `doc/03_plan/compiler/perf/simd_x86_riscv_carbon_plan_2026-12-07.md` | Carbon plan for x86-64 Linux/Win, RISC-V RVV, zero-app-change DB/HTTP/Render SIMD, and zero-compiler-slowdown `@simd` contract |
| `doc/05_design/compiler/perf/simd_x86_riscv_carbon_design_v1.md` | Carbon architecture & detail design for levelled vector providers, `runtime_simd_dispatch`, and compiler metadata boundaries |
| `src/runtime/providers/vector/http_sse2.c` | Explicit C11 SSE2 HTTP `FIND_BYTE` / `FIND_CRLF` kernel (16 B/iter, `bytes - i >= 17` safe CRLF window, Linux/Windows GNU/MSVC) |
| `src/runtime/providers/vector/http_avx2.c` | Explicit C11 AVX2 HTTP `FIND_BYTE` / `FIND_CRLF` kernel (32 B/iter, `__attribute__((target("avx2")))` / MSVC, `bytes - i >= 33`) |
| `src/runtime/providers/vector/bitmap_sse2.c` | Explicit C11 SSE2 `AND_U32` / `OR_U32` bitmap kernel (4 u32/iter, zero TLS/ctors) |
| `src/runtime/providers/vector/bitmap_avx2.c` | Explicit C11 AVX2 `AND_U32` / `OR_U32` bitmap kernel (8 u32/iter, `__attribute__((target("avx2")))` / MSVC) |
| `scripts/bootstrap/build-vector-provider.shs` | Wired `bitmap_sse2.c`/`http_sse2.c` (x86-64 L1/L2) and `bitmap_avx2.c`/`http_avx2.c` (x86-64 L3); preserved `aarch64` & `riscv64` |
| `scripts/check/check-vector-provider-levels.shs` | Updated x86-64 L1/L2/L3 files, ISA patterns, negative fixtures (`AVX2` labelled L1/L2, `SSE2` labelled L3), and added `x86_64-w64-windows-gnu` to `compile` lane |
| `src/runtime/runtime_simd_dispatch.h` & `.c` | Added CPUID+XCR0 (`0xE6`)-gated `engine2d_fill_u32_avx512`, `engine2d_blend_span_avx512`, `rt_simd_has_avx512()`, plus `rt_simd_has_rvv()` (`getauxval` + `prctl`) and `SIMPLE_RUNTIME_TARGET_RVV` (`__attribute__((target("arch=+v")))`) dynamic dispatch for `rv64gc`; preserved all ARM64 NEON/SVE code |
| `src/runtime/test/simd_x86_qemu_freestanding_test.c` | Freestanding static x86-64 Linux parity oracle (`_start` + `sys_write`/`sys_exit`, zero libc sysroot) for Bitmap, HTTP, `text_level_kernels.c`, Engine2D fill/blend, and CPUID+XCR0 AVX-512 raw predicates |
| `test/01_unit/runtime/simd_x86_linux_win_spec.spl` | Unit spec for source contracts, Linux ELF & Windows COFF/PE `.dll` compilation, `llvm-readobj` zero-ctor/zero-TLS/exports, and `llvm-objdump` ISA gates |
| `test/02_integration/runtime/simd_x86_qemu_parity_spec.spl` & `doc/06_spec/02_integration/runtime/simd_x86_qemu_parity_spec.md` | Integration spec running freestanding x86-64 binaries live under `qemu-x86_64` + generated SPipe documentation |

---

## 2. Verification Results

### 2.1 `check-vector-provider-levels.shs`
- **`compile` lane** (`x86_64-unknown-freebsd`, `aarch64-unknown-freebsd`, `x86_64-apple-darwin`, `arm64-apple-darwin`, `x86_64-w64-windows-gnu`, `aarch64-w64-windows-gnu`, `x86_64-unknown-none-elf`, `aarch64-unknown-none-elf`):
  - `PASS — 164 checked, 0 failed, 2 skipped` (`clang 23.1.0` lacks `riscv64` backend; `riscv64` targets skipped cleanly).
  - Every `l1`/`l2` SSE2 object confirmed `xmm` vector ops and zero `[yz]mm`; every `l3` AVX2 object confirmed `ymm` ops and zero `zmm`; every `l4` AVX-512 object confirmed `zmm` ops; baseline `dispatch-cap4.o` / `textdispatch-cap4.o` confirmed baseline-only.
  - All ELF, COFF, and Mach-O objects confirmed zero `.init_array`, `.ctors`, `.CRT$X*`, `.tdata`, `.tbss`, `.tls$`, and `Type: TLS`.
- **Host ARM64 `run` lane** (`aarch64-linux-gnu`):
  - `PASS — 39 checked, 0 failed, 0 skipped` (`cap0`..`cap4` parity, timing, `text_route: PASS — 21 checked`, `build-vector-provider.shs` byte-identical DSO check).

### 2.2 Live `qemu-x86_64` Freestanding Parity (`simd_x86_qemu_freestanding_test.c`)
Compiled with `--target=x86_64-linux-gnu -ffreestanding -nostdlib -static -fuse-ld=lld` and executed under `/home/yoon/.local/bin/qemu-x86_64` (`v11.1.1`):

| QEMU CPU Model / Build | Admitted Level & Reason | Probes (`sse/avx2/avx512`) | Verified Cases |
|---|---|---|---|
| `-cpu qemu64` (L4 uncapped) | `level=1` (`reason=cpu-missing:ssse3`) | `sse=1 avx2=0 avx512=0` | `bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760` |
| `-cpu Haswell` (L4 uncapped) | `level=3` (`reason=cpu-missing:avx512f`) | `sse=1 avx2=1 avx512=0` | `bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760` |
| `-cpu max` (L4 uncapped) | `level=3` (`reason=cpu-missing:avx512f`) | `sse=1 avx2=1 avx512=0` | `bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760` |
| `-cpu Haswell` (`SIMPLE_VECTOR_MAX_LEVEL=1`) | `level=1` (`reason=cap:1`) | `sse=1 avx2=1 avx512=0` | `bitmap_cases=1088 http_cases=768 text_cases=826 engine2d_cases=760` |

**Honest Platform Limitations:**
1. **QEMU x86-64 TCG AVX-512:** `qemu-x86_64 v11.1.1` TCG reports `TCG doesn't support requested feature: CPUID[eax=07h,ecx=00h].EBX.avx512f` even under `-cpu max`, `-cpu Skylake-Server`, and `-cpu Icelake-Server`. Therefore, live `zmm` instruction execution requires physical AVX-512 hardware (not fabricated here). The L4 AVX-512 binary safely fell back to L3 AVX2 via CPUID+XCR0 gating, `llvm-objdump -d` verified `zmm` codegen on both Linux ELF and Windows COFF objects, and synthetic raw CPUID+XCR0 gating (`simd_x86_avx512_features_from_raw`) passed all 7 mask assertions.
2. **Windows PE Runtime:** `wine` is `unavailable` on this Linux ARM64 host. Windows COFF `.o` and PE `.dll` outputs (`--target=x86_64-w64-windows-gnu`) were built and verified via `llvm-readobj --coff-exports --coff-tls-directory --sections` (confirming exports and zero `.CRT$X*`/`.tls$`) and `llvm-objdump -d` (`vpbroadcastq`/`vmovdqu64` `zmm` emission); no Windows runtime numbers are claimed.
3. **RISC-V `rv64gc` Dynamic RVV Probe:** Verified with `/usr/bin/clang-18 --target=riscv64-linux-gnu -march=rv64gc -mabi=lp64d` that `runtime_simd_dispatch.c` compiles with `rt_simd_has_rvv()` gating `target("arch=+v")` RVV instructions inside baseline `rv64gc` objects.

### 2.3 Host ARM64 SSpec Suite (`--mode=interpreter`)

| Spec | Result |
|---|---|
| `test/01_unit/runtime/simd_x86_linux_win_spec.spl` | `4 total, 4 passed, 0 failed` (0 stubs) |
| `test/02_integration/runtime/simd_x86_qemu_parity_spec.spl` | `2 total, 2 passed, 0 failed` (0 stubs) |
| `test/05_perf/qualification/search_and_tile_boundaries_spec.spl` | `3 total, 3 passed, 0 failed` |
| `test/05_perf/qualification/web_render_4tier_chrome_spec.spl` | `8 total, 8 passed, 0 failed` |

### 2.4 Mandatory Repo Gates
- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`
- `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`
- `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
