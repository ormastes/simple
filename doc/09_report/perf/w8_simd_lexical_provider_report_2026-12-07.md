# Wave 8 (`W8-LEX-SIMD`) Report — Cross-ISA Freestanding Lexical SIMD Span Kernel, Dynamic Dispatcher & Host ARM64 Benchmark

**Date:** 2026-12-07 (KST)
**Branch:** `work/perf-w8-lex-simd-provider-20261207` (base `origin/release/1.0.0`)
**Host:** `spark-f0ce` (`aarch64-unknown-linux-gnu`), `clang 23.1.0`, `lld`, `/usr/bin/clang-18`, `qemu-x86_64 v11.1.1`, `qemu-riscv64 v11.1.1`

> [!IMPORTANT]
> **Measurement Scope Disclaimer:**
> 1. Live `qemu-x86_64` and `qemu-riscv64` executions verify **functional bit-exact parity, tail-bit zeroing, small-input bypass, and ISA encoding**, **NOT** physical x86-64 or RISC-V hardware cycle performance.
> 2. Windows PE/COFF execution is `unavailable` because `wine` is not installed on this Linux ARM64 host; Windows `.o` and `.dll` outputs are verified statically via `llvm-readobj` and `llvm-objdump`.

---

## 1. Delivered Artifacts

| Artifact | Purpose |
|---|---|
| [lexical_mask_kernel_private.h](../../../src/runtime/providers/vector/lexical_mask_kernel_private.h) | Freestanding C11 40-byte `SimpleLexicalBlockMasksV1` wire struct, 9 published `SIMPLE_LEX_CAND_*` constants, `SIMPLE_LEX_SMALL_INPUT_MIN` (`64`), and kernel entry declarations |
| [lexical_mask_kernels.c](../../../src/runtime/providers/vector/lexical_mask_kernels.c) | Freestanding C11 (`-std=c11 -ffreestanding`) 32-byte block lexical mask kernels across Scalar, x86-64 SSE2 (`pmovmskb`), AVX2 (`vpmovmskb`), AVX-512BW (`__mmask64`/`__mmask32`), ARM64 NEON (`vceqq_u8` + `vpaddq_u8`), and VLEN-agnostic RISC-V RVV 1.0 (`<riscv_vector.h>`), with `< 64 B` bypass and tail-bit zeroing |
| [runtime_simd_lexical.h](../../../src/runtime/runtime_simd_lexical.h) & [runtime_simd_lexical.c](../../../src/runtime/runtime_simd_lexical.c) | Baseline-ISA runtime dispatcher (`simple_lexical_classify_span`, `simple_lexical_provider_id`, `simple_lexical_provider_reason`, `simple_lexical_provider_reason_bytes`, `simple_lexical_last_dispatch_provider`) using CPUID+XCR0 (`x86_64`), NEON (`aarch64`), and `getauxval`/`prctl` (plus freestanding `/proc/self/auxv` + `ecall` `prctl` under `SIMPLE_LEXICAL_FREESTANDING`) on `riscv64` |
| [lexical_simd_provider_v1.spl](../../../src/lib/nogc_async_mut/structural/parse/lexical_simd_provider_v1.spl) | Simple DSO bridge (`spl_dlopen`/`spl_dlsym`/`spl_wffi_call_i64_with_bytes`, failing closed to `lexical_advisory_no_provider_v1()`), differential verification via `lexical_advisory_scan_v1`, and shared `build_structural_index_simd` returning `StructuralIndex` |
| [simd_lexical_qemu_freestanding_test.c](../../../src/runtime/test/simd_lexical_qemu_freestanding_test.c) | Static freestanding Linux ELF oracle (`_start` + `sys_write`/`sys_exit`) sweeping lengths `{0, 1, 31, 32, 33, 63, 64, 65, 513, 4096}` across unaligned offsets `0..31` with trailing poison bytes |
| [simd_lexical_provider_cross_target_spec.spl](../../../test/01_unit/runtime/simd_lexical_provider_cross_target_spec.spl) | Unit spec for source hygiene, Linux ELF, Windows COFF/PE `.dll`, RISC-V `rv64gcv`/`rv64gc`, host ARM64 NEON DSO, fail-closed fallback, and `StructuralIndex` integration |
| [simd_lexical_qemu_parity_spec.spl](../../../test/02_integration/runtime/simd_lexical_qemu_parity_spec.spl) & [simd_lexical_qemu_parity_spec.md](../../06_spec/02_integration/runtime/simd_lexical_qemu_parity_spec.md) | Live `qemu-x86_64`, `qemu-riscv64`, and host ARM64 NEON parity integration spec + generated SPipe manual |

---

## 2. Paired 31-Sample Host ARM64 Throughput Comparison

Measured on `spark-f0ce` (`aarch64-unknown-linux-gnu`) across 31 paired samples after warmup on realistic Simple source bytes (`32 B` exercises the `< 64 B` scalar bypass):

| Span Size | Scalar Simple (`lexical_candidate_masks_scalar_v1`, JIT) `p50` (`p95`) | Simple NEON DSO Bridge (`lexical_simd_classify_blocks_v1`, JIT) `p50` (`p95`) | C Scalar (`simple_lexical_classify_scalar`, `-O2`) `p50` (`p95`) | NEON C Span (`simple_lexical_classify_span`, `-O2`) `p50` (`p95`) | C NEON vs C Scalar | C NEON Throughput | Simple DSO vs Scalar Simple |
|---|---:|---:|---:|---:|---:|---:|---:|
| **`32 B`** (`<64 B` bypass) | `1 µs` (`1 µs`) | `1 µs` (`1 µs`) | `0.0152 µs` (`0.0445 µs`) | `0.0154 µs` (`0.0429 µs`) | `0.99×` | `1,983.4 MiB/s` | `1.00×` |
| **`256 B`** | `8 µs` (`9 µs`) | `1 µs` (`10 µs`) | `0.1281 µs` (`0.1330 µs`) | `0.0421 µs` (`0.0423 µs`) | `3.05×` | `5,804.7 MiB/s` | `8.00×` |
| **`4 KiB`** | `146 µs` (`161 µs`) | `17 µs` (`100 µs`) | `2.1329 µs` (`2.2355 µs`) | `0.6435 µs` (`0.6453 µs`) | `3.31×` | `6,070.0 MiB/s` | `8.59×` |
| **`64 KiB`** | `2,576 µs` (`3,166 µs`) | `415 µs` (`1,557 µs`) | `33.8971 µs` (`34.6630 µs`) | `10.2422 µs` (`10.2723 µs`) | `3.31×` | `6,102.2 MiB/s` | `6.21×` |
| **`1 MiB`** | `46,631 µs` (`58,220 µs`) | `8,360 µs` (`8,794 µs`) | `550.9840 µs` (`710.5008 µs`) | `161.5488 µs` (`162.2400 µs`) | `3.41×` | `6,190.1 MiB/s` | `5.58×` |

**Observations:**
1. **Small-input bypass (`32 B`):** `simple_lexical_classify_span` bypasses SIMD setup for `len < 64`, achieving `0.0154 µs` (`0.99×` parity with direct C scalar `0.0152 µs`).
2. **Native NEON scaling (`256 B`–`1 MiB`):** C NEON sustains `5.80–6.19 GiB/s` (`3.05×–3.41×` over C scalar, `288.6×` over JIT Scalar Simple at `1 MiB`).
3. **Boxed Simple DSO bridge overhead:** Unpacking `32,768` boxed `LexicalCandidateMasksV1` structs via `rt_ptr_read_i32` in `lexical_simd_classify_blocks_v1` adds `~8.2 ms` at `1 MiB` (`8,360 µs` vs `161.5 µs` raw C NEON), while still beating JIT Scalar Simple by `5.58×` (`46,631 µs` → `8,360 µs`).

---

## 3. Cross-Target ELF / COFF / RVV / QEMU Verification Summary

### 3.1 Static Cross-Target Compilation, ISA & Init/TLS Gates
- **Linux x86-64 ELF (`x86_64-linux-gnu`):**
  - `-march=x86-64`: `pmovmskb` emitted, zero `ymm`/`zmm`, zero `.init_array`/`.ctors`/`.CRT$X*`/`.tls$`/`Type: TLS`.
  - `-march=x86-64-v3`: `vpmovmskb` emitted, zero `zmm`, zero constructors/TLS.
  - `-march=x86-64-v4`: `zmm` (`vpbroadcastd` + AVX-512BW) emitted, zero constructors/TLS.
- **Windows x86-64 COFF/PE (`x86_64-w64-windows-gnu`):**
  - Compiled SSE2, AVX2, and baseline dispatcher COFF objects and linked `libspl_lexical_simd.dll` via `lld`; `llvm-readobj` confirmed exported symbols (`simple_lexical_classify_span`, `simple_lexical_provider_id`, `simple_lexical_provider_reason_bytes`, `simple_lexical_last_dispatch_provider`, `simple_lexical_abi_version`) and zero `.CRT$X*`/`.tls$`/`StartAddressOfRawData:`.
  - Runtime Windows execution: `unavailable` (`wine` absent on ARM64 Linux host).
- **RISC-V 64 (`riscv64-linux-gnu` via `/usr/bin/clang-18` + `ld.lld`):**
  - `-march=rv64gcv`: `vsetvli`, `vmseq.vx`, `vsm.v` emitted, zero `.init_array`/`.ctors`/`.tdata`/`.tbss`/`Type: TLS`/undefined symbols.
  - `-march=rv64gc -DSIMPLE_LEXICAL_FREESTANDING -DSIMPLE_LEXICAL_LEVELLED`: baseline dispatcher cleanly links and falls back when `V` is absent.
- **Host ARM64 NEON (`aarch64-linux-gnu`):**
  - `cmeq` + `addp` emitted, zero constructors/TLS; DSO loads and passes `lexical_advisory_scan_v1` (`divergence_bits == 0`) and `build_structural_index_simd_with_provider`.

### 3.2 Live QEMU Freestanding Execution Parity (Functional / ISA Only)

| Emulator & CPU Model | Admitted Provider & Reason | Vector Width / Details | Verified Checks | Outcome |
|---|---|---|---|---|
| `qemu-x86_64 -cpu qemu64` | `provider=sse2` (`reason=sse2:xcr0-missing-ymm`) | 128-bit SSE2 (`2×16 B`) | `211,972` | `PASS` |
| `qemu-x86_64 -cpu Haswell` | `provider=avx2` (`reason=avx2`) | 256-bit AVX2 (`32 B`) | `211,972` | `PASS` |
| `qemu-riscv64 -cpu rv64,v=true,vlen=128` | `provider=rvv` (`reason=rvv`) | `vlmax_e8=16` | `211,972` | `PASS` |
| `qemu-riscv64 -cpu rv64,v=true,vlen=256` | `provider=rvv` (`reason=rvv`) | `vlmax_e8=32` | `211,972` | `PASS` |
| `qemu-riscv64 -cpu rv64,v=false` (`rv64gc` levelled) | `provider=scalar` (`reason=scalar:rvv-unavailable`) | Scalar fallback | `106,148` | `PASS` |
