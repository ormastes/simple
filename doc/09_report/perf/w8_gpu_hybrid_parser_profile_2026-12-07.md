# Wave 8 Hybrid GPU Lexical Parser Profile & Crossover Report — 2026-12-07

**Lane:** `W8-GPU-PARSER` (`work/perf-w8-gpu-hybrid-parser-20261207`)  
**Base:** `origin/release/1.0.0`  
**Host Hardware:** Linux `aarch64` (`NVIDIA GB10`, compute capability `sm_121`, Driver `580.173.02`, CUDA `13.0.88`, `nvcc --ptx -arch=compute_80`)  
**Provider DSO:** `build/bootstrap/gpu-lexical/libsimple_gpu_lexical_provider_v1.so` (zero CUDA SDK, zero constructor, zero TLS, Driver API `dlopen("libcuda.so.1")`)  
**Specs:**
- [gpu_hybrid_parser_contract_spec.spl](../../../test/01_unit/compiler/frontend/gpu_hybrid_parser_contract_spec.spl)
- [gpu_hybrid_parser_parity_spec.spl](../../../test/02_integration/compiler/gpu_hybrid_parser_parity_spec.spl)
- [gpu_hybrid_parser_parity_spec.md](../../06_spec/02_integration/compiler/gpu_hybrid_parser_parity_spec.md)

---

## 1. Architecture & Shared Base Parser Integration

1. **Warp-per-32B-Block CUDA Kernel (`src/runtime/providers/cuda/lexical_gpu_kernel.cu`):**
   - Processes a concatenated multi-file source buffer `[total_bytes]` with a batch file-range table `[file_starts, file_lengths]` and block-prefix index `[file_block_prefix]`.
   - Each 32-thread warp scans one 32-byte block within a single file, masking unused tail lanes (`lane >= valid_bytes`) strictly to `0` so file boundaries never leak lexical state.
   - Emits all 9 exact `LexicalCandidateMasksV1` 32-bit bitmasks (`single_quote`, `double_quote`, `backslash`, `hash`, `newline`, `slash`, `star`, `braces`, `structural_delimiters`) via `__ballot_sync(0xFFFFFFFFu, ...)`, plus `byte_count`, `structural_count` (`__popc`), and `file_idx` (`12 × uint32_t` = 48 bytes per block).
2. **Resident CUDA Driver API Provider (`src/runtime/providers/cuda/lexical_gpu_provider_v1.{h,c}`):**
   - Retains CUDA context, loaded PTX module, `CUfunction`, CUDA timing events, pinned host staging (`cuMemHostAlloc`), and device buffers (`cuMemAlloc`) across batches.
   - Fails closed with `SIMPLE_GPU_LEXICAL_STATUS_UNAVAILABLE` (`-1`) if the CUDA driver is absent or forced unavailable via `simple_gpu_lexical_set_force_unavailable`.
3. **Hybrid Scanner & Shared CPU/GPU Contracts (`src/lib/nogc_async_mut/structural/parse/gpu_hybrid_scanner_v1.spl`):**
   - Preserves `FRONTEND_OFFLOAD_GPU_PARSE_AVAILABLE` (`false`) and default CPU switches untouched; batches below `min_gpu_bytes` under `AllowCpu` or under `CpuReference` perform **zero `dlopen` / CUDA calls**.
   - Exposes `gpu_hybrid_scan_batch_v1`, `build_structural_index_gpu_hybrid`, and `parse_request_gpu_hybrid` reusing `ParseRuntime`, `ParseRequest`, `ParseResult`, `parse_request_cpu_reference`, `parse_results_equal`, `StructuralIndex`, and `StageReceipt`.

---

## 2. Paired 31-Sample Host NVIDIA GB10 Sweep (`4 KiB` – `16 MiB` Real `.spl` Corpus)

Corpus: `2,967` tracked `.spl` compiler files (`42,789,812` total bytes) concatenated into multi-file batches, 3 warmups + 31 paired samples per size (`p50` and `p95` reported). Bit-exact parity (`0` block/word mismatches across all 9 masks, `byte_count`, `structural_count`, and `file_idx`) verified at every size.

### 2.1 Candidate-Mask Classification Kernel: C Scalar Baseline vs CUDA Cold vs CUDA Warm Resident

| Batch Size | Files | 32B Blocks | CPU Scalar C `p50` (`p95`) | CPU GB/s | CUDA Cold Total | CUDA Warm `H2D` `p50` | CUDA Warm `Kernel` `p50` | CUDA Warm `D2H` `p50` | CUDA Warm `Sync` `p50` | CUDA Warm Total `p50` (`p95`) | CUDA Warm GB/s | Speedup vs C Scalar (`p50`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4 KiB` | 1 | 128 | `2 µs` (`3 µs`) | 2.05 | `180,910 µs` | `7 µs` | `6 µs` | `3 µs` | `0 µs` | `21 µs` (`23 µs`) | 0.20 | **`0.10×` (CPU faster)** |
| `16 KiB` | 1 | 512 | `10 µs` (`14 µs`) | 1.64 | `176,315 µs` | `7 µs` | `6 µs` | `3 µs` | `0 µs` | `23 µs` (`25 µs`) | 0.71 | **`0.43×` (CPU faster)** |
| `64 KiB` | 2 | 2,049 | `49 µs` (`65 µs`) | 1.34 | `176,772 µs` | `7 µs` | `6 µs` | `5 µs` | `0 µs` | `28 µs` (`31 µs`) | 2.34 | **`1.75×` (GPU faster)** |
| `256 KiB` | 25 | 8,206 | `264 µs` (`280 µs`) | 0.99 | `178,830 µs` | `10 µs` | `8 µs` | `16 µs` | `0 µs` | `60 µs` (`62 µs`) | 4.37 | **`4.40×` (GPU faster)** |
| `1 MiB` | 105 | 32,818 | `1,172 µs` (`1,180 µs`) | 0.89 | `178,048 µs` | `27 µs` | `22 µs` | `36 µs` | `0 µs` | `208 µs` (`217 µs`) | 5.04 | **`5.63×` (GPU faster)** |
| `4 MiB` | 333 | 131,233 | `4,837 µs` (`4,861 µs`) | 0.87 | `190,392 µs` | `85 µs` | `72 µs` | `107 µs` | `0 µs` | `950 µs` (`1,005 µs`) | 4.42 | **`5.09×` (GPU faster)** |
| `16 MiB` | 1,037 | 524,787 | `19,266 µs` (`19,486 µs`) | 0.87 | `221,263 µs` | `299 µs` | `337 µs` | `416 µs` | `0 µs` | `3,695 µs` (`3,801 µs`) | 4.54 | **`5.21×` (GPU faster)** |

### 2.2 Simple Cranelift JIT WFFI Raw Dispatch (`gpu_hybrid_scan_raw_bench_v1`)

Measured via `/home/yoon/dev/simple/bin/simple run` (Cranelift JIT, `SIMPLE_LIB=src`) calling `simple_cpu_lexical_scan_batch_c` vs `simple_gpu_lexical_scan_batch` over raw staging pointers (`3` warmups, `31` samples):

| Batch Size | Files | CPU Scalar C via WFFI `p50` (`p95`) | CUDA Warm via WFFI `p50` (`p95`) | Speedup (`p50`) |
|---|---:|---:|---:|---:|
| `4 KiB` | 1 | `2 µs` (`5 µs`) | `21 µs` (`23 µs`) | `0.10×` |
| `16 KiB` | 1 | `10 µs` (`16 µs`) | `23 µs` (`25 µs`) | `0.43×` |
| `64 KiB` | 4 | `51 µs` (`69 µs`) | `27 µs` (`30 µs`) | `1.89×` |
| `256 KiB` | 16 | `279 µs` (`295 µs`) | `58 µs` (`60 µs`) | `4.81×` |
| `1 MiB` | 64 | `1,214 µs` (`1,233 µs`) | `204 µs` (`219 µs`) | `5.95×` |
| `4 MiB` | 256 | `4,902 µs` (`4,940 µs`) | `956 µs` (`1,061 µs`) | `5.13×` |
| `16 MiB` | 1,024 | `19,682 µs` (`19,806 µs`) | `3,716 µs` (`4,370 µs`) | `5.30×` |

### 2.3 End-to-End Simple JIT Hybrid Batch with Per-File 22-State Composition (`gpu_hybrid_scan_batch_with_options_v1`)

Measured via `/home/yoon/dev/simple/bin/simple run` (Cranelift JIT, `retain_block_structs: false`, `31` samples) including Simple-side buffer flattening + per-file 22-state `compose_us`:

| Batch Size | Files | Blocks | Simple CPU Scalar `p50` (`p95`) | CUDA Cold Total | GPU `H2D` `p50` | GPU `Kernel` `p50` | GPU `D2H` `p50` | Simple `Compose` `p50` | GPU Hybrid End-to-End `p50` (`p95`) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4 KiB` | 3 | 129 | `691 µs` (`2,125 µs`) | `301,720 µs` | `9 µs` | `7 µs` | `3 µs` | `608 µs` | `666 µs` (`801 µs`) |
| `16 KiB` | 6 | 516 | `4,673 µs` (`6,466 µs`) | `180,865 µs` | `16 µs` | `11 µs` | `3 µs` | `4,519 µs` | `4,689 µs` (`9,213 µs`) |
| `64 KiB` | 13 | 2,055 | `26,005 µs` (`42,063 µs`) | `197,348 µs` | `14 µs` | `13 µs` | `5 µs` | `24,414 µs` | `24,865 µs` (`26,597 µs`) |
| `256 KiB` | 46 | 8,215 | `121,274 µs` (`210,137 µs`) | `393,000 µs` | `16 µs` | `17 µs` | `10 µs` | `116,956 µs` | `118,140 µs` (`211,037 µs`) |
| `1 MiB` | 91 | 32,812 | `549,659 µs` (`585,538 µs`) | `1,067,071 µs` | `34 µs` | `23 µs` | `36 µs` | `530,565 µs` | `536,985 µs` (`560,480 µs`) |

---

## 3. Fine-Grained GPU Crossover Point on NVIDIA GB10

Fine-grained 31-sample sweep across `16 KiB` – `64 KiB` (`simple_cpu_lexical_scan_batch_c` vs warm resident `simple_gpu_lexical_scan_batch`):

| Batch Size | Bytes | CPU Scalar C `p50` | CUDA Warm Resident `p50` | Speedup | Winner |
|---|---:|---:|---:|---:|---|
| `16 KiB` | 16,384 | `10 µs` | `23 µs` | `0.43×` | CPU |
| `24 KiB` | 24,576 | `15 µs` | `24 µs` | `0.62×` | CPU |
| `32 KiB` | 32,768 | `21 µs` | `24 µs` | `0.88×` | CPU |
| **`40 KiB`** | **40,960** | **`26 µs`** | **`25 µs`** | **`1.04×`** | **GPU (Crossover)** |
| `48 KiB` | 49,152 | `33 µs` | `26 µs` | `1.27×` | GPU |
| `56 KiB` | 57,344 | `40 µs` | `27 µs` | `1.48×` | GPU |
| `64 KiB` | 65,536 | `47 µs` | `28 µs` | `1.68×` | GPU |

---

## 4. Honest Conclusions & Threshold Recommendations

1. **Exact NVIDIA GB10 Candidate-Mask Crossover (`~40 KiB`, `40,960 bytes`):**
   - For batches `< 40 KiB` (`4 KiB`–`32 KiB`), CUDA warm launch + H2D/D2H staging (`21–24 µs` floor) is **slower** than C scalar CPU scanning (`2–21 µs`), and cold CUDA context initialization costs `~176–221 ms`.
   - At **`40 KiB`** (`40,960 bytes`), warm resident CUDA crosses over C scalar (`25 µs` vs `26 µs`, `1.04×`), scaling to **`5.04 GB/s` (`5.63×`)** at `1 MiB` and **`4.54 GB/s` (`5.21×`)** at `16 MiB`.
   - Recommended conservative `min_gpu_bytes` policy for warm resident sessions: **`65,536` bytes (`64 KiB`)** (where GPU already achieves `1.68×–1.89×` margin over C scalar); cold one-shot invocations should stay on CPU unless amortizing across multi-MiB batches or resident compilation daemons.
2. **End-to-End Bottleneck in Simple JIT (`compose_us`):**
   - In `gpu_hybrid_scan_batch_with_options_v1`, Simple's sequential 22-state `lexical_block_summary_scalar_v1` loop (`compose_us = 24,414 µs` at `64 KiB`, `530,565 µs` at `1 MiB`) currently accounts for **~98.8%** of end-to-end runtime because blocks containing newlines, quotes, or `#` fall back to byte-by-byte Simple iteration with per-block `[u8]` slice allocations.
   - Moving the 22-state transition prefix composition into native C / GPU warp-prefix scan in a follow-up wave will unlock the full `5×`+ end-to-end speedup observed at the WFFI raw boundary.
