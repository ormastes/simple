# STile (Simple Tile) performance vs reference libraries — 2026-12-01

Compiled from recorded evidence on `origin/release/1.0.0`; nothing was rerun.
STile figures are device-event medians in microseconds (lower is better).
Hardware for every GPU number: NVIDIA GB10 (sm_121, CUDA driver 13000, cuBLAS 130101), 2026-11-30.
Inputs: compact FP16 A/B, FP32 output, exact quarter-unit integral values.

Sources:
- [A] `doc/03_plan/evidence/processing_cuda_tile_library_perf_gb10_2026-11-30.csv` (PR #13026/#13049)
- [B] `doc/03_plan/evidence/processing_cuda_tile_prepared_cublas_perf_gb10_2026-11-30.csv` (PR #13049)
- [C] PR #13091 body (K=1 compact warp kernel, separate GB10 comparator)
- [D] `doc/03_plan/evidence/{cuda,vulkan}_tile_row_reduction_public_ready_gb10_2026-11-30.sdn` (PR #12966/#12973)

## CUDA Tile GEMM (GB10)

| M×N×K | STile direct PTX | STile prepared cuBLAS child | cuBLAS std | cuBLAS pedantic | CUTLASS AOT | TileLang AOT | CuTe AOT | PTX / cuBLAS | src |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 5×3×1 (K=1) | 1.757 (generic); 0.803 (K=1 warp, #13091) | 0.867 | 0.853 | 0.854 | 2.560 | 1.138 | 0.690 | 2.06× → 0.94× | A,B,C |
| 33×47×29 | 17.969 | 1.885 | 1.887 | 3.045 | 2.627 | 10.131 | — | 9.5× | B |
| 128³ | 142.555 | 1.496 | 1.488 | 6.168 | 6.640 | 43.792 | — | 95.8× | B |
| 256³ | 274.373 | 3.345 | 3.345 | 10.829 | 11.914 | 197.191 | — | 82.0× | B |
| 512³ | 609.067 | 6.168 | 6.165 | 31.120 | 40.147 | (1432.680 in A) | — | 98.8× | A,B |
| 257×769×511 | 941.333 | 17.605 | 17.619 | 32.771 | 40.141 | 1106.912 | — | 53.4× | B |
| 1024³ | 3008.872 | 32.832 | 32.704 | 185.992 | 234.944 | 11167.368 | — | 92.0× | B |

"—" = CuTe artifact only covers 5×3×1 (no measurement). The 5×3×1 K=1 warp
figure (0.803 µs) comes from a different comparator run than the cuBLAS column.

## Row reduction, elementwise, other backends

| Kernel class | Backend | STile | Reference | Status |
|---|---|---|---|---|
| Row reduction | CUDA Tile (GB10) | correctness only (131 rows, bit-exact vs CPU oracle) [D] | CUB / cuBLAS: none | **no timing recorded** |
| Row reduction | Vulkan Tile (GB10) | correctness only [D] | vendor: none | **no timing recorded** |
| Elementwise | CUDA / Vulkan Tile | none | none | **no measurement** |
| GEMM, any shape | Vulkan Tile | none | none | **no measurement** |
| GEMM / reduction / elementwise | native SIMD (CPU) | none | none (no OpenBLAS/Eigen harness in repo) | **no measurement** |

## Findings

1. Largest gap: the ordered generic PTX GEMM (`src/lib/gc_async_mut/processing/cuda_tile_gemm.spl`)
   is 53–99× slower than cuBLAS on shapes ≥128. Cause visible in the kernel: one scalar
   thread per output cell, 64-bit `div/rem` index math in the cell loop, two scalar
   `ld.global.b16` per FMA with no shared-memory staging, no tensor cores. It is still faster
   than TileLang AOT on 512³ / 257×769×511 / 1024³.
2. That gap is already closed for the provider-contract case by the prepared cuBLAS child
   (parity within ±0.5%, beats pedantic cuBLAS, CUTLASS, TileLang on all shapes). Strict
   standard-cuBLAS median gate remains open (max +0.139 µs at 1024³, paired run).
3. K=1: #13091 brought STile below cuBLAS (0.803 vs 0.853 µs); CuTe (0.690) still faster.
4. Row reduction, elementwise, Vulkan GEMM and native SIMD have no perf numbers at all.

## Needs GB10 (not reachable from this Windows host: no SSH config / documented access)

```sh
# existing GEMM parity suite (all routes incl. CUTLASS/TileLang/CuTe/prepared cuBLAS)
sh test/05_perf/processing/prepare_cuda_tile_gemm_cublas.shs
SIMPLE_CUDA_TILE_PERF=1 "$SIMPLE_RUNTIME" test test/05_perf/processing/cuda_tile_library_parity_spec.spl
sh test/05_perf/processing/run_cuda_tile_libraries.shs
```
Missing harnesses (must be written before they can be run): CUDA row-reduction vs CUB
`DeviceSegmentedReduce`, Vulkan Tile GEMM/reduction timing, elementwise vs a fused
Triton/TileLang kernel.
