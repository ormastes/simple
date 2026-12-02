# Direct CUDA Tile GEMM misses NVIDIA library performance on GB10

The direct Simple PTX path passed the output oracle for all seven workloads and missed every standard and pedantic cuBLAS median. On the GPU event measure, the gap to standard cuBLAS ranged from 2.06× to 98.73×. CUDA graph submission took roughly 1.5–1.7 µs per graph on the representative square shapes. [Measured receipt](../../03_plan/evidence/processing_cuda_tile_library_perf_gb10_2026-11-30.sdn)

| Shape M×N×K | Simple PTX µs | cuBLAS standard µs | cuBLAS pedantic µs | CUTLASS µs | TileLang µs | CuTe µs |
|---|---:|---:|---:|---:|---:|---:|
| 5×3×1 | 1.757 | 0.853 | 0.854 | 2.560 | 1.138 | 0.690 |
| 33×47×29 | 17.875 | 1.885 | 3.028 | 2.628 | 10.162 | |
| 128×128×128 | 142.512 | 1.481 | 6.192 | 6.640 | 43.869 | |
| 256×256×256 | 270.678 | 3.337 | 10.505 | 11.856 | 194.510 | |
| 512×512×512 | 609.749 | 6.176 | 31.120 | 40.144 | 1432.680 | |
| 257×769×511 | 911.723 | 17.392 | 32.971 | 40.123 | 1103.632 | |
| 1024×1024×1024 | 2992.040 | 33.304 | 185.544 | 234.128 | 11030.584 | |

Blank CuTe cells are outside the retained artifact's fixed shape. The benchmark uses compact FP16 inputs, FP32 output and exact quarter-unit values. The operand numerators lie between 1 and 7 in quarter units. At depth 1024 the integer sum is bounded by 50,176, which is inside the exact FP32 range. Addition order has no effect on this corpus. The result cannot establish parity for arbitrary ordered FP32 accumulation or configured end-to-end SOSIX launch latency.

An admitted fast route needs a prepared native library handle scoped to the selected CUDA context and stream. Preparation must finish before ticket acceptance. Retirement must wait for known completion and keep the provider generation pinned on failure. Compare the prepared Simple route directly with the same vendor operation and retained workspace policy. Preserve the ordered Tile route for requests that cannot use the provider's numerical contract. [Performance SSpec](../../../test/05_perf/processing/cuda_tile_library_parity_spec.spl)

A prepared cuBLAS child using the same standard API and 32 MiB workspace matched all outputs on seven integral-input shapes. Four medians were faster or tied and three were slower by at most 0.52%. At 256×256×256, direct PTX took 274.373 µs and the prepared child and direct cuBLAS both took 3.345 µs. The strict median gate remains open. [Prepared child receipt](../../03_plan/evidence/processing_cuda_tile_prepared_cublas_perf_gb10_2026-11-30.sdn)

With timed events inside each graph, the prepared child had five medians no slower than direct cuBLAS and two slower. The two slower medians were 0.008 µs at 512³ and 0.029 µs at 257×769×511, within the observed sample spread. The strict median criterion remains open. The extra event nodes increased measured host graph submission from about 1.6 µs to about 4.2 µs on representative runs. These measurements exercised the C++ child directly. Signed Simple/SOSIX dispatch needs its own timing run. [Prepared child receipt](../../03_plan/evidence/processing_cuda_tile_prepared_cublas_perf_gb10_2026-11-30.sdn)

The hardened child passed all 43 correctness rows with the fixed paired schedule. It was slower than direct standard cuBLAS on four of seven medians, with a maximum difference of 0.139 µs at 1024³. It beat all seven measured pedantic cuBLAS, CUTLASS, and TileLang medians. The single CuTe case was faster than the child at 5×3×1. The strict standard cuBLAS gate remains red. [Fixed paired receipt and raw report](../../03_plan/evidence/processing_cuda_tile_capture_bound_paired_gb10_2026-11-30.sdn)

At 1024³, the median of the 12 paired differences was +0.176 µs when direct cuBLAS ran first and −0.007 µs when the prepared child ran first. The corresponding 12 adjacent AB/BA averages had a median of +0.065 µs, with 8 positive averages. The archived launch-order split leaves the cause of the strict miss open. Repeat on an idle device with both starting orders, and compare the untimed graph arguments before attributing a persistent difference to the prepared route. [Archived device samples](../../03_plan/evidence/processing_cuda_tile_capture_bound_paired_gb10_2026-11-30.csv)

A fresh GB10 run captured all seven release-selected entries and passed the oracle on all 43 timing rows. The compact raw K=1 route is faster than both cuBLAS modes, CUTLASS, and TileLang for 5×3×1. It remains 0.125 µs slower than CuTe. Across all matched workloads, raw Simple met the strict gate in 7 of 29 comparisons and prepared cuBLAS in 23 of 29. The largest prepared-child gap to standard cuBLAS was 0.022 µs. [Release-entry report](../../03_plan/evidence/processing_cuda_tile_release_entry_perf_gb10_2026-11-30.sdn)

The private one-block dispatcher passed 119 shapes in both epilogues on GB10. Its 5×3×1 median was 0.641 µs versus 0.681 µs for CuTe. Preserve the public guard and enforce fixed geometry in the prepared owner before using this result to qualify the public route. Mixed FMA measured essentially the same private latency. [Private dispatch receipt](../../03_plan/evidence/processing_cuda_tile_private_fixed_gb10_2026-11-30.sdn)
