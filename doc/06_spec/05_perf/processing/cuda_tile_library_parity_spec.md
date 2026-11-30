# CUDA Tile library performance

Requirement `REQ-SSPEC-PERF` covers matched CUDA library timings and correctness for [the executable spec](../../../../test/05_perf/processing/cuda_tile_library_parity_spec.spl).

## Report validation

1. Reject reports with missing or duplicate rows, incorrect output, unmatched checksums, or differing sample counts.
2. Count a slower direct Simple PTX median and reject a physical report that omits a mandatory shape or changes the fixed sampling plan.
3. When the prepared cuBLAS child is selected, report direct Simple PTX and prepared timings for every available peer. Grade the selected child against every measured reference.

## NVIDIA GB10 hardware scenario

1. Enable `SIMPLE_CUDA_TILE_PERF=1` on a qualified NVIDIA GB10 host. Use `SIMPLE_CUDA_TILE_PERF_DEVICE_UUID` if the host exposes more than one eligible GPU.
2. Supply verified local images through `SIMPLE_CUDA_TILE_PERF_CUTLASS_AOT`, `SIMPLE_CUDA_TILE_PERF_TILELANG_AOT`, `SIMPLE_CUDA_TILE_PERF_CUTE_AOT`, and `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_AOT`. Without those images, the default comparison uses direct PTX and both standard and pedantic cuBLAS. The current CuTe image covers 5×3×1.
3. Run the spec with the admitted self-hosted runtime's `test` command. Set `SIMPLE_CUDA_TILE_PERF_OUTPUT_DIR` to a new directory to retain the native runner, artifact digests, and raw results.
4. Require the independent full output oracle on every reported row. Capture and time 24 samples per lane with 256 GEMMs per graph. Alternate the two standard cuBLAS entry paths and record device and host graph submission timings.
5. Report the device median delta and ratio per shape. Any positive median delta against a graded reference fails the strict gate. Paired samples provide additional diagnostics.

The hardened child's recorded GB10 run passed 43 correctness rows. It had four slower medians against standard cuBLAS and one against CuTe. That run used the native child directly. Signed SOSIX dispatch requires separate qualification. [GB10 evidence and raw report](../../../03_plan/evidence/processing_cuda_tile_capture_bound_paired_gb10_2026-11-30.sdn)
