# CUDA Tile library performance

Requirement `REQ-SSPEC-PERF` covers matched CUDA library timings and correctness for [the executable spec](../../../../test/05_perf/processing/cuda_tile_library_parity_spec.spl).

## Report validation

1. Reject reports with missing or duplicate rows, incorrect output, unmatched checksums, or differing sample counts.
2. Count a slower direct Simple PTX median and reject a physical report that omits a mandatory shape or changes the fixed sampling plan.
3. Keep both cuBLAS references mandatory and reject a missing required peer artifact before launching the native runner.
4. When the prepared cuBLAS child is selected, report direct Simple PTX and prepared timings for every available peer. Grade the selected child against every measured reference.

## NVIDIA GB10 hardware scenario

1. Enable `SIMPLE_CUDA_TILE_PERF=1` on a qualified NVIDIA GB10 host. Use `SIMPLE_CUDA_TILE_PERF_DEVICE_UUID` if the host exposes more than one eligible GPU.
2. Supply the measured peer images for the required routes. Use `SIMPLE_CUDA_TILE_PERF_CUTLASS_AOT`, `SIMPLE_CUDA_TILE_PERF_TILELANG_AOT`, and `SIMPLE_CUDA_TILE_PERF_CUTE_AOT` for the operator, TileLang, and compact 5×3×1 CuTe fixtures. Use `SIMPLE_CUDA_TILE_PERF_CUTE_TENSOROP_CUBIN` for the independent 1024³ CuTe fixture. Set `SIMPLE_CUDA_TILE_PERF_REFERENCES=cutlass_aot,tilelang_aot,cute_aot,cute_tensorop` to require all four external artifacts. Standard and pedantic cuBLAS are always required.
3. Run the spec with the admitted self-hosted runtime's `test` command. Set `SIMPLE_CUDA_TILE_PERF_OUTPUT_DIR` to a new directory to retain the native runner, artifact digests, and raw results.
4. Require the independent full output oracle on every reported row. Capture and time 24 samples per lane with 256 GEMMs per graph. Alternate the two standard cuBLAS entry paths and record device and host graph submission timings. During timing, sample compute clients on the selected device and invalidate the run if another client appears or the check fails.
5. Report the device median delta and ratio per shape. Any positive median delta against a graded reference fails the strict gate. Paired samples provide additional diagnostics.

## Prepared command identity

Set `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_AOT` to the prepared child. To validate
a tuned plain profile, also set `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_PROFILE`
and `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_SHA256`. The witness checks that the
child selected the declared exact kernel for each tuned shape and retired
through its existing owner. The selected provider timings and raw Simple PTX
timings remain visible as separate rows.

## Fused GEMM and ReLU

1. Use `SIMPLE_CUDA_TILE_PERF_RELU=1` and set `SIMPLE_CUDA_TILE_PERF_RELU_OUTPUT_DIR` to a fresh directory. The fused lane uses signed FP16 inputs and FP32 accumulation with an exact output oracle.
2. Pass the same library images with fused exports. Use `SIMPLE_CUDA_TILE_PERF_RELU_CUTE_TENSOROP_CUBIN` for the fused 1024³ CuTe image. The compact CuTe image contributes its fixed 5×3×1 shape.
3. For the prepared route, use `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_AOT`, `SIMPLE_CUDA_TILE_PERF_RELU_PREPARED_PROFILE`, and `SIMPLE_CUDA_TILE_PERF_RELU_PREPARED_SHA256`. The combined profile witnesses the authored ordered ragged kernel, the 128³ and 256³ fused kernels, the 512³ TMA kernel, and the 1024³ fused CUTLASS kernel.
4. Match the zero-workspace cuBLASLt ReLU baseline and every admitted peer under the common timing schedule and exact oracle. Require both the prepared identity record and the fixed graph command where the profile declares one.

## Recorded qualification

The recorded GB10 prepared runs produced 45 correct plain rows and 38 correct
fused rows. Plain 256³ misses TileLang. Fused 257×769×511 misses cuBLASLt.
Both authored fused cubes beat all measured peers on the prepared route.
An ordered odd-shape probe and an explicitly bounded integral comparison
have separate records. Each retains its own numerical and timing verdict.
[Raw comparison and qualification receipts](../../../03_plan/evidence/processing_cuda_tile_tuned_sspec_gb10_2026-11-30.sdn)

These measurements came from the physical CUDA comparator and its prepared
dispatch witness. The native named-callback SSpec executed all nine host
cases and skipped the two hardware cases. The native hardware cases,
canonical inline runner, and signed SOSIX replay remain separate gates.
[Native host evidence](../../../03_plan/evidence/processing_named_dataframe_and_cuda_sspec_native_2026-12-01.sdn)
