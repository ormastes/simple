# CUDA Tile GEMM library comparison on GB10

Run the modern SSpec with a qualified self-hosted runtime.

```sh
SIMPLE_CUDA_TILE_PERF=1 "$SIMPLE_RUNTIME" test test/05_perf/processing/cuda_tile_library_parity_spec.spl
```

The SSpec requires both cuBLAS modes by default. It reports the absolute
device time difference and Simple-to-library ratio for each measured shape
and route. Every result must match the independent oracle. A slower Simple
median fails the hardware scenario after it prints the whole comparison.
Set `SIMPLE_CUDA_TILE_PERF_CUTLASS_AOT` to an admitted local CUTLASS artifact
and use `SIMPLE_CUDA_TILE_PERF_TILELANG_AOT` and
`SIMPLE_CUDA_TILE_PERF_CUTE_AOT` for the corresponding TileLang and CuTe
artifacts. Explicitly selected artifacts must produce at least one matched row.
`SIMPLE_CUDA_TILE_PERF_REFERENCES` sets the comma-separated required routes.
`SIMPLE_CUDA_TILE_PERF_OUTPUT_DIR` keeps the exact hardware run artifacts.
`SIMPLE_CUDA_TILE_PERF_DEVICE_UUID` selects the GB10 when several are visible.

Run the host build and input oracle with
`sh test/05_perf/processing/run_cuda_tile_libraries.shs --host-only`.
Run the full physical comparison with
`sh test/05_perf/processing/run_cuda_tile_libraries.shs`.
The runner prints its evidence directory on stderr and the result CSV on
stdout. Use a fresh `--output-dir DIR` to choose an evidence directory.
Use `--uuid GPU-...` when more than one GB10 is visible. The runner selects
that UUID and verifies the CUDA context device against it.

The builder extracts the exact embedded `processing_tile_gemm` PTX from
the current checkout, JIT-loads that PTX at runtime, and uses production
plain GEMM defaults with 128 threads, 64-by-64 output tiles, a K step of 32
and ReLU off. It also assembles an SM121 cubin for inspection. The exact PTX,
source, cubin, binary, and existing native ABI header digests are recorded
in `inputs.sha256`.

The reference lanes use cuBLAS `GemmEx` with `CUBLAS_COMPUTE_32F_PEDANTIC`
and `CUBLAS_COMPUTE_32F` respectively. All lanes share compact row-major
FP16 A and B and FP32 C device allocations, one explicit CUDA stream,
alpha=1 and beta=0. Reversing A and B makes cuBLAS's column-major call
produce the same row-major C in the same storage. The seeded inputs
use positive, exactly representable multiples of 1/4. An independent
integer dot product establishes each expected element, with accumulation
order immaterial for these input bounds. A distinct poisoned output and
full readback are checked for both a direct launch and a captured graph
replay for every emitted lane and shape.
[NVIDIA cuBLAS compute types](https://docs.nvidia.com/cuda/cublas/index.html#cublascomputetype-t)

Warmups precede timing. Each sample launches a pre-instantiated CUDA graph
on the common stream. Timing uses start/stop events on that stream, amortized
per GEMM, with common graph launch cost. Samples rotate lane order. The CSV
includes raw device sample distributions as `#` lines and separately reports
median host cost of submitting one measured graph. It does not include
allocation, upload, readback, signature verification, or host SOSIX time.

Optional `--cutlass-aot PATH`, `--tilelang-aot PATH`, and `--cute-aot PATH`
select artifact lanes. Supply the existing image for the matching producer.
The runner retains and hashes a private copy of each supplied image. It requires
`rt_tile_aot_gemm_inspect_v1@@SIMPLE_TILE_AOT_1.0` and
`rt_tile_aot_gemm_submit_v1@@SIMPLE_TILE_AOT_1.0`. Each measured shape
must pass its image's own inspection on the actual allocations and then
pass the full output oracle. An absent or refused artifact produces no
timing row. Supply artifacts with `--host-only` to verify exports and
inspect the exact supported contract without submitting device work.
The SSpec gate requires each requested artifact to cover all six base
shapes and the 5×3×1 shape when CuTe is requested. The CuTe image itself
only covers 5×3×1. An artifact refusal fails this coverage gate with the
provider and shape in the diagnostic.

The fixed CuTe artifact adds a matched 5×3×1 shape only when it accepts
that shape. All baseline lanes and other eligible producers use the same
shape and input. The regular shape suite remains unchanged. The
`cutlass_aot`, `tilelang_aot`, and `cute_aot` rows measure raw artifact
dispatch. Signed deployment remains a separate qualification.

The runner holds `/tmp/simple-processing-device-qualification.lock` for
physical work. `--context-only` checks the selected GB10 with the same
`cuCtxCreate_v2` used by the Processing CUDA owner. The optional
`--primary-context` explicitly selects the primary-context diagnostic
path. A context or device failure is preserved in stderr and the outcome
record. No performance rows are produced for a failed context.
