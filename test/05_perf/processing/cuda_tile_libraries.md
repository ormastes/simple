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
`SIMPLE_CUDA_TILE_PERF_REFERENCES=cutlass_aot,tilelang_aot,cute_aot` requires the
three external images in addition to the two cuBLAS references that every run
requires. The SSpec reports a missing image before launching the harness.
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
The runner rechecks the executable, PTX, runtime libraries, and every retained
peer image after a successful inspection or device run. A changed digest rejects
the report.
The suite always measures six base shapes and the compact 5×3×1 shape.
SSpec requires each requested artifact to cover the base and compact shapes.
CuTe covers only 5×3×1. An artifact refusal fails the coverage gate for its
provider and shape.

`simple_ptx` preserves the guarded release K=1 entry on the compact shape
and the generic entry elsewhere. `simple_ptx_retained` loads the release
5×3 companion as a separate PTX module and measures its plain three-pointer
entry with one block and block axes 3×5×1. The harness verifies loaded
function names and packet layouts, then checks the actual captured function
and dimensions for every Simple kernel node. SSpec requires matching entry
and geometry receipts for both compact timing rows. It grades the retained
compact median against every measured peer on that shape and keeps the
existing selected route and strict comparison on the six base shapes.

All compact lanes use the same resident operands, plain FP16×FP16→FP32 GEMM,
and exact CPU oracle. Preparation, allocation, copies, and SOSIX ticket
handling are outside the in-graph device interval. The host graph submission
column measures graph submission only. `cutlass_aot`, `tilelang_aot`, and
`cute_aot` measure raw artifact dispatch. The report does not establish
end-to-end or signed deployment performance.

The runner holds `/tmp/simple-processing-device-qualification.lock` for
physical work. A timed run records compute-process snapshots before and after
execution. A busy or unavailable post-run snapshot leaves the CSV available
for diagnosis and fails device qualification. `--context-only` checks the
selected GB10 with the same
`cuCtxCreate_v2` used by the Processing CUDA owner. The optional
`--primary-context` explicitly selects the primary-context diagnostic
path. A context or device failure is preserved in stderr and the outcome
record. No performance rows are produced for a failed context.

### Prepared cuBLASLt artifact profiles

Set `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_AOT` to the exact prepared child
image. Select `SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_PROFILE` as
`gb10-odd-plain-lt`, `gb10-odd-256-plain-lt`, or `gb10-measured-plain-lt` and set
`SIMPLE_CUDA_TILE_PERF_SIMPLE_CUBLAS_SHA256` to the admitted image hash.
The measured profile selects cuBLASLt at 128³, 256³ and 257×769×511.
The other measured shapes retain GemmEx. The direct shell runner accepts the equivalent `--simple-cublas-profile`
and `--simple-cublas-sha256` flags. Set the regular peer artifact variables
to include the existing CUTLASS, TileLang and CuTe comparisons.

The runner preserves a copy of the child. A separate untimed invocation
witnesses that copy's prepared ABI calls and actual vendor entry, checks the
output oracle, and records the captured kernel name and launch geometry.
The timed invocation uses the same staged child without a debugger. It
checks the same oracle and records the same graph realization. The runner
requires the trace and timed realization to agree before it emits the
artifact and vendor receipts. The SSpec verifies those receipts and keeps
the same strict median threshold against all admitted peers.

This evidence covers graph timing through the prepared production DSO and
its versioned executor entry points. The signed public SOSIX fixture
provides separate evidence for admission, leases and tickets.

## Fused GEMM and ReLU

Set `SIMPLE_CUDA_TILE_PERF_RELU=1` for the separate fused SSpec example, or
pass `--relu` to the runner. Select the same optional artifact paths to measure
their versioned fused inspect and submit exports. The fused example writes to
`SIMPLE_CUDA_TILE_PERF_RELU_OUTPUT_DIR` if set. It compares native cuBLASLt
ReLU with zero workspace and no split K, public Simple PTX with its ReLU
argument set, and the supplied prepared or library fused entries. Providing a
CuTe artifact adds the fixed 5×3×1 shape and its retained Simple ReLU entry.
For the opt-in prepared fused witness, set
`SIMPLE_CUDA_TILE_PERF_RELU_PREPARED_PROFILE` to
`gb10-candidate-512-tma-relu-1024-cutlass-stage2` and
`SIMPLE_CUDA_TILE_PERF_RELU_PREPARED_SHA256` to the exact prepared child
digest. The corresponding runner arguments are `--relu`,
`--simple-cublas-profile` and `--simple-cublas-sha256`. The witness
checks the ReLU-only prepare request and versioned submit symbol, then
requires the 512³ TMA entry, live maps and exact captured launch geometry.
With that profile, other fused shapes are witnessed through cuBLASLt.
Select `gb10-candidate-ordered-ragged-512-tma-relu-1024-cutlass-stage2` in
the plain or fused prepared profile setting to also require the exact
33×47×29 ordered kernel and its three captured operands. Use the digest
of the child built with that profile. The fused receipt has its own scope,
and the plain profile settings remain independent.

Alternating positive and negative rows of exact signed FP16 operands make
skipping ReLU fail the independent oracle. All routes use the same resident
buffers. The runner checks direct output and poisoned graph replay before
emitting timing rows. The fused SSpec checks its own shape and route coverage,
release entry receipts and correctness digests, and applies the same exact
strict median comparison. The plain report and its all-peer gate are
independent.

### Optional TileLang Tensor Core reference

The ordered TileLang child remains a separate comparison artifact. This
fixture builds a Tensor Core reference for the same compact FP16-input,
FP32-accumulation/output benchmark contract. The ordered child retains
its contract for arbitrary inputs.

Use Python 3.12 on Linux AArch64, CUDA 13.0.88, and a local wheelhouse
matching `fixtures/tilelang_tensorop_wheels.sha256`. The recipe checks every
wheel and installs its environment offline. It emits and checks ten native
SM121 kernels, then exercises the versioned submit ABI with a mocked CUDA
launch. The checks cover both epilogues, mask fallback, aligned dispatch,
context and stream rejection, and submission failure phases.

```sh
sh test/05_perf/processing/fixtures/build_tilelang_tensorop_peer.shs \
   /tmp/new-tilelang-tensorop /path/to/pinned-wheels
```

Select the resulting `libsimple_tilelang_tensorop_peer.so` with the existing
`--tilelang-aot` argument or `SIMPLE_CUDA_TILE_PERF_TILELANG_AOT`. This
explicit choice works for plain and fused comparisons. Exact 128³, 256³,
512³, and 1024³ shapes with aligned buffers use the 32×64×32 three-stage
pipeline. Other compact shapes use masked loads and clipped stores. The
hosted check records the image hash. Build into a second fresh output
directory from the same checkout and use `cmp` on the two images to check
reproducibility. A separate physical comparison establishes correctness and
timing for its exact image.

### Optional CuTe Tensor Core comparison

For the separate 1024³ comparator, pass `--cute-tensorop-cubin PATH` to the
full runner. It copies and hashes the native SM121 image before accepting it.
The path must select the independently generated plain or fused image for
the requested operation.

| Operation | CuTe DSL 4.4.1 cubin SHA-256 |
| --- | --- |
| Plain GEMM | `a7b5748c6dfa9bc6a5460ff8e82c368acd18f697e515d38c5afa5f7b3be8bf00` |
| GEMM with ReLU | `50efd4d89cbe8ee149a271f39c9ee47f5555700055aa2ea677182db6c397029b` |

Reproduce both images on Linux AArch64 with CUDA 13.0.88, an existing
Python 3.12 virtual environment, and the seven wheels in
`fixtures/cute_tensorop_wheels.sha256`. Use the CUTLASS tree at
`4faf1a1568cf1e4ad8ff71846a13e16f2a6a6f6b`. The fixture verifies the
official Ampere TensorOp example and the installed wheel bytes. It retains
its generated MLIR, PTX, cubin, and device-open trace. The compile uses the
pinned CUDA toolkit driver stub and storage-free operands.

```sh
CUTE_TENSOROP_PYTHON=/path/to/cute-venv/bin/python \
sh test/05_perf/processing/fixtures/build_cute_tensorop_cubins.shs \
   /tmp/new-cute-tensorop /path/to/cutlass /path/to/pinned-wheels
```

The output files are `cute_tensorop_plain.cubin` and
`cute_tensorop_relu.cubin`. A digest change fails the build so the
runner's pinned identity and the original device evidence stay aligned.

The benchmark's CUDA Driver owner checks the parameter layout and available
shared memory before capturing. The generated launch uses three device
pointers and an i32 raster factor of 8, grid 64×1×1, block 128×1×1, and
65,536 bytes of dynamic shared memory. The comparator uses the same
correctness oracle and event timing as the other routes. The existing
`--cute-aot` child still covers only its fixed 5×3×1 shape and can appear
alongside this comparison. The 1024³ option is a standalone benchmark lane.
The host-only fixture uses mocked Driver calls. Physical correctness and
timing require a separate run.

Before timing, every captured CuTe kernel must reference the same resident
A, B, and C buffers and raster factor 8. The checker reads both driver
representations of the graph arguments. [CUDA Driver graph API](https://docs.nvidia.com/cuda/cuda-driver-api/cuda_driver_api/group__CUDA__GRAPH.html)

For the SSpec, set `SIMPLE_CUDA_TILE_PERF_CUTE_TENSOROP_CUBIN` to select the
plain 1024³ cubin or `SIMPLE_CUDA_TILE_PERF_RELU_CUTE_TENSOROP_CUBIN` to select
the fused one. The plain reference list accepts `cute_tensorop` as a required
peer. The SSpec requires the exact 1024³ receipt and scores that row with the
same strict median gate. The fixed 5×3×1 CuTe peer can run alongside it.

### Historical physical GB10 comparison results

The published physical runs **fail strict all-shape parity**. Plain
256×256×256 and fused 257×769×511 missed the fastest applicable reference.
These are direct comparator receipts from the earlier harness. The current
native SSpec has a mixed-sign K fused fixture and needs independent
physical evidence. The strict median comparison remains unchanged.

The plain receipt contains 45 exact-oracle timing rows. The fused receipt
contains 38. The table shows the selected Simple route and its fastest
applicable comparison for each shape. Host submission is a separate CSV
column. The nominal event resolution is reported for interpretation and
does not change the gate.

| Operation | Selected Simple device median | Fastest comparison | Strict result |
|---|---:|---|---|
| Plain 5×3×1 | 0.648375 µs | `cute_aot` 0.688000 µs | Pass |
| Plain 33×47×29 | 1.040312 µs | `tilelang_aot` 1.464437 µs | Pass |
| Plain 128×128×128 | 1.264438 µs | `tilelang_aot` 1.361437 µs | Pass |
| Plain 256×256×256 | 2.728687 µs | `tilelang_aot` 1.849625 µs | Fail |
| Plain 512×512×512 | 5.793500 µs | `cublas_32f` 5.869750 µs | Pass |
| Plain 257×769×511 | 14.146000 µs | `tilelang_aot` 16.464188 µs | Pass |
| Plain 1024×1024×1024 | 28.116249 µs | `cublas_32f` 31.900750 µs | Pass |
| Fused 5×3×1 | 0.631812 µs | `cute_relu_aot` 0.672063 µs | Pass |
| Fused 33×47×29 | 0.976125 µs | `tilelang_relu_aot` 1.436625 µs | Pass |
| Fused 128×128×128 | 1.159688 µs | `tilelang_relu_aot` 1.929250 µs | Pass |
| Fused 256×256×256 | 1.911875 µs | `tilelang_relu_aot` 2.616500 µs | Pass |
| Fused 512×512×512 | 5.800625 µs | `tilelang_relu_aot` 9.452438 µs | Pass |
| Fused 257×769×511 | 13.175875 µs | `cublaslt_relu` 13.175250 µs | Fail |
| Fused 1024×1024×1024 | 27.198751 µs | `cute_tensorop_relu` 34.836501 µs | Pass |

An authored plain 256³ candidate reached 1.861 µs and missed TileLang by
0.016 µs in its matched run. Both prepared fused cubes passed independent
device dispatch and retirement checks on those historical inputs.

- [Plain timing rows](../../../doc/03_plan/evidence/processing_cuda_tile_combined_prepared_plain_gb10_2026-12-01.csv)
- [Fused timing rows](../../../doc/03_plan/evidence/processing_cuda_tile_prepared_fused_128_256_gb10_2026-12-01.csv)
- [Full comparison receipts](../../../doc/03_plan/evidence/processing_cuda_tile_tuned_sspec_gb10_2026-11-30.sdn)
