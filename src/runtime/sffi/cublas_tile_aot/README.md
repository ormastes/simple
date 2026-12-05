# Optional prepared cuBLAS Tile child

Build the Linux AArch64 CUDA 13.0 artifact offline from the repository root.

```sh
sh src/runtime/sffi/cublas_tile_aot/build_simple_cublas_tile_aot.shs /tmp/simple-cublas-tile
```

The output directory must be new. The recipe records the compiler version and
exact argument vector, hashes the direct source, ABI, toolchain, and dependency
inputs, and verifies the SONAME, versioned exports, and direct dependencies.
It links the specified CUDA SDK and driver files by absolute path and rejects
embedded runtime search paths. The deployment environment must admit and
resolve the measured CUDA library closure separately. Set
`CUDA_TOOLKIT_TARGET` and `CUDA_DRIVER_LIBRARY` to absolute paths to select a
different CUDA 13.0 installation or driver. `CXX` defaults to `clang++`.

Run the same command with a second new output directory and compare the two
`libsimple_cublas_tile_aot.so` files with `cmp`. Artifact bytes are qualified for
the exact recorded inputs. Reproducibility alone does not admit, sign, or
qualify the child on a device.

The prepared child owns a private 32 MiB workspace for plain GEMM. Its ABI
reports caller workspace as zero. Keep the image, original context and stream,
input/output allocations, and graph state pinned through their last use.
Prepare and retire require an idle stream outside capture. A nonzero retire
result retains the route. Captured submissions use the optional versioned
`rt_tile_aot_executor_begin_capture_v1` on an idle explicit stream. It binds
the capture ID to the already verified context and stream. The caller ends
capture and destroys all graph uses before retiring the plan. Active capture
or outstanding stream work can be resolved before retrying. If the original
owner starts retirement outside capture while work is pending, the plan stops
accepting more submissions until retirement succeeds. Ambiguous vendor teardown
errors keep the child and
remaining resources pinned, with the original raw error reported again.

## Hosted lifecycle test

The runner builds the exact native DSO twice, compares the bytes, and checks
that the host interposer covers every imported CUDA and cuBLAS entry. It
verifies plain launch, capture cleanup, partial-prepare rollback, and ReLU
descriptor and teardown behavior in separate processes. The ReLU launch is
mocked, so this establishes host ABI behavior only.

```sh
sh test/03_system/feature/processing/fixtures/run_cublas_tile_aot_lifetime_host.shs   /tmp/simple-cublas-tile-host-qualification [EXPECTED_CHILD_SHA256]
```

Replace the optional argument with a previously qualified image SHA-256 when
checking identity against device evidence. The new output directory retains
both builds, individual case logs, hashes and a qualification receipt.

## Optional GB10 plain GEMM profile

Append `--gb10-odd-plain-lt` to the build command to produce a distinct image
for the measured CUDA library closure. The build verifies the driver, cuBLAS,
and cuBLASLt input hashes and records the profile in `profile.sdn`. Admit and
sign this image through the existing CUDA Tile deployment path, using that
same dependency closure.

The profile applies to compact plain FP16 × FP16 GEMM with FP32 accumulation
and output, at exact `m=257, n=769, k=511` on GB10. Prepare checks CUDA and
cuBLASLt versions, the device, the fixed heuristic ordinal and algorithm ID,
the exact descriptors, and zero workspace and split reduction requirements.
The live operands must meet the measured 256-byte alignment. Other shapes,
versions, alignments, or a refused heuristic use the existing prepared
GemmEx route. A failed launch retains the existing uncertain state and
requires retirement. Preparing both epilogues shares the cuBLASLt handle and
layouts while retaining each operation's own descriptor and algorithm.

Run the host lifecycle suite for this profile by setting
`SIMPLE_CUBLAS_TILE_TEST_PROFILE=gb10-odd-plain-lt`. For device qualification,
pass this exact image as the prepared cuBLAS AOT artifact to
`test/05_perf/processing/run_cuda_tile_libraries.shs`. Keep the independent
oracle, strict thresholds and empty pre/post compute-client snapshots.

Append `--gb10-odd-256-plain-lt` to opt into both measured plain GEMM routes.
This profile additionally admits exact `m=n=k=256` with the pinned
algorithm key `67:317:35:1:0:0:29:0:0` (ID, tile, stages, split K, reduction,
CTA swizzle, custom option, inner shape, and cluster shape). Prepare searches
at most 16 heuristic entries for that exact configuration. A missing or
refused match uses the prepared GemmEx route. The odd-only profile still
selects only its original shape. The default recipe uses GemmEx for plain
GEMM.

Set `SIMPLE_CUBLAS_TILE_TEST_PROFILE=gb10-odd-256-plain-lt` for the hosted
fixture. It checks selection when a different configuration has the same
algorithm ID, fallback when the exact key is absent, and a neighboring
extent outside the profile. Physical qualification must use the exact built
and admitted artifact.

Append `--gb10-measured-plain-lt` to opt into the odd and 256 cubed routes
plus the independently measured 128 cubed route. The 128 cubed key is
`67:11:35:1:0:0:2:0:0`. Prepare accepts the exact returned key or derives
it from the exact measured 16×32 seed by selecting its advertised 32×32
tile. It checks the full configured key and the exact FP16/FP32 descriptor
with zero workspace and no split reduction before binding the algorithm.
A refused tile, missing key, mismatched extent, or unaligned live operands
use the existing prepared GemmEx path. Other shapes, including 512 cubed,
continue to use their existing path.

Use `SIMPLE_CUBLAS_TILE_TEST_PROFILE=gb10-measured-plain-lt` to run
the hosted suite for this image. Device qualification and signing bind the
exact new image and its existing pinned dependency closure.

The experimental `--gb10-candidate-1024-cutlass` profile extends the measured
plain profile with one exact GB10 plain 1024³ candidate. It requires the pinned
CUTLASS checkout and the archived screened SM121 cubin. The recipe verifies both
inputs before embedding the image.

```sh
GB10_CUTLASS_SOURCE=/absolute/pinned/cutlass \
GB10_CUTLASS_SCREEN_CUBIN=/absolute/screened/tile_1024.2.sm_121.cubin \
sh src/runtime/sffi/cublas_tile_aot/build_simple_cublas_tile_aot.shs \
   /tmp/simple-cublas-tile-cutlass --gb10-candidate-1024-cutlass
```

Prepare binds one CUTLASS 64×128×32 three-stage entry and verifies its sole
368-byte kernel parameter. The plan owns the CUDA module until retirement and
uses no GEMM workspace for this entry. The FP16 inputs and FP32 output must be
compact and 16-byte aligned. The child continues to use its existing context,
stream, capture, and live span checks. The public ABI and other profiles are
unchanged.

Use `SIMPLE_CUBLAS_TILE_TEST_PROFILE=gb10-candidate-1024-cutlass` for host
lifecycle qualification. For a device comparison, pass the exact child image
as `--simple-cublas-aot` with `--simple-cublas-profile gb10-candidate-1024-cutlass`
and `--simple-cublas-sha256` set to the child's SHA-256. The witness checks the
actual bound CUDA function and launch geometry. The archived screen qualifies
the standalone kernel. Signing, the prepared-route holdout, and the full
library parity run require their own evidence before changing the default.

The experimental `--gb10-candidate-512-tma-1024-cutlass` profile adds one
plain 512×512×512 FP16-input, FP32-output route to the experimental 1024
profile. Its embedded SM121 cubin is rebuilt from `gb10_tma_512_v1.cu` and
must match the screened SHA-256. To supply those same screened bytes instead,
set `GB10_TMA512_SCREEN_CUBIN` to the absolute input path. The two 1024
CUTLASS inputs above still apply.

The 512 route requires the admitted GB10 environment, exact kernel ABI and
resource footprint, live caller-owned device spans, and 256-byte alignment.
Each call encodes four tensor maps from that call's A/B addresses before
issuing one kernel on the bound stream. This route uses zero workspace.
Descriptor refusal is pre-submission. Launch or module-teardown uncertainty
retains the existing owner rules. Other dimensions and ReLU retain their
previous routes.

Use `SIMPLE_CUBLAS_TILE_TEST_PROFILE=gb10-candidate-512-tma-1024-cutlass`
for the hosted lifetime test. The performance lane takes the exact child
digest and `--simple-cublas-profile gb10-candidate-512-tma-1024-cutlass`.
It checks the TMA entry name, single-kernel graph geometry, and current
buffer addresses observed at tensor-map encoding. Capture-time CPU
submission latency is reported separately from graph replay. The profile
requires prepared-route device qualification before a performance claim.

Select `--gb10-candidate-512-tma-1024-cutlass-stage2` to retain the 512
TMA route and bind the independently screened two-stage SM121 CUTLASS
64×128×32 image at 1024³. Supply its cubin with
`GB10_CUTLASS_SCREEN_CUBIN` (SHA-256
`a676d7a8d3aca7c508fdbdf6104e9da3808e0d1911c96bb2a5168f6b4adaa6ec`).
The driver uses the two-stage CUTLASS Params constructor and launches a
16×8 grid of 128 threads with 24,576 dynamic shared bytes. The signed
prepared profile has its own artifact digest and requires its own device
measurement.

The opt-in `--gb10-candidate-512-tma-relu-1024-cutlass-stage2` profile
inherits the two-stage profile's plain routes and adds fused TMA only to
ReLU-only 512³ plans. Plain and fused 512³ use separately pinned cubins.
Set `GB10_TMA512_RELU_SCREEN_CUBIN` to supply the screened fused image,
or build it offline from `gb10_tma_512_v1.cu`. Its required SHA-256 is
`83421f03a0572cbda96e593813ad390b21afe46cf29c0930d3156741605c739b`.

The fused plan encodes the same four maps from validated live inputs and
launches one kernel using the ordered ReLU epilogue. Mixed-operation plans
continue through the existing cuBLAS policies. Prepared qualification checks
the versioned ReLU submit path and the exact fused graph. The independently
timed standalone cubin has its own evidence.


The opt-in `--gb10-candidate-ordered-ragged-512-tma-relu-1024-cutlass-stage2`
profile also selects the exact native ordered kernel for plain-only and
ReLU-only 33×47×29 plans. It keeps increasing-K FP32 multiply and add with
contraction disabled. Mixed-operation and other shapes retain the prior
profile's policy. Build with the pinned toolkit or set
`GB10_ORDERED_RAGGED_SCREEN_CUBIN` to the screened image. Its required
SHA-256 is `58a76f3f4940dee679f53100793c78c6a71362a1b275a5e29b9b219c875ae399`.
The prepared graph witness checks the selected entry, 33 blocks of 64
threads, zero dynamic shared bytes and the three matched device addresses.
The standalone device timings and prepared profile timings are separate
evidence.

Select the experimental `--gb10-candidate-512-tma-relu-1024-cutlass-relu-stage2`
profile to add the qualified fused CUTLASS cubin for ReLU-only 1024³ requests.
Supply the exact cubin with `GB10_CUTLASS_1024_RELU_SCREEN_CUBIN` (SHA-256
`9f783412c9e77b67903fe9f949d73dfc95cebaaa12ae4de32661532de05bf733`).
The provider retains the matched context, stream, image and retirement
contracts. The host-only helper marshals the cubin's 368-byte Params record
for a 16×8×1 grid of 128 threads and 24,576 dynamic shared bytes. A witness
requires the exact fused entry and enclosed graph realization. The physical
standalone cubin evidence covers the ordered ReLU epilogue and the signed
FP16 corpus. Prepared end-to-end performance is a separate measurement.

The `--gb10-candidate-ordered-ragged-512-1024-fused-stage2` profile also selects the ordered ragged kernels.

The opt-in `--gb10-candidate-ordered-ragged-256-512-1024-fused-stage2`
profile adds the authored 256³ Tensor Core kernel to the same combined
provider. It rebuilds and verifies the exact qualified SM121 cubin from
`gb10_tensorop_256_relu_v1.cu`. A ReLU-only 256³ prepare on the admitted
GB10 binds the three-pointer kernel. Submission requires compact
16-byte-aligned operands and runs the existing live-span, context, stream,
and capture checks. It uses a 32×1×1 grid, 128×1×1 block, and zero dynamic
shared memory or external workspace. Module retirement uses the existing
prepared owner. Plain GEMM and mixed-operation plans keep their previous
selection.

The measured Tensor Core path uses FP16 inputs and FP32 accumulation and
output. Its ordered post-accumulator ReLU retains negative zero and NaN.
The standalone GB10 evidence qualifies the matched FP16/FP32 corpus.
Prepared dispatch and timing have their own qualification. Select this
profile explicitly to run the hosted ABI suite.

The `--gb10-candidate-ordered-ragged-128-256-512-1024-fused-stage2`
profile extends the previous option with a ReLU-only 128³ entry. The recipe
rebuilds the pinned SM121 image from `gb10_tensorop_128_relu_v1.cu`.
The 128³ entry uses the same checked three-pointer packet, grid and block
dimensions, alignment, and prepared lifetime as the 256³ entry. Its
post-accumulator ReLU uses the same ordered comparison. The earlier
256-only flag remains available.
