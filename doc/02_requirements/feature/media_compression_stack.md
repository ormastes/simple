# Feature Requirements — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Architecture: `doc/04_architecture/media_compression_stack.md`

Every requirement below maps directly to a canonical acceptance scenario (`COMP-*`, `IMG-*`, `SND-*`, `VID-*`, `GPU-001`, `SIMD-001`, `LIC-001`, `PERF-001`) and is verified without stubs, dummies, or hidden C/FFI fallbacks.

## Requirements Matrix

| Req ID | Scenario ID | Domain | Summary | Primary Code Modules |
|---|---|---|---|---|
| `REQ-MEDIA-001` | `COMP-001` | General Compression | Lossless round-trip and interoperability for `lz4`, `deflate`, `zlib`, `gzip`, `zstd`, `snappy`, `brotli`, `lzma2` | `src/lib/common/compress/{lz4,deflate,gzip,zstd*,snappy,brotli,lzma2*}.spl`, `src/lib/nogc_async_mut/media/mod.spl` |
| `REQ-MEDIA-002` | `COMP-002` | Columnar & Numeric | FastLanes transposed bitpacking/Delta/FOR/RLE + fused decode+filter; Bitshuffle+LZ4; ndzip bit-exact IEEE-754 | `src/lib/common/compress/{fastlanes,bitshuffle,ndzip}.spl` |
| `REQ-MEDIA-003` | `COMP-003` | Entropy & Parallel | 4-way interleaved rANS with power-of-two frequency normalization; distinct `"GDEF"` GDeflate 32-way block container | `src/lib/common/compress/{rans,gdeflate}.spl` |
| `REQ-MEDIA-004` | `IMG-001` | Lossless Images | Pure-Simple encode/decode for QOI, BMP (24/32-bit), PNM (P2/P3/P5/P6), and PNG/APNG | `src/lib/common/image/{qoi,bmp,pnm,png_decode,png_encode}.spl` |
| `REQ-MEDIA-005` | `IMG-002` | Unified Image Decode | Unified `decode_image_to_argb_bounded` dispatch across PNG, JPEG (T.81), WebP, QOI, BMP, PNM with format detection | `src/lib/common/image/{image_decode,jpeg_decode,webp_decode}.spl` |
| `REQ-MEDIA-006` | `IMG-003` | Image Trust Bounds | Reject malformed headers, dimension overflow, truncated buffers, and pixel counts exceeding `ResourceBudget` before allocation | `src/lib/common/media/core.spl`, `src/lib/common/image/image_decode.spl` |
| `REQ-MEDIA-007` | `SND-001` | Lossless Audio | Pure-Simple WAV, AIFF (80-bit extended rate, 16/24-bit BE PCM), and RFC 9639 FLAC (fixed/LPC/Rice/CRC-8/CRC-16) | `src/lib/common/audio/{wav_decode,wav_encode,aiff,flac}.spl` |
| `REQ-MEDIA-008` | `SND-002` | Shared Audio DSP | Pure-Simple radix-2 FFT/IFFT, MDCT/IMDCT 50% overlap-add, windowed-sinc resampler, zero-alloc BiquadFilter, mixer, limiter | `src/lib/common/media/dsp.spl` |
| `REQ-MEDIA-009` | `VID-001` | Planar Video & Color | `VideoFrame` typed planes/strides, `RationalTimebase` PTS/DTS, BT.601/709/2020 limited/full YUV<->ARGB conversion | `src/lib/common/media/pixel.spl`, `src/lib/common/media/core.spl` |
| `REQ-MEDIA-010` | `VID-002` | Streaming Video | YUV4MPEG2 (Y4M) streaming encode/decode supporting YUV420p/422p/444p with upfront frame and pixel budget checks | `src/lib/common/video/y4m.spl` |
| `REQ-MEDIA-011` | `GPU-001` | GPU/CPU Dispatch | Cost-model profile selection (`T_gpu < 0.85 * T_cpu`, size floor, RT-audio CPU pin) and safe uncommitted fallback on GPU reset | `src/lib/common/media/core.spl` |
| `REQ-MEDIA-012` | `SIMD-001` | SIMD/Scalar Parity | Bit-exact behavioral parity across `Scalar`, `Simd`, and `ParallelCpu`; explicit `UnsupportedProfile` when unavailable | `src/lib/common/media/core.spl`, `src/lib/nogc_async_mut/media/mod.spl` |
| `REQ-MEDIA-013` | `LIC-001` | Licensing Gate | Enforce `config/media/format_policy.sdn` via `check_release_policy`, blocking experimental and provider-only formats from `Stable` | `config/media/format_policy.sdn`, `src/lib/common/media/core.spl` |
| `REQ-MEDIA-014` | `PERF-001` | Bench & Pareto | Pure-Simple benchmark math, apples-to-apples parity verdict (`>= 0.95x`, `>= 1.10x`, `>= 1.20x`), Pareto frontier pruning, SDN report | `src/lib/common/media/bench.spl` |

## Detailed Functional Requirements

### `REQ-MEDIA-001` (`COMP-001`): General-Purpose Compression Interoperability
- Must round-trip empty, small, repetitive, and multi-block payloads bit-exactly across `lz4`, `deflate`, `gzip`, `zstd`, `snappy`, `brotli`, and `lzma2`.
- Canonical facade `media_compress` / `media_decompress` in `src/lib/nogc_async_mut/media/mod.spl` and thin runtime-family adapters (`nogc_sync_mut`, `gc_sync_mut`, `gc_async_mut`) must produce identical output bytes.

### `REQ-MEDIA-002` (`COMP-002`): Structured Columnar and Numeric Compression
- `fastlanes` must pack/unpack 1024-value transposed tiles plus arbitrary tails and execute fused FOR range/greater-than filters producing exact matching row indices without full column materialization.
- `bitshuffle` must transpose/untranspose fixed-width elements with unaligned tails and compose with LZ4 under explicit `max_output_bytes`.
- `ndzip` must preserve exact IEEE-754 bit patterns including `+0.0`, `-0.0`, subnormals, `+/-inf`, and distinct quiet/signaling NaN payloads.

### `REQ-MEDIA-003` (`COMP-003`): Interleaved Entropy and Parallel Block Containers
- `rans_interleaved` must normalize non-empty symbol frequencies to exact `RANS_SCALE_M = 4096`, compress skewed streams smaller than input, round-trip empty/single-symbol/varied inputs bit-exact, and reject truncated/corrupt headers.
- `gdeflate` must emit a distinct `"GDEF"` header supporting 8-lane and 32-lane parallel blocks, reject standard RFC 1951/zlib streams, and remain blocked on `ReleaseChannel.Stable`.

### `REQ-MEDIA-004` (`IMG-001`) & `REQ-MEDIA-005` (`IMG-002`): Image Codecs & Unified Decode
- QOI, 24/32-bit BMP, PNM (`P2`/`P3`/`P5`/`P6`), and PNG must round-trip ARGB pixel arrays bit-exactly.
- `decode_image_to_argb_bounded` must detect format signatures cleanly and dispatch to pure-Simple decoders without allocating unbounded buffers.

### `REQ-MEDIA-006` (`IMG-003`): Image Trust-Boundary Safety
- `ResourceBudget.check_dimensions(width, height)` must reject non-positive dimensions and `width * height` overflows exceeding `max_pixels` before any pixel buffer allocation.
- Truncated headers, corrupted CRC/checksums, and oversized frame claims must return typed `CodecError` values (`TruncatedInput`, `InvalidHeader`, `CorruptData`, `ResourceLimitExceeded`, `ChecksumMismatch`).

### `REQ-MEDIA-007` (`SND-001`) & `REQ-MEDIA-008` (`SND-002`): Lossless Audio & Pure-Simple DSP
- AIFF must encode/decode 80-bit extended sample rates and 16/24-bit big-endian PCM; FLAC must validate `"fLaC"` magic, `STREAMINFO`, fixed/LPC predictors, Rice residuals, CRC-8, and CRC-16.
- `media.dsp` must achieve accurate round-trip reconstruction for radix-2 FFT/IFFT and 50% overlap-add MDCT/IMDCT, plus windowed-sinc resampling, biquad filtering, matrix mixing, and soft peak limiting with zero C/libm FFI.

### `REQ-MEDIA-009` (`VID-001`) & `REQ-MEDIA-010` (`VID-002`): Planar Video & Y4M Container
- `VideoFrame` must carry explicit `y_stride`, `uv_stride`, `ColorMatrix` (`BT601`, `BT709`, `BT2020`), `ColorRange` (`Limited`, `Full`), and exact `RationalTimebase` timestamps.
- `y4m` must encode/decode multi-frame YUV420p/422p/444p streams and reject malformed signatures or frame counts exceeding budget.

### `REQ-MEDIA-011` (`GPU-001`): Cost-Model GPU/CPU Dispatch & Safe Fallback
- `select_execution_profile` under `ExecutionProfile.Auto` must choose `GpuCompute` only when: (a) workload is GPU-legal, (b) not `realtime_audio`, (c) GPU is available and not reset, (d) payload meets `min_gpu_payload_bytes` (256 KiB) or is `Residency.Device`, and (e) `T_gpu < 0.85 * T_cpu`.
- On GPU unavailable/reset, forced `GpuCompute` must fall back to best CPU profile with `fallback_from_gpu = true` ONLY if `allow_cpu_fallback` is true AND `output_committed` is false; if `output_committed` is true, it must return `Err(CodecError.DeviceUnavailable)` without replaying bytes.

### `REQ-MEDIA-012` (`SIMD-001`): Deterministic Backend Parity
- Scalar, SIMD, and parallel CPU execution profiles must produce bit-identical decoded outputs for lossless codecs and identical policy/error verdicts.
- Requesting `ExecutionProfile.Simd` when `caps.simd_available == false` must return `Err(CodecError.UnsupportedProfile)`.

### `REQ-MEDIA-013` (`LIC-001`): Release Channel & Patent Policy Gate
- `check_release_policy` must enforce `config/media/format_policy.sdn`:
  - `ReleaseChannel.Stable` allows only `PureSimple` + `PatentDecision.Approved` + `ReleaseChannel.Stable`.
  - `ReleaseChannel.Experimental` allows stable and experimental codecs but blocks `ProviderOnly`.
  - Provider-only formats (`h264`, `hevc`, `vvc`, `heic`, `aac_lc`, `eac3`, `ac4`) and experimental formats (`gdeflate`, `ndzip`, `av1`, `av2`, `vp9`, `jxl`, `avif`, `opus`, `iamf`) must return `Err(CodecError.LicensePolicyBlocked)` on `Stable`.

### `REQ-MEDIA-014` (`PERF-001`): Benchmark Parity, Pareto Frontier & SDN Reporting
- `src/lib/common/media/bench.spl` must compute compression ratio, encode MB/s, and decode MB/s cleanly with 0.0 guards on non-positive inputs.
- `evaluate_parity` must return `InvalidComparison` on mismatched `dataset_id`/`input_bytes`, failed lossless `exact_match`, degraded lossy PSNR (`> 0.25 dB` drop), or compression ratio drop (`< 0.95x` baseline), and classify `min(encode_speedup, decode_speedup)` into `StretchMet` (`>= 1.20x`), `Pass` (`>= 1.10x`), `ParityMet` (`>= 0.95x`), or `Regression` (`< 0.95x`).
- `compute_pareto_frontier` must prune strictly dominated points on `(ratio, encode_mbps)` and order results deterministically.
- `format_bench_report_sdn` must emit canonical SDN (`schema: "simple.media-bench-report/v1"`) with `benchmarks` and `pareto_frontier` tables.
