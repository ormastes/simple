# Detailed Design — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Architecture: `doc/04_architecture/media_compression_stack.md` | Requirements: `doc/02_requirements/feature/media_compression_stack.md`

## 1. Core Data Structures (`src/lib/common/media/core.spl`)

### 1.1 Format, Residency, and Policy Enums
- `MediaCategory`: `Compression`, `CompressionColumn`, `CompressionNumeric`, `CompressionEntropy`, `Image`, `ImageVector`, `Audio`, `Video`
- `ExecutionProfile`: `Scalar`, `Simd`, `ParallelCpu`, `GpuCompute`, `NativeProvider`, `Auto`
- `Residency`: `Host`, `PinnedHost`, `Shared`, `Device(device_id: i64)`
- `ImplementationKind`: `PureSimple`, `ResearchExperimental`, `ProviderOnly`
- `ReleaseChannel`: `Stable`, `Experimental`, `RestrictedProvider`
- `PatentDecision`: `Approved`, `ReviewRequired`, `Restricted`

### 1.2 Error Model & Trust-Boundary Budgets
- `CodecError`: typed enum with contextual `detail: text` covering `TruncatedInput`, `InvalidHeader`, `CorruptData`, `UnsupportedFormat`, `UnsupportedProfile`, `ResourceLimitExceeded`, `DeviceUnavailable`, `Canceled`, `LicensePolicyBlocked`, `OutputTooSmall`, and `ChecksumMismatch`.
- `RationalTimebase(num: i64, den: i64)`: validated positive rational clock; `ticks_to_micros(ticks)` computes `(ticks * num * 1000000) / den`.
- `ResourceBudget`: `max_input_bytes`, `max_output_bytes`, `max_pixels`, `max_frames`, `max_scratch_bytes`.
  - `default_budget()`: 256 MiB in / 512 MiB out / 64 MP / 65,536 frames / 128 MiB scratch.
  - `strict_embedded()`: 4 MiB in / 8 MiB out / 2,073,600 px (1080p) / 1,200 frames / 2 MiB scratch.
  - `check_dimensions(w, h)` rejects `w <= 0 or h <= 0` and checks `w > max_pixels / h` before multiplying to prevent 64-bit overflow.

## 2. Wire Formats & Codec Algorithms

### 2.1 Structured, Numeric, Entropy & Parallel Compression (`src/lib/common/compress/`)
- **FastLanes (`fastlanes.spl`)**:
  - 1024-value unified transposed layout (`fastlanes_pack_u32` / `fastlanes_unpack_u32`) supporting arbitrary non-multiple tails.
  - Frame-of-Reference (`fastlanes_for_encode` / `decode`), monotonic Delta (`fastlanes_delta_encode` / `decode`), and Run-Length Encoding (`fastlanes_rle_encode` / `decode`).
  - Fused predicate pushdown (`fastlanes_for_filter_range`, `fastlanes_for_filter_gt`) evaluates comparisons directly on unpacked deltas against shifted thresholds without allocating a materialized column array.
- **Bitshuffle (`bitshuffle.spl`)**:
  - Exact bit-plane transpose/untranspose over fixed element width `elem_size` with unaligned tail preservation, composed with LZ4 framing (`bitshuffle_lz4_compress` / `decompress`) enforcing `max_output_bytes`.
- **Interleaved rANS (`rans.spl`)**:
  - Header magic `"RANS"` (4 bytes) + version, scale bits (`12` -> `RANS_SCALE_M = 4096`), 4-way lane count, normalized frequency table, initial states, and reversed renormalization byte stream.
  - Frequency normalization guarantees every present symbol has frequency `>= 1` and exact sum `4096`.
- **ndzip (`ndzip.spl`, `experimental`)**:
  - Bit-exact IEEE-754 `u32` representation preserving `-0.0`, subnormals, infinities, and distinct NaN payloads via integer tile prediction and zero-bitmap residual packing.
- **GDeflate (`gdeflate.spl`, `experimental`)**:
  - Distinct `"GDEF"` 4-byte container magic + lane count (up to 32 independent lanes) + per-lane offset table so GPU warps/subgroups can decode blocks independently. Rejects raw RFC 1951 / zlib headers (`0x78 0x9C`) so it is never confused with standard DEFLATE.

### 2.2 Image Codecs & Unified Bounded Decode (`src/lib/common/image/`)
- **QOI (`qoi.spl`)**: 14-byte `"qoif"` header (`width`, `height`, `channels`, `colorspace`), 64-slot running color table, opcodes (`RUN`, `INDEX`, `DIFF`, `LUMA`, `RGB`, `RGBA`), 8-byte end marker `[0,0,0,0,0,0,0,1]`.
- **BMP (`bmp.spl`)**: `"BM"` header + DIB v3/v5 parser supporting 24-bit BGR and 32-bit BGRA, top-down and bottom-up row orders, 4-byte row padding.
- **PNM (`pnm.spl`)**: Netpbm ASCII (`P2`/`P3`) and binary (`P5`/`P6`) with comment skipping and maxval scaling.
- **Unified Dispatch (`image_decode.spl`)**: `decode_image_to_argb_bounded(bytes, max_pixels)` sniffs magic bytes (`PNG`, `JPEG`, `WebP`, `QOI`, `BMP`, `PNM`) and enforces pixel budgets prior to allocation.

### 2.3 Audio Codecs & Shared DSP (`src/lib/common/audio/`, `src/lib/common/media/dsp.spl`)
- **AIFF (`aiff.spl`)**: EA IFF-85 `"FORM"`/`"AIFF"` container, `"COMM"` chunk with pure-Simple 80-bit IEEE 754 extended float sample rate encoder/decoder, `"SSND"` big-endian 16-bit and 24-bit PCM samples.
- **FLAC (`flac.spl`)**: RFC 9639 `"fLaC"` marker, `STREAMINFO` block, sync-code frame headers, fixed (0..4) and FIR LPC predictors, stereo mid/side decorrelation, partitioned Rice entropy coding, CRC-8 header and CRC-16 frame integrity verification.
- **Shared DSP (`dsp.spl`)**:
  - Pure-Simple range-reduced transcendentals (`dsp_sin` 15th-order Horner Taylor on `[-pi/2, pi/2]`, `dsp_cos`, Newton-Raphson `dsp_sqrt`) with zero `libm` externs.
  - Power-of-two Cooley-Tukey `fft_radix2` / `ifft_radix2` / `real_fft`.
  - `mdct_forward` / `imdct_inverse` with `mdct_sine_window` satisfying Princen-Bradley 50% overlap-add perfect reconstruction.
  - `resample_windowed_sinc` polyphase FIR resampler, zero-alloc `BiquadFilter`, `matrix_mix_frame`, and `soft_peak_limiter`.

### 2.4 Planar Video & Y4M (`src/lib/common/media/pixel.spl`, `src/lib/common/video/y4m.spl`)
- `VideoFrame` holds explicit `y_stride`, `uv_stride`, planar `y_plane`/`u_plane`/`v_plane`, `ColorMatrix` (`BT601`, `BT709`, `BT2020`), `ColorRange` (`Limited`, `Full`), `pts`, `dts`, and `RationalTimebase`.
- `y4m.spl` parses/emits `"YUV4MPEG2"` stream parameters (`W`, `H`, `F`, `I`, `A`, `C420`/`C422`/`C444`) and `"FRAME\n"` payloads with upfront `ResourceBudget` pixel and frame-count checks.

## 3. SIMD / GPU Dispatch & Fallback (`GPU-001`, `SIMD-001`)

`select_execution_profile` in `src/lib/common/media/core.spl` models total end-to-end latency in microseconds:

```
T_cpu = cpu_queue_us + (payload_bytes / cpu_bytes_per_us) + cpu_postprocess_us
T_gpu = gpu_queue_us + T_h2d + gpu_launch_us + (payload_bytes / gpu_compute_bytes_per_us) + gpu_sync_us + T_d2h
```

Where `T_h2d = 0` when `input_residency == Residency.Device(_)` and `T_d2h = 0` when `output_residency == Residency.Device(_)`.

Decision rules:
1. `realtime_audio == true`: `Auto` always selects CPU (`Simd` if available else `Scalar`); forced `GpuCompute` returns `Err(CodecError.UnsupportedProfile)`.
2. Forced `GpuCompute` when `!caps.gpu_available` or `caps.gpu_device_reset`:
   - If `allow_cpu_fallback and not output_committed`: returns `Ok(DispatchDecision { profile: cpu_best, fallback_from_gpu: true })`.
   - Otherwise (including after output bytes are committed): returns `Err(CodecError.DeviceUnavailable)` to prevent silent duplicate byte emission.
3. `Auto`: selects `GpuCompute` iff `gpu_legal`, GPU healthy, `(is_device_resident or payload_bytes >= 262144)`, and `T_gpu < 0.85 * T_cpu`.
4. Forced `Simd` on a scalar-only host (`!caps.simd_available`) returns `Err(CodecError.UnsupportedProfile)`.

## 4. Release Licensing Gate (`LIC-001`)

- Source of truth: `config/media/format_policy.sdn` mirrored by `lookup_format_policy` in `src/lib/common/media/core.spl`.
- `check_release_policy(format_id, target_channel)` is called on entry to `media_compress` and `media_decompress`:
  - `ReleaseChannel.Stable`: requires `entry.release_channel == Stable`, `entry.patent_decision == Approved`, and `entry.impl_kind == PureSimple`.
  - `ReleaseChannel.Experimental`: rejects `ProviderOnly`.
  - `ReleaseChannel.RestrictedProvider`: permits native provider routing when explicitly enabled.

## 5. Benchmark & Pareto Evaluation (`src/lib/common/media/bench.spl`, `PERF-001`)

- **Data model:** `BenchSample` records `codec_id`, `dataset_id`, `profile: ExecutionProfile`, `input_bytes`, `compressed_bytes`, `encode_us`, `decode_us`, `peak_rss_bytes`, `quality_psnr_db`, `exact_match`.
- **Metrics:**
  - `compute_compression_ratio = input_bytes / compressed_bytes` (0.0 if either `<= 0`).
  - `compute_encode_mbps = input_bytes / encode_us` (SI MB/s; `bytes/1e6` over `us/1e6`).
  - `compute_decode_mbps = input_bytes / decode_us`.
- **Parity evaluation (`evaluate_parity`):**
  - Validates identical `dataset_id` and `input_bytes`, positive sizes/timings, `exact_match` on both samples when `require_exact == true`, PSNR drop `<= 0.25 dB` when lossy, and `simple_ratio >= 0.95 * base_ratio`. Any violation yields `ParityVerdict.InvalidComparison`.
  - Classifies `min(enc_speedup, dec_speedup)` against `1.20x` (`StretchMet`), `1.10x` (`Pass`), `0.95x` (`ParityMet`), and `< 0.95x` (`Regression`).
- **Pareto frontier (`compute_pareto_frontier`):** Filters valid samples, prunes points strictly dominated on `(ratio, encode_mbps)`, and stably sorts ascending by `ratio` (descending `encode_mbps` on ties).
- **SDN report (`format_bench_report_sdn`):** Emits `schema: "simple.media-bench-report/v1"` with deterministic 2-decimal-place pure-Simple float formatting (`_format_f64_2dp`), `benchmarks` table, and `pareto_frontier` table.

## 6. Runtime-Family Facade & Adapter Topology

- `src/lib/nogc_async_mut/media/mod.spl` owns `MediaContext`, `CompressionResult`, `media_compress`, `media_decompress`, and unified re-exports.
- `src/lib/nogc_sync_mut/media/mod.spl`, `src/lib/gc_sync_mut/media/mod.spl`, and `src/lib/gc_async_mut/media/mod.spl` are thin re-export adapters (`<= 30` lines) with zero codec duplication.
