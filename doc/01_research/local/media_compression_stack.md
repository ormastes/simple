# Local Research — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Scope: `src/lib/common/{compress,image,audio,media,video}`, `src/lib/{nogc_async_mut,nogc_sync_mut,gc_sync_mut,gc_async_mut}/media`, `config/build/carbon_lib_packs.sdn`, `config/media/format_policy.sdn`

## 1. Repository Inventory

All owned-code counts exclude third-party vendored trees (`src/compiler_rust/vendor/**`, `src/runtime/vendor/**`, `src/runtime/{miniaudio,stb_image,stb_truetype}.h`).

### 1.1 `src/lib/common/media/` (Shared Core, Pixel Planes, DSP, Bench)

| File | Role | Notes |
|---|---|---|
| `src/lib/common/media/__init__.spl` | Re-export barrel for `core`, `pixel`, `dsp` | Pure Simple |
| `src/lib/common/media/core.spl` | Typed `CodecError`, `ResourceBudget`, `RationalTimebase`, `BackendCapabilities`, `DispatchCostParams`, `select_execution_profile`, `lookup_format_policy`, `check_release_policy` | 468 lines; zero externs |
| `src/lib/common/media/pixel.spl` | `PixelFormat`, `ColorMatrix` (BT.601/709/2020), `ColorRange`, `VideoFrame`, planar YUV<->ARGB conversions | 271 lines; aligned with Skia YUV math |
| `src/lib/common/media/dsp.spl` | Pure-Simple `dsp_sin`/`dsp_cos`/`dsp_sqrt`, radix-2 `fft_radix2`/`ifft_radix2`/`real_fft`, `mdct_forward`/`imdct_inverse`, `resample_windowed_sinc`, zero-alloc `BiquadFilter`, `matrix_mix_frame`, `soft_peak_limiter` | 355 lines; zero libm/FFI |
| `src/lib/common/media/bench.spl` | Test/bench closure only: `BenchSample`, `ParityVerdict`, `evaluate_parity`, `compute_pareto_frontier`, `format_bench_report_sdn` | Added in Wave 2 Lane D |

### 1.2 `src/lib/common/compress/` (General, Columnar, Numeric, Entropy, Parallel)

| Group | Files | Role |
|---|---|---|
| General-purpose (pre-existing) | `lz4.spl`, `deflate.spl`, `gzip.spl`, `snappy.spl`, `brotli.spl`, `zstd.spl`, `zstd_{bits,dict,dyn_abi,enc,frame,fse,huf,literals,seq,types}.spl`, `lzma2.spl`, `lzma2_{chunk_decoder,encoder,range_coder,xz_format}.spl`, `types.spl`, `utilities.spl`, `typed/{deflate,lz4,lzma2,zstd}_typed.spl` | Preserved and reused without duplication |
| Dynamic facade glue | `dyn_facade.spl`, `dynsmf_entry.spl`, `__init__.spl` | Package exports & dynamic module entry |
| Columnar (Wave 1) | `fastlanes.spl` (351 lines) | 1024-value transposed bitpacking, Delta, FOR, RLE, fused FOR decode+filter |
| Numeric (Wave 1) | `bitshuffle.spl` (170 lines), `ndzip.spl` (169 lines) | Bit-plane transpose + LZ4; bit-exact IEEE-754 f32 tile predictor |
| Entropy (Wave 1) | `rans.spl` (273 lines) | 4-way interleaved rANS with 12-bit normalized frequencies (`RANS_SCALE_M = 4096`) |
| Parallel container (Wave 1) | `gdeflate.spl` (166 lines) | Distinct `"GDEF"` multi-lane block format (experimental channel) |

### 1.3 `src/lib/common/image/` (Bounded Decoders & Lossless Encoders)

| Group | Files | Role |
|---|---|---|
| Pre-existing decoders/encoders | `png_decode.spl`, `png_encode.spl`, `jpeg_decode.spl`, `webp_decode.spl`, `webp_vp8_decode.spl`, `ppm_decode.spl`, `deflate_inflate.spl`, `image_info.spl` | Pure-Simple raster codecs |
| Wave 1 additions & dispatch | `qoi.spl` (244 lines), `bmp.spl` (179 lines), `pnm.spl` (184 lines), `image_decode.spl` (129 lines) | QOI, 24/32-bit BMP, Netpbm P2/P3/P5/P6 wired into bounded `decode_image_to_argb_bounded` |

### 1.4 `src/lib/common/audio/` (Lossless PCM & FLAC)

| File | Role | Notes |
|---|---|---|
| `wav_decode.spl`, `wav_encode.spl` | RIFF/WAVE PCM encode/decode | Pre-existing |
| `aiff.spl` (229 lines) | EA IFF-85 AIFF with 80-bit IEEE extended sample rate and 16/24-bit BE PCM | Wave 1 |
| `flac.spl` (913 lines) | RFC 9639 FLAC encode/decode (fixed + LPC predictors, Rice coding, CRC-8/CRC-16) | Wave 1; exceeds 800-line SPipe target and is tracked for modular split |

### 1.5 `src/lib/common/video/` (Streaming Raw Video)

| File | Role | Notes |
|---|---|---|
| `__init__.spl` | Re-export barrel | Wave 1 |
| `y4m.spl` (293 lines) | YUV4MPEG2 streaming container for YUV420p/422p/444p frames | Wave 1 |

### 1.6 Runtime-Family Facades & Existing `nogc_async_mut` Context

| Path | Role |
|---|---|
| `src/lib/nogc_async_mut/media/mod.spl` (228 lines) | Canonical facade (`MediaContext`, `media_compress`, `media_decompress`, re-exports of core/pixel/dsp/image/audio/video) |
| `src/lib/nogc_sync_mut/media/mod.spl` (27 lines) | Thin adapter re-exporting canonical facade |
| `src/lib/gc_sync_mut/media/mod.spl` (24 lines) | Thin adapter re-exporting canonical facade |
| `src/lib/gc_async_mut/media/mod.spl` (24 lines) | Thin adapter re-exporting canonical facade |
| `src/lib/nogc_async_mut/io/{audio,compress,image}_sffi.spl`, `compress_ffi.spl` | Legacy SFFI/FFI shims; new code must prefer pure-Simple `std.common.*` and `std.nogc_async_mut.media` |
| `src/lib/nogc_async_mut/{simd,gpu,gpu_driver,gpu_runtime,engine/audio,http_server/compression.spl}` | Existing SIMD/GPU/audio/HTTP consumers that can bind to `media.core` profiles and budgets |

## 2. Carbon Library Packs DAG Alignment

From `config/build/carbon_lib_packs.sdn` (`schema: "simple.carbon-lib-packs/v1"`):

```
simple_common (deps: none)
  ├── src/lib/common/{media,compress,image,audio,video}/**
  ├── simple_nogc_async_immut (deps: simple_common)
  ├── simple_nogc_async_mut (deps: simple_common + simple_nogc_async_immut)
  │     └── src/lib/nogc_async_mut/media/mod.spl  [Canonical Facade]
  ├── simple_nogc_sync_mut (deps: simple_common + simple_nogc_sync_immut + simple_nogc_async_mut)
  │     └── src/lib/nogc_sync_mut/media/mod.spl   [Thin Adapter]
  ├── simple_gc_sync_mut (deps: simple_common + simple_gc_sync_immut)
  │     └── src/lib/gc_sync_mut/media/mod.spl     [Thin Adapter]
  └── simple_gc_async_mut (deps: simple_common + simple_gc_async_immut)
        └── src/lib/gc_async_mut/media/mod.spl    [Thin Adapter]
```

**Key invariant:** All codec kernels live in `simple_common` with zero upward dependencies on `nogc_*`, `gc_*`, `sffi`, OS drivers, or GPU runtimes. This avoids introducing new SCC edges in the 16-pack Carbon DAG.

## 3. Policy Manifest & Existing Spec Coverage

- **Policy manifest:** `config/media/format_policy.sdn` (`schema: "simple.media-format-policy/v1"`) defines 39 format entries across compression, image, audio, and video with explicit `impl_kind`, `patent_decision`, and `release_channel`.
- **Existing Wave 1 specs:**
  - `test/01_unit/lib/common/compress/structured_entropy_codecs_spec.spl`
  - `test/01_unit/lib/common/image/qoi_bmp_pnm_spec.spl`
  - `test/01_unit/lib/common/audio/aiff_flac_dsp_spec.spl`
  - `test/01_unit/lib/common/video/y4m_pixel_spec.spl`
  - `test/03_system/lib/media/compression_media_stack_spec.spl`
- **Identified local gaps addressed in Wave 2:**
  - Missing `src/lib/common/media/bench.spl` and `test/01_unit/lib/common/media/bench_pareto_spec.spl` (`PERF-001`).
  - Missing SPipe prerequisite docs (`01_research`, `02_requirements`, `03_plan`, `05_design`) to pair with `doc/04_architecture/media_compression_stack.md`.
  - `src/lib/common/audio/flac.spl` (913 lines) exceeds the 800-line SPipe ceiling and should be split in a future refactoring pass.
