# Pure-Simple Compression, Image, Sound, and Video Architecture

Date: 2026-12-06 | Target: `release/1.0.0` | Status: Implemented (Wave 1 PR #14922 + Wave 2 parallel completion)

## 1. Module Reconciliation with Repository Layout

Reconciles the unified pure-Simple compression and multimedia stack with Simple's
Carbon library pack DAG (`config/build/carbon_lib_packs.sdn`) without duplicating
existing codecs:

| Logical Package | Repository Path | Status |
|---|---|---|
| `media.core` | `src/lib/common/media/core.spl` | Typed errors, budgets, residency, GPU/CPU cost model, LIC-001 release policy gate |
| `media.pixel` | `src/lib/common/media/pixel.spl` | Typed planes, strides, BT.601/709/2020 YUV<->ARGB/RGB conversions |
| `media.dsp` | `src/lib/common/media/dsp.spl` | Pure-Simple FFT/IFFT, MDCT/IMDCT overlap-add, polyphase sinc FIR resampler, biquad, mixer, limiter |
| `media.container` | `src/lib/common/media/container.spl` | Ogg RFC 3533 (exact CRC-32), EBML/WebM VINT & SimpleBlock, ISO BMFF boxes, packet-preserving remux |
| `media.bench` | `src/lib/common/media/bench.spl` | Test/bench-only Pareto frontier & parity evaluator with canonical SDN report output (`PERF-001`) |
| `comp.general` | `src/lib/common/compress/{lz4,lz4_hc,deflate,gzip,snappy,brotli,zstd*,lzma2*}.spl` | Existing codecs + deep hash-chain LZ4 HC standard-compatible compressor |
| `comp.column` | `src/lib/common/compress/fastlanes.spl` | FastLanes-style transposed bitpacking, Delta, FOR, RLE, fused decode+filter |
| `comp.numeric` | `src/lib/common/compress/{bitshuffle,ndzip,zfp}.spl` | Bitshuffle (+ LZ4), IEEE-754 bit-exact ndzip, and ZFP exact/error-bounded lifting codec |
| `comp.entropy` | `src/lib/common/compress/rans.spl` | 4-way interleaved rANS with normalized power-of-two frequency tables |
| `comp.gdeflate` | `src/lib/common/compress/gdeflate.spl` | Distinct `"GDEF"` format ID 32-way parallel block container (never mislabeled standard DEFLATE) |
| `comp.simd` | `src/lib/common/compress/simd_kernels.spl` | Profile-dispatched match extension, overlap copy, IEEE CRC32, Castagnoli CRC32C, Adler32 + differential check (`SIMD-001`) |
| `image.*` | `src/lib/common/image/{qoi,bmp,pnm,png_*,png_filters,jpeg_*,jpegls,webp_*,ppm_*,image_decode}.spl` | QOI, BMP (24/32-bit), PNM (P2/P3/P5/P6), baseline JPEG encoder, LOCO-I JPEG-LS, PNG 5-filter + APNG framing |
| `sound.*` | `src/lib/common/audio/{wav_*,rf64,aiff,flac_bits,flac}.spl` | RF64 64-bit WAV, AIFF (80-bit rate, 16/24-bit BE PCM), RFC 9639 FLAC (fixed + Levinson-Durbin LPC + Rice + CRC-8/16) |
| `video.*` | `src/lib/common/video/{y4m,kernels}.spl` | YUV4MPEG2 streaming container + SAD/SATD/diamond motion search/4x4 int DCT/IDCT/halfpel/deblock/PTS reorder queue (`VID-002`) |
| Policy manifest | `config/media/format_policy.sdn` | SDN format/licensing/patent/release-channel registry |
| Canonical facade | `src/lib/nogc_async_mut/media/mod.spl` | Canonical `nogc_async_mut` entry point |
| Family adapters | `src/lib/{nogc_sync_mut,gc_sync_mut,gc_async_mut}/media/mod.spl` | Thin re-export adapters over canonical/common codecs (strictly acyclic DAG) |

## 2. Invariants & Non-Negotiable Gates

- **Zero mandatory C/assembly/GC/GPU dependency**: All `src/lib/common/**` codecs are 100% pure Simple with no `rt_*` externs or FFI calls.
- **File modularity**: Every new/split `.spl` source file stays strictly below 800 lines.
- **Trust-boundary bounds**: Every decoder checks headers, dimensions, arithmetic overflow, and `ResourceBudget` before allocating output buffers.
- **Dispatch & fallback (`GPU-001`)**: `select_execution_profile` picks GPU compute only when legal, healthy, above size floor (or device-resident), and `T_gpu < 0.85 * T_cpu`. Real-time audio is pinned to CPU. Uncommitted GPU failures fall back cleanly to CPU; committed streams never silently replay bytes.
- **Differential SIMD parity (`SIMD-001`)**: All profile-dispatched kernels (`scalar`, `sse2`, `avx2`, `neon`) are verified bit-exact against scalar; IEEE CRC32 (`0xEDB88320`) and CRC32C (`0x82F63B78`) stay strictly separate.
- **Release licensing gate (`LIC-001`)**: `check_release_policy` blocks provider-only (`h264`, `hevc`, `vvc`, `heic`, `aac_lc`, `eac3`, `ac4`) and experimental (`ndzip`, `zfp`, `gdeflate`, `av1`, `av2`, `vp9`, `jxl`, `avif`, `opus`, `iamf`) formats from `ReleaseChannel.Stable`.
- **Traceability**: Linked to `doc/01_research/{local,domain}/media_compression_stack.md`, `doc/02_requirements/{feature,nfr}/media_compression_stack.md`, `doc/03_plan/{sys_test,agent_tasks}/media_compression_stack.md`, `doc/05_design/media_compression_stack.md`, and `doc/06_spec/03_system/lib/media/compression_media_stack_spec.md`.
