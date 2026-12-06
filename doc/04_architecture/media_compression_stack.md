# Pure-Simple Compression, Image, Sound, and Video Architecture

Date: 2026-12-06 | Target: `release/1.0.0` | Status: Implemented (Stages 0-1 + P1 structured/audio/pixel foundation)

## 1. Module Reconciliation with Repository Layout

Reconciles the unified pure-Simple compression and multimedia stack with Simple's
Carbon library pack DAG (`config/build/carbon_lib_packs.sdn`) without duplicating
existing codecs:

| Logical Package | Repository Path | Status |
|---|---|---|
| `media.core` | `src/lib/common/media/core.spl` | Typed errors, budgets, residency, GPU/CPU cost model, LIC-001 release policy gate |
| `media.pixel` | `src/lib/common/media/pixel.spl` | Typed planes, strides, BT.601/709/2020 YUV<->ARGB/RGB conversions |
| `media.dsp` | `src/lib/common/media/dsp.spl` | Pure-Simple FFT/IFFT, MDCT/IMDCT overlap-add, polyphase sinc FIR resampler, biquad, mixer, limiter |
| `comp.general` | `src/lib/common/compress/{lz4,deflate,gzip,snappy,brotli,zstd*,lzma2*}.spl` | Existing general-purpose codecs preserved and reused |
| `comp.column` | `src/lib/common/compress/fastlanes.spl` | FastLanes-style transposed bitpacking, Delta, FOR, RLE, fused decode+filter |
| `comp.numeric` | `src/lib/common/compress/{bitshuffle,ndzip}.spl` | Exact bit-plane transpose (+ LZ4 composition) and IEEE-754 bit-exact ndzip tile predictor |
| `comp.entropy` | `src/lib/common/compress/rans.spl` | 4-way interleaved rANS with normalized power-of-two frequency tables |
| `comp.gdeflate` | `src/lib/common/compress/gdeflate.spl` | Distinct `"GDEF"` format ID 32-way parallel block container (never mislabeled standard DEFLATE) |
| `image.*` | `src/lib/common/image/{qoi,bmp,pnm,png_*,jpeg_*,webp_*,ppm_*,image_decode}.spl` | QOI, BMP (24/32-bit), PNM (P2/P3/P5/P6) added and wired into bounded `image_decode` |
| `sound.*` | `src/lib/common/audio/{wav_*,aiff,flac}.spl` | AIFF (80-bit extended rate, 16/24-bit BE PCM) and RFC 9639 FLAC (fixed/LPC/Rice/CRC-8/CRC-16) |
| `video.*` | `src/lib/common/video/y4m.spl` | YUV4MPEG2 streaming container + raw YUV420p/422p/444p frames |
| Policy manifest | `config/media/format_policy.sdn` | SDN format/licensing/patent/release-channel registry |
| Canonical facade | `src/lib/nogc_async_mut/media/mod.spl` | Canonical `nogc_async_mut` entry point |
| Family adapters | `src/lib/{nogc_sync_mut,gc_sync_mut,gc_async_mut}/media/mod.spl` | Thin re-export adapters over canonical facade |

## 2. Invariants & Non-Negotiable Gates

- **Zero mandatory C/assembly/GC/GPU dependency**: All `src/lib/common/**` codecs are 100% pure Simple with no `rt_*` externs or FFI calls.
- **Trust-boundary bounds**: Every decoder checks headers, dimensions, arithmetic overflow, and `ResourceBudget` before allocating output buffers.
- **Dispatch & fallback (`GPU-001`)**: `select_execution_profile` picks GPU compute only when legal, healthy, above size floor (or device-resident), and `T_gpu < 0.85 * T_cpu`. Real-time audio is pinned to CPU. Uncommitted GPU failures fall back cleanly to CPU; committed streams never silently replay bytes.
- **Release licensing gate (`LIC-001`)**: `check_release_policy` blocks provider-only (`h264`, `hevc`, `vvc`, `heic`, `aac_lc`, `eac3`, `ac4`) and experimental (`ndzip`, `gdeflate`, `av1`, `av2`, `vp9`, `jxl`, `avif`, `opus`, `iamf`) formats from `ReleaseChannel.Stable`.
