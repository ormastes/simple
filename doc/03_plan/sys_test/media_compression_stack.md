# System Test Plan — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Requirements: `doc/02_requirements/feature/media_compression_stack.md`, `doc/02_requirements/nfr/media_compression_stack.md`

## 1. SPipe Testing Rules & Discipline

- All executable `.spl` specs live strictly under `test/` (never under `doc/06_spec/`).
- Built-in matchers only (`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`).
- One `expect(...)` assertion per `it` block; zero `pass_todo`, zero empty bodies, zero stub passes (`expect(true).to_equal(true)`).
- Adversarial & trust-boundary cases (truncated streams, corrupt magic/CRC, dimension overflow, budget exceedance, committed GPU failure, policy violations, mismatched benchmark datasets/quality) are mandatory alongside happy-path round-trips.

## 2. Requirement-to-Spec Traceability Matrix

| Req ID | Scenario ID | Unit Spec(s) | System Spec(s) | Verification Focus |
|---|---|---|---|---|
| `REQ-MEDIA-001` | `COMP-001` | `test/01_unit/lib/common/compress/{lz4,deflate,gzip,snappy,zstd_sequence,lzma2_chunk_decoder,compression_utilities}_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | General lossless round-trip across canonical `nogc_async_mut` facade and `nogc_sync_mut` adapter |
| `REQ-MEDIA-002` | `COMP-002` | `test/01_unit/lib/common/compress/structured_entropy_codecs_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | FastLanes 1024-tile + fused FOR filter, Bitshuffle+LZ4 with unaligned tail, ndzip IEEE-754 `-0.0`/subnormal/NaN exactness |
| `REQ-MEDIA-003` | `COMP-003` | `test/01_unit/lib/common/compress/structured_entropy_codecs_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | 4-way rANS `RANS_SCALE_M=4096` normalization + skew compression + corrupt rejection; `"GDEF"` 8/32-lane block round-trip + RFC 1951 rejection |
| `REQ-MEDIA-004` | `IMG-001` | `test/01_unit/lib/common/image/{qoi_bmp_pnm,png_encode,png_decode_16bit_interlace,png_decode_palette_gray}_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | QOI, BMP 24/32-bit, PNM P2/P3/P5/P6, PNG lossless round-trip including GC adapter parity |
| `REQ-MEDIA-005` | `IMG-002` | `test/01_unit/lib/common/image/{browser_image_decode_dispatch,jpeg_decode,webp_lossless_decode,webp_lossy_decode}_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | Unified `decode_image_to_argb_bounded` signature detection & dispatch |
| `REQ-MEDIA-006` | `IMG-003` | `test/01_unit/lib/common/image/qoi_bmp_pnm_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | `ResourceBudget.check_dimensions` overflow guard, truncated header & max-pixel rejection before allocation |
| `REQ-MEDIA-007` | `SND-001` | `test/01_unit/lib/common/audio/{aiff_flac_dsp,wav_decode,wav_encode}_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | WAV, AIFF (80-bit rate, 16/24-bit BE), RFC 9639 FLAC fixed/LPC/Rice/CRC-8/CRC-16 + GC async adapter parity |
| `REQ-MEDIA-008` | `SND-002` | `test/01_unit/lib/common/audio/aiff_flac_dsp_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | Radix-2 FFT/IFFT, MDCT/IMDCT 50% OLA reconstruction, windowed-sinc resampler, zero-alloc BiquadFilter, mixer, limiter |
| `REQ-MEDIA-009` | `VID-001` | `test/01_unit/lib/common/video/y4m_pixel_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | `VideoFrame` planes/strides, `RationalTimebase`, BT.601/709/2020 YUV<->ARGB accuracy |
| `REQ-MEDIA-010` | `VID-002` | `test/01_unit/lib/common/video/y4m_pixel_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | Y4M streaming encode/decode (420p/422p/444p) and invalid-signature/budget rejections |
| `REQ-MEDIA-011` | `GPU-001` | `test/03_system/lib/media/compression_media_stack_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | Cost-model `T_gpu < 0.85 * T_cpu`, small-buffer & RT-audio CPU pin, uncommitted GPU reset fallback vs post-commit hard error |
| `REQ-MEDIA-012` | `SIMD-001` | `test/03_system/lib/media/compression_media_stack_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | Scalar vs SIMD vs ParallelCpu deterministic output equivalence; `UnsupportedProfile` when SIMD absent |
| `REQ-MEDIA-013` | `LIC-001` | `test/03_system/lib/media/compression_media_stack_spec.spl` | `test/03_system/lib/media/compression_media_stack_spec.spl` | All 15 stable formats pass `ReleaseChannel.Stable`; all 16 experimental/provider-only formats blocked on `Stable` |
| `REQ-MEDIA-014` | `PERF-001` | `test/01_unit/lib/common/media/bench_pareto_spec.spl` | `test/01_unit/lib/common/media/bench_pareto_spec.spl` | Ratio/MBps math, parity thresholds (`0.95x`/`1.10x`/`1.20x`), `InvalidComparison` anti-gaming checks, Pareto frontier pruning, SDN table output |

## 3. Execution & Gate Commands

Run with the self-hosted Simple binary (`bin/local/simple` / `bin/release/<triple>/simple`):

```bash
# Unit specs (Wave 1 + Wave 2 Lane D)
SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/common/compress/structured_entropy_codecs_spec.spl
SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/common/image/qoi_bmp_pnm_spec.spl
SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/common/audio/aiff_flac_dsp_spec.spl
SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/common/video/y4m_pixel_spec.spl
SIMPLE_LIB=src bin/local/simple test test/01_unit/lib/common/media/bench_pareto_spec.spl

# System acceptance spec
SIMPLE_LIB=src bin/local/simple test test/03_system/lib/media/compression_media_stack_spec.spl

# Purity & policy audits
sh scripts/audit/direct-env-runtime-guard.shs --working
find doc/06_spec -name '*_spec.spl' | wc -l   # must print 0
```

## 4. Exit Criteria

- 100% pass rate with 0 skipped/blocked/dropped examples across all unit and system specs listed above.
- Zero `extern fn rt_*` or FFI symbols introduced under `src/lib/common/{media,compress,image,audio,video}`.
- Every new Wave 2 `.spl` file is `<= 700` lines (within the `<= 800`-line SPipe hard limit).
- All 14 requirements (`REQ-MEDIA-001`..`REQ-MEDIA-014`) map to passing, non-placeholder executable tests.
