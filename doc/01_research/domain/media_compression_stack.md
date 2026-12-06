# Domain Research — Pure-Simple Compression & Media Stack

Date: 2026-12-06 | Target: `release/1.0.0` | Policy Reference: `config/media/format_policy.sdn`

This document summarizes the normative specifications, peer-reviewed algorithms, wire-format invariants, and patent/licensing postures that govern Simple's pure-Simple compression and multimedia stack.

## 1. General-Purpose Compression Standards

| Format | Normative Reference | Core Mechanism | Release Posture |
|---|---|---|---|
| **LZ4 / LZ4-HC** | Yann Collet, *LZ4 Block & Frame Format Specifications* | Byte-aligned LZ77 tokens (4-bit literal length + 4-bit match length, 16-bit LE offset, optional XXH32 checksum); LZ4-HC uses hash-chain optimal parsing producing standard LZ4-decodable streams | `approved` / `stable` |
| **DEFLATE / zlib / gzip** | IETF **RFC 1951** (DEFLATE), **RFC 1950** (zlib), **RFC 1952** (gzip) | LZ77 sliding window (32 KiB) + static/dynamic canonical Huffman coding; Adler-32 (zlib) or CRC-32 + ISIZE (gzip) integrity wrappers | `approved` / `stable` |
| **Zstandard (zstd)** | IETF **RFC 8878** | Multi-block frames with Huffman-coded literals, FSE (tANS) sequence commands, repeat-offset history, optional trained dictionaries, and XXH64 content checksum | `approved` / `stable` |
| **Brotli** | IETF **RFC 7932** | LZ77 + context-modeled canonical Huffman + built-in static dictionary (~120 KiB) with word transforms for high text/web density | `approved` / `stable` |
| **Snappy / LZMA2** | Google Snappy Format Spec; XZ/LZMA2 Spec | Fast varint-framed LZ77 (Snappy); adaptive binary range coder + large dictionary LZ77 (LZMA2) | `approved` / `stable` |

## 2. Structured Columnar, Numeric, Entropy, and GPU-Parallel Compression

### 2.1 FastLanes (PVLDB 2023)
- **Reference:** Azim Afroozeh & Peter Boncz, *"The FastLanes Compression Layout: Decoding > 100 Billion Integers per Second with Scalar Code"*, PVLDB Vol. 16(9), 2023.
- **Key Idea:** Reorders 1024-element vectors into a unified transposed lane layout (`1024 = 8 * 128` / `16 * 64` / `32 * 32`) so bit-unpacking, Delta, Frame-of-Reference (FOR), and RLE execute with zero cross-lane dependencies across scalar, 128-bit NEON/SSE, 256-bit AVX2, 512-bit AVX-512, and GPU warps.
- **Relevance to Simple:** Enables fused decode+filter predicates (`fastlanes_for_filter_range`, `fastlanes_for_filter_gt`) directly on packed blocks without materializing intermediate arrays.

### 2.2 Asymmetric Numeral Systems — rANS / tANS (Duda 2013)
- **Reference:** Jarek Duda, *"Asymmetric numeral systems: entropy coding combining speed of Huffman coding with compression rate of arithmetic coding"*, arXiv:1311.2540 (2013).
- **Key Idea:** Encodes symbols into a single integer state `x` using power-of-two scaled cumulative frequencies (`M = 2^k`, e.g., `M = 4096`), eliminating division on decode via bitmask + table lookup. Interleaving 4+ independent rANS lanes exposes instruction-level and SIMD/GPU parallelism.

### 2.3 Bitshuffle (Masui et al., 2015)
- **Reference:** K. Masui et al., *"A compression scheme for radio data in high performance computing"*, Astronomy and Computing, 2015.
- **Key Idea:** Transposes an array of `N` fixed-width (`W`-byte) numeric elements at the bit level so identical bit positions (e.g., IEEE-754 sign and exponent bits) become contiguous before applying a fast byte codec such as LZ4. Exact and lossless for all bit patterns.

### 2.4 ndzip (DCC 2021)
- **Reference:** Fabian Knorr, Peter Thoman, Thomas Fahringer, *"ndzip: A High-Throughput Parallel Lossless Compressor for Scientific Data"*, IEEE Data Compression Conference (DCC), 2021.
- **Key Idea:** Divides 1D/2D/3D IEEE-754 floating-point arrays into independent tiles, maps floats to order-preserving unsigned integer bit patterns, applies integer Lorenzo/delta transforms, and packs residual bitmaps per tile. Preserves `-0.0`, subnormals, infinities, and exact NaN payloads.
- **Policy Posture:** `research_experimental` / `experimental` pending formal patent/licensing sign-off.

### 2.5 ZFP (Lindstrom 2014)
- **Reference:** Peter Lindstrom, *"Fixed-Rate Compressed Floating-Point Arrays"*, IEEE TVCG 20(12), 2014.
- **Key Idea:** 4^d block-aligned orthogonal lifting transform + negabinary bit-plane coding supporting reversible lossless, fixed-rate, and fixed-accuracy modes for scientific grids. Candidate for Wave 2+ structured numeric expansion under explicit channel review.

### 2.6 GDeflate (32-Way Parallel Block Container)
- **Reference:** Microsoft DirectStorage / NVIDIA GDeflate Specification.
- **Key Idea:** Partitions payloads into 32 independent DEFLATE-compatible lanes per tile so GPU warps/subgroups decode in lockstep.
- **Critical Wire Rule:** Must carry a distinct container magic (`"GDEF"`) and format ID (`gdeflate`) and **never** be mislabeled as RFC 1951 standard DEFLATE. Kept on `experimental` channel.

## 3. Raster Image Specifications

| Format | Normative Reference | Key Technical Characteristics | Release Posture |
|---|---|---|---|
| **QOI** | Dominic Szablewski, *The Quite OK Image Format (2021)* | 14-byte `"qoif"` header, 64-entry running color hash `(r*3 + g*5 + b*7 + a*11) % 64`, 5 compact opcodes (`RUN`, `INDEX`, `DIFF`, `LUMA`, `RGB`/`RGBA`), O(n) single pass | `approved` / `stable` |
| **PNG / APNG** | **W3C PNG Specification (Third Edition)** | Chunked format (`IHDR`, `PLTE`, `IDAT`, `IEND`, plus APNG `acTL`/`fcTL`/`fdAT`), 5 scanline predictors (None/Sub/Up/Average/Paeth), zlib/DEFLATE payload, CRC-32 per chunk | `approved` / `stable` |
| **JPEG Baseline** | **ITU-T T.81 / ISO/IEC 10918-1 (JFIF)** | 8x8 2D DCT, luminance/chrominance quantization tables, zig-zag RLE + Huffman coding, YCbCr 4:4:4/4:2:2/4:2:0 upsampling; expired baseline patents | `approved` / `stable` |
| **JPEG-LS / LOCO-I** | **ISO/IEC 14495-1** (Weinberger et al., IEEE TIP 2000) | Median Edge Detector (MED) predictor + context-adaptive bias correction + Golomb-Rice coding + run mode; strong lossless/near-lossless image ratio with low complexity | Roadmap candidate |
| **BMP / PNM** | BMP DIB v3/v5; Netpbm (`P2`, `P3`, `P5`, `P6`) | Uncompressed interchange baselines with strict dimension and stride validation | `approved` / `stable` |
| **HEIC / AVIF / JXL** | ISO/IEC 23008-12 / ISOBMFF / ISO/IEC 18181 | Patent-encumbered (HEIC -> `provider_only`) or complex next-gen (`jxl`, `avif` -> `experimental`) | Restricted / Experimental |

## 4. Audio & Container Specifications

| Format | Normative Reference | Key Technical Characteristics | Release Posture |
|---|---|---|---|
| **FLAC** | IETF **RFC 9639** (*Free Lossless Audio Codec*) | `"fLaC"` marker, `STREAMINFO` metadata block, fixed (orders 0-4) and FIR LPC (orders 1-32) predictors, stereo decorrelation (left/right/mid-side), partitioned Golomb-Rice residuals, frame header CRC-8 and frame footer CRC-16 | `approved` / `stable` |
| **Ogg Framing** | IETF **RFC 3533** (*The Ogg Encapsulation Format Version 0*) | `"OggS"` capture pattern, granule position, logical bitstream serial numbers, lacing segment table, CRC-32 (polynomial `0x04C11DB7`) for streaming FLAC/Opus transport | Roadmap container |
| **WAV / AIFF** | RIFF/WAVE; EA IFF-85 AIFF | Uncompressed PCM16/24/F32; AIFF uses big-endian chunks and 80-bit IEEE 754 extended float sample rate | `approved` / `stable` |
| **Opus / IAMF** | IETF RFC 6716; AOMedia IAMF v1 | Royalty-free modern lossy/spatial audio; deferred to `experimental` | `experimental` |
| **AAC-LC / E-AC-3 / AC-4** | ISO/IEC 14496-3; ETSI TS 102 366 / 103 190 | Patent-encumbered; strictly `provider_only`, zero pure-Simple fallback | `restricted_provider` |

## 5. Video & Colorimetry Specifications

| Format | Normative Reference | Key Technical Characteristics | Release Posture |
|---|---|---|---|
| **Raw YUV & Colorimetry** | **ITU-R BT.601 / BT.709 / BT.2020** | Planar YUV420p/422p/444p luma/chroma matrices (`Kr`, `Kb`), studio-swing (16-235 / 16-240) and full-swing (0-255) ranges, exact rational PTS/DTS timebases | `approved` / `stable` |
| **YUV4MPEG2 (Y4M)** | mjpegtools YUV4MPEG2 specification | ASCII stream header (`YUV4MPEG2 W<w> H<h> F<n>:<d> I<m> C<cs>\n`) + per-frame `FRAME\n` followed by packed planar Y, U, V bytes; standard lossless interchange for video encoder/decoder pipelines | `approved` / `stable` |
| **VP8 / VP9 / AV1 / AV2** | RFC 6386; VP9 Spec; AOMedia AV1 / AV2 v1.0.0 | Royalty-free modern video codecs; placed on `experimental` channel until full conformance and legal review | `experimental` |
| **H.264 / HEVC / VVC** | ITU-T H.264 / H.265 / H.266 | Patent-encumbered video standards; strictly `provider_only` | `restricted_provider` |

## 6. Benchmarking & Pareto Evaluation Methodology

- Standard lossless compression corpora (Silesia, Calgary, Canterbury, scientific IEEE-754 arrays, photographic Kodak/CLIC subsets, 48 kHz PCM audio) require **identical input bytes, exact bit-for-bit verification for lossless codecs, and matched PSNR/compression ratio for lossy codecs** before throughput speedups may be claimed.
- Codec comparison is multi-objective: comparing `(compression_ratio, encode_mbps)` via a **Pareto frontier** prevents misleading single-metric claims where a faster codec merely drops compression ratio.
