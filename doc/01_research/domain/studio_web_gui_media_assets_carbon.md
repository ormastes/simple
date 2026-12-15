# Domain Research — GIF89a, ISO/IEC 18181-1 JPEG XL, Optical Iconography, WCAG AAA & Progressive Web Media

**Date:** 2026-12-15 (KST)  
**Target:** Simple Studio, Simple Browser, Engine2D Media Stack, and SPM Asset Packs (`release/1.0.0`)

---

## 1. GIF87a / GIF89a Decoding & Frame Lifecycle (W3C / CompuServe GIF89a)

1. **Header & Logical Screen Descriptor:**
   - Signature + Version (`GIF87a` or `GIF89a`, 6 bytes), Logical Screen Width/Height (2B LE each), Packed Fields (Global Color Table flag, color resolution, sort flag, GCT size `2^(N+1)` entries), Background Color Index, Pixel Aspect Ratio.
   - Budget admission MUST compute `logical_width * logical_height` (and per-frame `frame_w * frame_h`) against `max_pixels` **before** allocating canvas or palette buffers.
2. **Variable-Bit-Width LZW Decompression:**
   - LZW Minimum Code Size `L` (`2 <= L <= 8`), Clear Code `= 1 << L`, End-of-Information (EOI) `= Clear + 1`, initial code width `L + 1`, max code width `12` bits (`4096` dictionary entries).
   - Decoder MUST bound dictionary size to `4096`, reset cleanly on Clear Code, stop on EOI, and reject malformed out-of-range codes or truncated sub-blocks without panicking.
3. **Graphic Control Extension (GCE), Transparency & Disposal Methods:**
   - GCE (`0x21 0xF9`, block size `4`): Disposal Method (`0` unspecified, `1` do not dispose, `2` restore to background color/transparent, `3` restore to previous canvas snapshot), User Input Flag, Transparent Color Flag, Delay Time (in `1/100 s` = `10 ms` units), Transparent Color Index.
   - **Browser compatibility timing vs. raw timing:** Preserve exact decoded delay ticks in frame metadata while allowing presentation schedulers to clamp sub-`20 ms` (`<= 10 ms`) delays to browser-standard minimum frame intervals (`100 ms` fallback for `0–10 ms` delays) separately.
   - **Interlacing:** Pass 1 (start 0, step 8), Pass 2 (start 4, step 8), Pass 3 (start 2, step 4), Pass 4 (start 1, step 2) when local Image Descriptor interlace bit (`0x40`) is set.
   - **Netscape 2.0 Application Extension (`NETSCAPE2.0`):** Loop count (`0` = infinite, `N > 0` = finite repeat count). Under `prefers-reduced-motion: reduce`, hidden tab, or viewport-offscreen state, render the validated poster frame (`frame 0`) and halt animation timers.

---

## 2. ISO/IEC 18181-1 JPEG XL Architecture & GPU Partitioning

1. **Container & Codestream (`image/jxl`):**
   - Raw codestream starts with `0xFF 0x0A`; ISOBMFF container starts with `12`-byte JXL signature box (`00 00 00 0C 'JXL ' 0D 0A 87 0A`) followed by `ftyp` (`jxl `), `jxll` (level), `jxlc` (full codestream) or stitched `jxlp` (partial codestream boxes with 4-byte sequence counter), optional `jxli` (frame index), `icc ` / `Exif` / `xml ` / `brob` (Brotli-compressed metadata).
2. **Codestream Pipeline Stages:**
   - **Size & Image Metadata Headers:** Small (`ysize_div8`, aspect ratio / `xsize_div8`) vs variable-length `u32` dimensions, bit depth (`8/10/12/16/32f`), extra channels (Alpha `type=0`, premultiplied vs straight flag), orientation (`1..8`), `xyb_encoded` flag, colour encoding (all-default sRGB vs enum vs embedded ICC).
   - **Frame Header & TOC:** Frame type (`RegularFrame`, `LFFrame`, `ReferenceOnly`, `SkipProgressive`), encoding (`VarDCT` vs `Modular`), flags (noise, patches, splines, gab, epf, blending/crop, duration, `save_as_reference`), TOC group offsets (enabling independent parallel dispatch of `256x256` / `128x128` / `512x512` / `1024x1024` groups).
   - **Entropy Decoding:** Prefix (Huffman) codes, Brunsli-derived asymmetric numeral systems (`rANS` with `12`-bit probability precision, `4096` table), LZ77 hybrid integer coding (`token`, `split_exponent`, `msb_in_token`, `lsb_in_token`), and context map clustering. Serial dependencies exist inside each entropy stream; parallelism comes across independent groups, channels, and LF/HF sections indexed by the TOC.
   - **Modular Mode (Primary Lossless Icon & Alpha Path):**
     - Reversible Color Transform (`YCoCg` / `RCT` permutations), Palette / Delta Palette transforms, Squeeze (Haar-like multi-resolution wavelet pyramid), and Meta-Adaptive (MA) Tree predictor selection (`Zero`, `W`, `N`, `AvgW+N`, `Select`, `Gradient`, `Weighted`, etc.) with exact integer wrap/clamping.
     - Ideal starting slice: 8-bit still-image Modular RGBA (`image/jxl` lossless alpha icons), cleanly partitionable per Modular group on CPU SIMD and GPU compute (`Vulkan` SPIR-V, `CUDA`, `Metal` MSL).
   - **VarDCT Mode (Photographic & Lossy Web Path):**
     - `8x8` and variable block transforms (`DCT`, `HORNUSS`, `DCT16X8`, `DCT32X32`, `AFV`, etc.), LF (`1/8` resolution) followed by AC/HF passes, chroma-from-luma (`CfL`), Gaborish (`gab`) inverse filtering, Edge-Preserving Filter (`EPF`, 3-step sigma-guided smoothing), splines/patches/noise synthesis, and `XYB -> linear sRGB -> output space` inverse opsin transform.
3. **GPU Full-Decode vs. Hybrid Partitioning:**
   - **Host boundary:** Byte-signature sniffing, request/pixel budget admission, verified shader-pack checksum validation, device buffer allocation, and command submission.
   - **Device full decode (`FullGpuDecode`):** Pass 1 parses container/headers/TOC on device to build a validated group job table; Pass 2 runs per-group entropy decode (`rANS`/prefix) into tile-local scratch; Pass 3 reconstructs Modular/VarDCT pixels + filters + XYB/ICC color transform + frame blend directly into a sampleable device texture (Vulkan `VkImage` / CUDA external-memory `VkDeviceMemory` / Metal `MTLTexture`) with **zero routine full-frame CPU readback**.

---

## 3. Optical Iconography, Integer Snapping & Studio Material Physics

1. **Optical Size & Integer Stroke Snapping (`16 / 20 / 24 px`):**
   - Downsampling a `64px` or `512px` master into `16px` collapses `2.5px` strokes into `0.625px` subpixel gray blurs. Dedicated optical masters at `16px` (`1.0px` integer H/V strokes, `12x12` safe box), `20px` (`1.25–1.5px` strokes, `16x16` safe box), and `24px` (`1.5px` strokes, `20x20` safe box) preserve crisp pixel-grid edges and `>= 1px` clear interior gaps.
2. **Clean-Room Studio Material Physics:**
   - **Lamé Superellipse (`1818`):** `$|x/r|^n + |y/r|^n = 1$` with `n = 4.2`, `r = 22.5%` for `liquid` (G2 curvature continuity, zero tangent shock) vs `r = 18.5%` satin rounded-square for `aqua` (`ior = 1.000`).
   - **Snell's Law (`1621`) & Schlick Fresnel (`1994`):** Confined strictly to the outer `6–7px` window rim / `1.5px` icon perimeter meniscus (`ior = 1.48`), preserving `0px` displacement over all interior glyphs and `--app-content-well`.
   - **110° Top-Lit Studio Discipline:** `<= 14%` vertical lightness delta prevents the harsh 50%-split plastic gloss band and preserves contrast across light and dark docks (banning `#FFFFFF` icon backing plates in dark mode).

---

## 4. WCAG 2.1 AAA Contrast & Dynamic Scrim Solving

- **Relative Luminance & Contrast Ratio (W3C WCAG 2.1):**
  - Linearize sRGB components (`c <= 0.03928 -> c / 12.92`, else `((c + 0.055)/1.055)^2.4`); `L = 0.2126 R + 0.7152 G + 0.0722 B`; `CR = (L_max + 0.05) / (L_min + 0.05)`.
  - **Studio Floor:** `>= 7.0:1` (WCAG AAA) for primary body text and icon `glyph_hex` against both plate stops; `>= 4.5:1` (WCAG AA) for secondary labels and icon `accent_hex`; `>= 3.0:1` for control boundaries.
  - **Adaptive Scrim (`liquid_solve_adaptive_scrim`):** Samples backdrop luminance + high-frequency variance and adjusts scrim opacity until `CR >= 7.0:1` holds even over pure white, pure black, or checkerboard aurora backdrops.

---

## 5. W3C `<picture>`, `prefers-reduced-motion` & Terminal Degradation

1. **Progressive `<picture>` Delivery:**
   - Serve `<picture>` with `<source type="image/jxl" srcset="...">`, `<source type="image/svg+xml" srcset="...">` (for vector marks), and `<img src="...png" width="..." height="..." decoding="async" alt="...">` fallback so both JXL-capable Simple Browser builds and legacy PNG clients render crisp, dimension-locked images with zero layout shift.
2. **Closed-Form Analytical DHO Springs & Reduced Motion:**
   - Exact damped harmonic oscillator integration eliminates `dt`-dependent drift between `60 Hz` (`16.67 ms`) and `120 Hz` (`8.33 ms`) displays, maintaining `$C^1$` velocity continuity on mid-flight pointer reversals.
   - Under `@media (prefers-reduced-motion: reduce)`, animations resolve to critically damped `<= 60 ms` settles (`0%` spatial/color overshoot) and animated GIF/JXL icons freeze on their validated poster frame.
3. **Deterministic Terminal Degradation (`TrueColor -> 256 -> 16 -> Mono`):**
   - TUI exports reuse semantic Studio CSS tokens and fixed-width 2-char ASCII/safe badges (`\x1b[48;2;R;G;Bm` + `\x1b[38;2;R;G;Bm`), degrading deterministically through CIEDE2000/Euclidean palette quantization to 256-color (`xterm-256`), 16-color ANSI, and high-contrast monochrome without tofu (`□`) or column-width drift.
