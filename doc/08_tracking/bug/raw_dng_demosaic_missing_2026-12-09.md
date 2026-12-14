# No camera RAW (DNG) decoder or demosaic in the image owner

- **Date:** 2026-12-09
- **Status:** PARTIALLY FIXED 2026-12-10 — uncompressed Bayer CFA slice GREEN; compressed/LinearRaw/colour pipeline still open
- **Severity:** Medium — WP-19 RAW workflow has no starting point
- **Area:** `src/lib/common/image/image_decode.spl`

## Defect

`image_decoder_format` (`src/lib/common/image/image_decode.spl:23-42`) knew
png/jpeg/webp/svg/qoi/bmp/pnm/jpegls only; `image/x-adobe-dng` returned `""`.
No TIFF/DNG container reader, CFA (Bayer) unpacking, black/white-level
normalisation, or demosaic existed anywhere under `src/lib`.

## Fix (thin slice)

- `src/lib/common/image/tiff_ifd.spl` — byte-level TIFF 6.0 IFD reader:
  header, bounds-checked entry table, lazy element reads (SHORT/LONG/BYTE/
  RATIONAL). Fails closed with `tiff-ifd-offset-out-of-range`,
  `tiff-ifd-truncated`, `tiff-value-out-of-range`. (`image_info.spl`'s TIFF
  probe is text-based and scalar-only; the JPEG EXIF reader is class-private.
  Consolidating both onto `tiff_ifd` is a follow-up owner decision.)
- `src/lib/common/image/dng.spl` — raw IFD selection (IFD0 or first SubIFD
  with NewSubFileType 0), Compression=1, Photometric=32803, 8/16-bit in file
  byte order, strips, CFAPattern RGGB/BGGR/GRBG/GBRG, single BlackLevel /
  WhiteLevel normalisation with clamp, bilinear 3x3 same-colour demosaic to
  camera-native linear RGB, IEC 61966-2-1 encode (`lab_xyz.linear_channel_to_srgb`)
  to ARGB for `PhotoDocument`.
- `image_decode.spl` — `image/x-adobe-dng` -> `"dng"`, label, signature, decode.

Named fail-closed errors: `dng-compressed-unsupported`, `dng-linear-raw-unsupported`,
`dng-tiled-unsupported`, `dng-linearization-table-unsupported`,
`dng-unsupported-level-pattern`, `dng-unsupported-bits-per-sample`,
`dng-unsupported-cfa-pattern`, `dng-invalid-levels`, `dng-pixel-budget-exceeded`,
`dng-strip-out-of-range`, `dng-strip-truncated`, `dng-missing-dng-version`.

## Specs

`test/01_unit/lib/common/image/photo_pipeline_fidelity_spec.spl` — the
reproducing example "routes a DNG camera RAW media type to a demosaicing
decoder" (now also decodes a 16-bit big-endian fixture via the dispatch to a
hand-computed ARGB oracle) plus generalisation examples: interior/edge
bilinear oracles on a 4x4 RGGB grid, all four CFA patterns (incl. R/B sites
of GRBG/GBRG), Black/WhiteLevel in both byte orders with clamping, photo
pipeline hand-off, and malformed/unsupported inputs. `@tag:in-development`
removed: 7/7 pass. Sabotage verified: transposed CFA index and a dropped strip
bounds check each turn the spec red.

## Still open

- Compressed DNG (lossless JPEG Compression=7, JPEG XL, deflate), tiled raw IFDs.
- LinearRaw (34892), LinearizationTable, per-CFA BlackLevel / deltas,
  non-2x2 or non-Bayer CFA (X-Trans).
- Camera colour: ColorMatrix/ForwardMatrix, AsShotNeutral white balance,
  BaselineExposure, DefaultCrop/ActiveArea. Output is camera-native linear RGB.
- Higher-quality demosaic (AHD / Malvar gradient-corrected).
