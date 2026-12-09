# No camera RAW (DNG) decoder or demosaic in the image owner

- **Date:** 2026-12-09
- **Status:** OPEN (pinned RED, `@tag:in-development`)
- **Severity:** Medium — WP-19 RAW workflow has no starting point
- **Area:** `src/lib/common/image/image_decode.spl`

## Defect

`image_decoder_format` (`src/lib/common/image/image_decode.spl:23-42`) knows
png/jpeg/webp/svg/qoi/bmp/pnm/jpegls only; `image/x-adobe-dng` returns `""`.
No TIFF/DNG container reader, CFA (Bayer) unpacking, black/white-level
normalisation, or demosaic (bilinear or better) exists anywhere under
`src/lib` (grep for `demosaic`, `bayer`, `dng`: no owner).

## Reproducing spec

`test/01_unit/lib/common/image/photo_pipeline_fidelity_spec.spl` —
"routes a DNG camera RAW media type to a demosaicing decoder" (RED).

## Unblock condition

A bounded DNG reader in `std.common.image` producing linear CFA data, a
demosaic with an exact oracle (e.g. bilinear on an RGGB fixture), and dispatch
wiring for `image/x-adobe-dng`. Add a demosaic pixel oracle to the spec and
drop the tag.
