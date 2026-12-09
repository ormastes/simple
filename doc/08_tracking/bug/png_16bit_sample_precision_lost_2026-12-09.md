# PNG 16-bit samples lose their low byte; no 16-bit carrier or encoder

- **Date:** 2026-12-09
- **Status:** OPEN (pinned RED, `@tag:in-development`)
- **Severity:** Medium — WP-19 photo pipeline cannot keep 16-bit fidelity end to end
- **Area:** `src/lib/common/image/png_decode.spl`, `src/lib/common/image/png_encode.spl`

## Defect

`_png_sample_8bit` (`src/lib/common/image/png_decode.spl:298-301`) scales every
16-bit sample to 8 bits by keeping only the high byte, because `PngImage.pixels`
(`png_decode.spl:6-10`) is `[u32]` ARGB8888. Two samples that differ only in
the low byte (0x1200 vs 0x12FF) decode to identical pixels. `png_encode.spl`
writes only depth-8 color types 2/6; there is no 16-bit encoder.

## Reproducing spec

`test/01_unit/lib/common/image/photo_pipeline_fidelity_spec.spl` —
"keeps two 16-bit samples that differ only in the low byte distinct" (RED).
The existing `png_decode_16bit_interlace_spec.spl` pins the current high-byte
behaviour of the ARGB8 path and stays valid.

## Unblock condition

A 16-bit-per-channel decode entry point in the image owner (e.g. RGBA16 `[u16]`
or `[u64]` carrier) plus a matching depth-16 encoder, with the ARGB8 path kept
as a down-conversion. Then make the spec compare the 16-bit carrier and drop
the tag.
