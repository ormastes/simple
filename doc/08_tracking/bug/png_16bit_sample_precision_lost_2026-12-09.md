# PNG 16-bit samples lose their low byte; no 16-bit carrier or encoder

- **Date:** 2026-12-09
- **Status:** PARTIALLY FIXED 2026-12-09 — decode carrier landed; depth-16 encoder still OPEN
- **Severity:** Medium — WP-19 photo pipeline cannot keep 16-bit fidelity end to end
- **Area:** `src/lib/common/image/png_decode.spl`, `src/lib/common/image/png_encode.spl`

## Defect

`_png_sample_8bit` (`src/lib/common/image/png_decode.spl`) scales every
16-bit sample to 8 bits by keeping only the high byte, because `PngImage.pixels`
is `[u32]` ARGB8888, and there was no other decode entry point. Two samples
that differ only in the low byte (0x1200 vs 0x12FF) decoded to identical
pixels. `png_encode.spl` writes only depth-8 color types 2/6; there is no
16-bit encoder.

## Fix (decode side)

`decode_png_to_rgba16` / `decode_png_to_rgba16_bounded` return
`PngImage16(samples: [u16], width, height)`, interleaved R, G, B, A per pixel.
Both entry points share one parser/validator (`_png_decode(data, max, wide)`),
so the 16-bit path rejects exactly what the 8-bit path rejects. A 16-bit
sample is returned verbatim; depths below 16 (and 8-bit PLTE/tRNS) are widened
by PNG §13.12 bit replication, `v * 65535 / (2^depth - 1)` (0xAB -> 0xABAB).
Adam7 interlacing and tRNS (16-bit key compared at full depth) are covered.

The ARGB8888 path is unchanged: it keeps the **high byte** of a 16-bit sample
(0x80FF -> 0x80), which is what the spec of record
`test/01_unit/lib/common/image/png_decode_16bit_interlace_spec.spl` pins.

## Specs

- Reproducing: `test/01_unit/lib/common/image/png_decode_rgba16_spec.spl` —
  "keeps two 16-bit gray samples that differ only in the low byte distinct"
  (plus RGB16 0x1234, RGBA16 alpha 0x80FF with the 8-bit view still 0x80,
  gray+alpha16, Adam7 16-bit). RED 11/11 before, GREEN 11/11 after.
- Generalization: same file, "16-bit path generalises to every PNG format" —
  8-bit, 1/2-bit gray, palette+tRNS widening, 16-bit tRNS key, 16-bit Sub
  filter unit, malformed input rejected on both paths.
- `test/01_unit/lib/common/image/photo_pipeline_fidelity_spec.spl` now compares
  the 16-bit carrier; that example is GREEN. The file stays
  `@tag:in-development` only for the DNG/RAW example
  (`raw_dng_demosaic_missing_2026-12-09.md`).
- Sabotage: making `_png_sample_16bit` drop the low byte at depth 16 turns the
  reproducing spec RED; restored.

## Still open (unblock condition)

A depth-16 encoder in `png_encode.spl` (color types 0/2/4/6 at 16 bits taking
a `PngImage16`) so a 16-bit image round-trips decode -> edit -> encode without
loss. Close this record when that round-trip spec is green.
