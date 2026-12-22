# Pair kerning from GPOS is not applied

**Bug ID:** `text_gpos_pair_kerning_not_applied_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/common/encoding/sfnt_kern.spl`
**Reproducible by:** html text with To or AV in Nunito or ro in Segoe UI Regular
**Shard:** `doc/08_tracking/bug/db/text_gpos_pair_kerning_not_applied_2026-12-23.sdn`

## Description

`sfnt_kern.spl` reads only the `kern` table. HarfBuzz, and so Chromium, uses the GPOS `kern` feature when the font has
one for the script, and the `kern` table only otherwise.

| Font | `kern` table | GPOS `kern` for Latin | Effect |
|---|---|---|---|
| Nunito (main font of the four themes) | no | pair formats 1 and 2 | no kerning at all |
| Segoe UI Regular | yes | format 1 through extension lookups | 310 of 8836 ASCII pairs differ |
| Segoe UI Bold, Arial, Arial Bold | yes | yes | 0 of 8836 pairs differ |
| Consolas, Noto Sans Mono | no | no | none |

Nunito in Chromium, "Settings To AV We Yo file", right end of the ink in px:
170 with kerning and 174 without at 400 14px, 295 and 302 at 700 24px.

Segoe UI Regular, units of 2048: "ro" -27 in `kern`, 0 in GPOS; "ox" -25 and 0; "AV" -117 and -140; "To" -211 and
-200; "We" -49 and -80. "The quick brown fox jumps" at 13 px differs in 516 px (487 by more than 8, max 120), starting
at "ro". "Settings 0123" is equal at eight sizes. That the table choice explains all 516 px was not shown by a render.

Reference: Electron 42.5.0 for Linux, software raster, same font files
(`tools/electron-live-bitmap/linux_reference_capture.shs`). Our pictures: CPU lane, second frame, a native render
program built from cfaf1d6029d5d with local link traps. The code named here is the same on release/1.0.0 at
d193fca978c19.

## Order

For Nunito this comes after `web_nunito_drawn_extralight_for_every_weight_2026-12-23`: its kerning also varies with
the weight, so GPOS variation data (GDEF) may be needed.

## Open

GPOS PairPos formats 1 and 2 and extension lookups for the default script and language, `kern` table as the fallback,
bounds checks on every offset. Readers used for shaping exist in `src/lib/skia/feature/shaper/ot_layout_gpos.spl`.
Text widths change. No spec covers this yet.
