# Bundled Nunito is drawn in ExtraLight for every font weight

**Bug ID:** `web_nunito_drawn_extralight_for_every_weight_2026-12-23`
**Status:** open (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/nogc_sync_mut/text_layout/font_provider.spl`
**Reproducible by:** html text in Nunito at font-weight 400 and 700
**Shard:** `doc/08_tracking/bug/db/web_nunito_drawn_extralight_for_every_weight_2026-12-23.sdn`

## Description

`Nunito[wght].ttf` is a variable font (wght 200 to 1000, default 200). We draw the default instance whatever
`font-weight` says, so regular and bold text look the same and far too light. The theme design
(`doc/05_design/theme_pro_four_config.md`) and the theme CSS lane make Nunito the main font of
liquid_light, liquid_dark, glass_light and glass_dark.

Line "Settings To AV We Yo file", pixels that differ from Chromium:

| CSS | Differing | By more than 8 | Our ink / Chromium's |
|---|---|---|---|
| 400 13px | 1068 | 1036 | 0.548 |
| 400 14px | 1104 | 1060 | 0.552 |
| 400 24px | 2760 | 2604 | 0.564 |
| 700 14px | 1334 | 1293 | 0.382 |
| 700 24px | 3277 | 3149 | 0.393 |

Proof of the cause: our 400 14px picture against Chromium at weight 200 without kerning differs in 68 px, all in the
word "file" (see `text_fi_ligature_not_applied_2026-12-23`).

Reference: Electron 42.5.0 for Linux, software raster, same font files
(`tools/electron-live-bitmap/linux_reference_capture.shs`). Our pictures: CPU lane, second frame, a native render
program built from cfaf1d6029d5d with local link traps. The code named here is the same on release/1.0.0 at
d193fca978c19.

Noto Sans Mono 400 at 13 px, the code font of the themes, is equal (0 px): its default instance is 400. Its bold was
not checked. The other bundled variable fonts were not checked.

## Not a fix

RW-10 in the design says "only 400 and bold" work today. For Nunito neither does.

## Open

Apply the requested weight: `avar`, `gvar` with interpolation of untouched points, and `HVAR` for the advances. A
`gvar` reader exists in `src/lib/skia/feature/glyph/ot_parser_gvar.spl`; whether it is complete was not checked.
`assets/fonts/google-fonts/ofl/nunito/Nunito-Medium.ttf` is a static file but only one weight.
Text widths change. No spec covers this yet.
