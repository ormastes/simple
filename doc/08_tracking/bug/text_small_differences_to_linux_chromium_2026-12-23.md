# Three small text differences to Chromium on Linux

**Bug ID:** `text_small_differences_to_linux_chromium_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`
**Reproducible by:** html text in Consolas 13 px and Arial 60 px and Arial 13 px
**Shard:** `doc/08_tracking/bug/db/text_small_differences_to_linux_chromium_2026-12-23.sdn`

## Description

| Page | Differing | What is known |
|---|---|---|
| "Settings 0123", Consolas 13 px | 610 px | equal when our picture is moved down one row, so a line position fault |
| "Building", Arial 60 px | 1019 px, 393 by more than 8, max 127 | `i` within 1 level; `B u d n g` differ. 48 px is equal |
| "Settings 0123", Arial 13 px | 27 px | only the letter `i`, at pen 43.1245 px, just below the quarter-pixel step at 43.125 |

Likely for the last one: we keep the pen in thousandths of a pixel, which rounds it over the step. Not proven.
The causes of the first two were not looked for.

31 of the 35 pages are equal; the fourth that differs is Segoe UI 13 px, in
`text_gpos_pair_kerning_not_applied_2026-12-23`. The pages with the bundled fonts are not part of the 35.

Reference: Electron 42.5.0 for Linux, software raster, same font files
(`tools/electron-live-bitmap/linux_reference_capture.shs`). Our pictures: CPU lane, second frame, a native render
program built from cfaf1d6029d5d with local link traps. The code named here is the same on release/1.0.0 at
d193fca978c19.
