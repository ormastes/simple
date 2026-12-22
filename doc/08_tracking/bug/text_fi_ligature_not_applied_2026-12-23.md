# The fi ligature of Nunito is not applied

**Bug ID:** `text_fi_ligature_not_applied_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`
**Reproducible by:** html text with the word file in Nunito
**Shard:** `doc/08_tracking/bug/db/text_fi_ligature_not_applied_2026-12-23.sdn`

## Description

Chromium draws "fi" in Nunito as one glyph. We draw two. With weight and kerning taken out of the comparison (Chromium
at weight 200 without kerning) the word "file" is the only difference left: 68 px at 14 px, 140 px at 24 px.
That it is the ligature was read from the pictures, not from the font's GSUB table.

Reference: Electron 42.5.0 for Linux, software raster, same font files
(`tools/electron-live-bitmap/linux_reference_capture.shs`). Our pictures: CPU lane, second frame, a native render
program built from cfaf1d6029d5d with local link traps. The code named here is the same on release/1.0.0 at
d193fca978c19.

## Open

Default ligatures (`liga`) for Latin text. Other fonts and ligatures were not checked. No spec covers this yet.
