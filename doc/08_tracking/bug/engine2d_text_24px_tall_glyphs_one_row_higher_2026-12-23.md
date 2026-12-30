# Tall glyphs of 24 px text start one pixel row higher than in Chromium

**Bug ID:** `engine2d_text_24px_tall_glyphs_one_row_higher_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/engine.spl`
**Reproducible by:** `sh tools/pixel_compare/engine_equality.shs --only 02_text`
**Shard:** `doc/08_tracking/bug/db/engine2d_text_24px_tall_glyphs_one_row_higher_2026-12-23.sdn`

## Description

`Settings 0123` in Arial 24 px at top 60 px starts at row 64; Chromium starts at row 65. The baseline
is right: the rows below it (82 to 86) carry nearly the same ink (995 and 1018, 1963 and 1964, 2324
and 2327, 3747 and 3565, 2416 and 2393). So tall glyphs are one row higher; the line is not shifted.

A likely cause is vertical grid fitting of the outline. That was not checked.
