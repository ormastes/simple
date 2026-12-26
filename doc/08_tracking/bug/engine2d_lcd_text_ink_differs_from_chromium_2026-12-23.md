# LCD text has a different amount of ink than Chromium at the right position

**Bug ID:** `engine2d_lcd_text_ink_differs_from_chromium_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/engine.spl`
**Reproducible by:** `sh tools/pixel_compare/engine_equality.shs --only 02_text`
**Shard:** `doc/08_tracking/bug/db/engine2d_lcd_text_ink_differs_from_chromium_2026-12-23.sdn`

## Description

Page `02_text`, CPU lane, against Electron 42.5.0 with software raster and LCD text. The position is
right: left and right columns are the same on all three lines and no shift by one pixel is a better
match, against the LCD reference and against one taken with `--disable-lcd-text`.

| line | ink Chromium | ink ours | difference |
|---|---|---|---|
| Arial 16 px | 457548 | 504317 | +10 % |
| Arial 24 px | 368591 | 389286 | +6 % |
| Arial 16 px bold | 318150 | 313859 | -1 % |

Ink is the sum of (255 - channel) over the line. Both 16 px lines were drawn by the fallback,
because the normal glyph batch refused them, so only the 24 px line shows the normal path.

## Needed

Find why the 16 px batch is refused first, then measure again. Then compare contrast and gamma of
the LCD coverage with Chromium's.
