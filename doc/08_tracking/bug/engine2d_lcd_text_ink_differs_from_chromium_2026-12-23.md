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

The first frame of a process is not usable for this: the first text of each font face goes to the
bitmap fallback on this base (fixed on release/1.0.0 by 9b91dcdb38c49 and b8289017412e3). An earlier
version of this table gave ink for the two 16 px lines from that fallback; those two rows were void.

Second frame, normal glyph path, black on white (ink is the sum of 255 - channel):

| text | ink ours / Chromium | pixels that differ | measured by |
|---|---|---|---|
| Arial 16 px, `The quick brown fox jumps` | 1.105 | 1388 | this lane and RW-8 |
| Arial 16 px bold, `The quick brown` | 1.000 | 905, max 255 | RW-8 |
| Arial 24 px, `The quick brown` | 1.044 | 1469 | RW-8 |

White text on black is the other way round, 0.968 (RW-8).

## Cause (found by the RW-8 lane, not repeated here)

The two sides use different glyph rasterisers. Our path copies Chromium on Linux (FreeType light
autohint and Skia's LCD filter); this reference is Chromium on Windows, which uses DirectWrite. It is
not a blending fault. RW-8 took DirectWrite coverage of the same `arial.ttf` and composited it with a
small model: 0 pixels differ from the Chromium pictures for Segoe UI 13, Arial 18, 19, 20, 21 and 24,
and bold 16. Regular Arial 16 keeps 11 pixels (diagonals of k, w and x), which is unexplained.

## Against Chromium on Linux: no difference

Reference: Electron 42.5.0 linux-x64 in WSL, software raster, byte copies of the same font files (set
up by the RW-8 lane). Measured here on the CPU lane, 320x200, black on white:

| text | first frame of a process | later frames |
|---|---|---|
| Arial 16 px, `The quick brown fox jumps` | 1011 pixels differ, max 168 (fallback) | 0 |
| Arial 16 px, `Settings 0123` | not measured | 0 |
| Arial 24 px, `The quick brown fox jumps` | not measured | 0 |
| Arial 24 px, `Settings 0123` | not measured | 0 |

On page `02_text`, drawn once, the 24 px line has 0 differing pixels; the two 16 px lines (1011 and
385) are the first text of their face and went to the fallback.

## Needed

Nothing in the glyph path. The comparison tool takes Electron on Linux as the reference when
`LINUX_REFERENCE_DIR` is set. Close this as a reference difference once a build with the first-text
fix draws `02_text` with 0 differing pixels in its first frame. Do not tune `lcd_s32_tables.spl` or
the hinter towards the Windows pictures: the chrome159 specs pin the Linux values.
