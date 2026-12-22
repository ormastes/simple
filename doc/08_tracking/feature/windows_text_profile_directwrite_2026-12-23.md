# Feature request: Windows text profile (DirectWrite look)

**Status:** requested, not planned. Nothing is built.
**Created:** 2026-12-23

## Why

Our text matches Chromium on Linux: FreeType's light autohinter, Skia's LCD filter and gamma. Chromium on Windows uses
DirectWrite and looks different. This is not a fault in our path; it is a second look we do not offer.

"The quick brown fox jumps", Arial 16 px: 1388 px differ from Windows Chromium (1232 by more than 8, max 240), 0 px
from Linux Chromium.

## What Windows Chromium does

A model fitted to captures gives 0 differing pixels for Segoe UI 13, Arial 18, 19, 20, 21, 24 and Arial Bold 16:

- hinting with the font's own instructions; from 18 px also vertical antialiasing (`NATURAL_SYMMETRIC`), as Arial's
  `gasp` table asks
- six samples per pixel across, box filter one pixel wide
- a contrast curve on sRGB values with contrast 1.0. DirectWrite itself reports gamma 1.8 and contrast 0.5; where 1.0
  comes from is unknown, and it may depend on the machine

Open in the model: Arial 16 (letters k, w, x: 11 px) and three colour cases at 24 px (12, 11 and 14 px).

Putting one Linux stage at a time into the model, sum of channel differences:
hinting 76,044, filter 39,635, vertical antialiasing 18,596, gamma and contrast 11,614. Changing only the gamma on our
side brings 1388 down to 1372 px.

## What it needs

A selectable profile. The Linux profile stays the default, and SimpleOS keeps it.

- either a TrueType instruction interpreter (none was found in our font code)
- or DirectWrite through a new extern, which needs approval and works on Windows only

## Tests first

1. Contrast table: coverage 43, 85, 128, 170, 213 gives 38, 77, 119, 161, 209.
2. Glyph coverage of `T` and `h` against stored DirectWrite values (`T` stem: `ffffdf 8f2700 0057b7`).
3. A page against a Windows capture, tied to the hash of arial.ttf (b3658eadae55e682...), with a stated skip elsewhere.

Do not retune `lcd_s32_tables.spl` or the autohinter for this: they are exact for Linux.
