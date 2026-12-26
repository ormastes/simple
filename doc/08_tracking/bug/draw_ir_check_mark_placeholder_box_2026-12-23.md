# Text draws a placeholder box for the check mark

Status: VERIFICATION-PENDING (P2) - fixed in the text renderer, see Open

- **Date:** 2026-12-23
- **Area:** `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`

## Symptom

A check mark (U+2713) in Nunito text, for example in a checked menu item or a
checkbox, appears as a small box. The raster page painter shows a check mark
for the same page.

## Cause

Nunito has no glyph for the UI symbols: check marks, crosses, triangles. The
text renderer then took the glyph of the built-in bitmap font, which is the box.
The raster page painter draws these symbols as strokes, with no font. The text
renderer had no such rule. No bundled text font has the check mark; the one
bundled font that has it is a CJK font of 17 MB.

A second fault showed with it: the ascent of a line is measured with the first
character of the run. For a character the font lacks there is no measure, so a
check mark alone hung from the top of its line.

## Fix

`text_layout/ui_symbol_glyph.spl` has the shapes, size and advance of the raster
page painter. The text renderer uses them only where the font has no glyph. The
ascent of a run that starts with such a symbol is read with the space.

## Evidence

- `test/01_unit/lib/nogc_sync_mut/text_layout/ui_symbol_glyph_spec.spl`: native
  run before the fix with two failures (advance 8 px instead of 9 px at 12 px,
  shape and height wrong), after the fix without failures.
- `test/01_unit/lib/gc_async_mut/gpu/browser_engine/ui_symbol_glyph_raster_parity_spec.spl`
  compares with the raster page painter. This file imports the whole page
  renderer and was not run itself. The comparison was run with an exact copy of
  the painter functions, and it passed.

## Open

- Run the parity spec in a build that has room for the page renderer.
- Compare a page with a check mark with Chromium on Windows. The font folder of
  the Linux reference has no check mark, so that picture cannot be the target.
- The shape follows the raster page painter, not the outline of a font, so it
  is not expected to equal Chromium pixel for pixel.
