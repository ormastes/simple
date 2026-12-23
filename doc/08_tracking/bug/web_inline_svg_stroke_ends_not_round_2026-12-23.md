# Inline `<svg>` strokes end square where round ends are asked for

**Bug ID:** `web_inline_svg_stroke_ends_not_round_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl`
**Reproducible by:** an inline `<svg stroke-linecap='round' stroke-linejoin='round'>` with a 1.5 px stroke at 16 px
**Shard:** `doc/08_tracking/bug/db/web_inline_svg_stroke_ends_not_round_2026-12-23.sdn`

## Description

The 16 glyphs of the four themes as inline `<svg>`, at 16 and 32 px, against Chromium (Electron 42.5.0, software
raster, scale 1, page 340x160): 5344 pixels differ, 2139 of them by more than 16, 676 by more than 64, at most 238.

## Cause: not proven

The drawing code (`_html_draw_ir_svg_shape_commands`) reads `stroke` and `stroke-width` but never `stroke-linecap` or
`stroke-linejoin`, so round ends and joins cannot come out. Whether that explains all of the difference was not
measured; edge coverage may have a part in it.

## How this relates to SVG pictures

`data:image/svg+xml` pictures (CSS backgrounds and `<img>`) go through the skia SVG codec, not through this code. The
codec alone, its rasters blended over white, differs from the same references in 695 pixels by more than 16 and in 10
by more than 64. The two figures were made in different ways: the first by the full renderer, the second by the codec
alone. They are comparable only when the picture pages have run through the renderer.

## Open

Read both attributes, or draw inline `<svg>` with the codec as well. No spec covers this yet.
