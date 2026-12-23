# Cells of a table with collapsed borders have the outer border edge as their box

**Bug ID:** `web_collapsed_border_cell_rects_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl`
**Reproducible by:** table with border-collapse:collapse and bordered cells
**Shard:** `doc/08_tracking/bug/db/web_collapsed_border_cell_rects_2026-12-23.sdn`

## Description

In the collapsed model half of a shared border belongs to each cell. We report the cell with the whole border.

```html
<table style="width:200px;border-collapse:collapse"><tr>
  <td id="a" style="padding:0;border:1px solid;width:50%;height:20px"></td>
  <td id="b" style="padding:0;border:1px solid;width:50%;height:20px"></td>
</tr></table>
```

| Border | Box | Chromium, exact | Chromium, edges rounded | Ours |
|---|---|---|---|---|
| 1px | a | 0.5 0.5 99.5 21 | 1 1 99 21 | 0 0 101 22 |
| 1px | b | 100 0.5 99.5 21 | 100 1 100 21 | 100 0 100 22 |
| 2px | a | 1 1 99 22 | 1 1 99 22 | 0 0 101 24 |
| 2px | b | 100 1 99 22 | 100 1 99 22 | 99 0 101 24 |
| 3px | a | 1.5 1.5 98.5 23 | 2 2 98 23 | 0 0 102 26 |
| 3px | b | 100 1.5 98.5 23 | 100 2 99 23 | 99 0 101 26 |

A table 668 px wide with a header row, `font:700 12px/18px sans-serif`, `letter-spacing:.6px` and `padding:6px 12px`
is also 1 px too low as a whole: 65 px in Chromium, 64 px in ours. Whether the painted border lines differ was not
checked.

## Occurrence

A probe of the DOM in Chromium over 36 pages (12 theme pages, 4 window manager pages, 4 shell pages and 16 pages of
the outline and text button design of 2026-12-23): none; the tables there use separate borders.

## Reference

`getBoundingClientRect` in Electron 42.5.0 for Linux (Chromium 148) at 1440x920, `body` with `margin:0` and
`font:16px/20px sans-serif`. Our values come from the native layout check program built before the layout fixes of
2026-12-23; the code named here is not changed by them.
