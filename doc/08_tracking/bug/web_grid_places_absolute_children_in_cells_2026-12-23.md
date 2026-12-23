# A grid gives an absolutely positioned child a cell

**Bug ID:** `web_grid_places_absolute_children_in_cells_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl`
**Reproducible by:** position:absolute child in a display:grid box
**Shard:** `doc/08_tracking/bug/db/web_grid_places_absolute_children_in_cells_2026-12-23.sdn`

## Description

A grid lays its absolutely positioned and fixed children out as items. They take a cell, move the items after them and
size the tracks. CSS Grid 9 gives them no cell: they are placed in the padding box of the grid.

```html
<div id="o" style="position:relative;display:grid;width:200px;grid-template-columns:120px 80px">
  <div id="p" style="position:absolute;left:0;top:0;width:100%;height:2px"></div>
  <div id="a" style="height:20px"></div><div id="b" style="height:20px"></div>
</div>
```

| Box | Chromium (x y w h) | Ours |
|---|---|---|
| o | 0 0 200 20 | 0 0 200 40 |
| p | 0 0 200 2 | 0 0 120 2 |
| a | 0 0 120 20 | 120 0 80 20 |
| b | 120 0 80 20 | 0 20 120 20 |

## Occurrence

A probe of the DOM in Chromium over 36 pages (12 theme pages, 4 window manager pages, 4 shell pages and 16 pages of
the outline and text button design of 2026-12-23): only in the 4 window scenes of the button design, `header.wm-top-menu-bar`. The
header is 84 px high instead of 40 and its first navigation starts at x 1206 instead of 17.

## Fix

Commit `1d8d1bcce2af7`: such a child takes no cell and is placed after the grid has its height, in the padding box, in the area of
the lines it names, or aligned there when it has no insets. Test:
`test/01_unit/browser_engine/grid_absolute_children_spec.spl`. The fix is neither compiled nor landed yet; the record stays open until the test has passed and the fix has landed.

## Not covered

- A grid with `direction:rtl` does not mirror its columns: with `120px 80px` Chromium puts the first item at x 80, we at 0.
- A child with four insets whose containing block is not the grid but a box further out gets the height of the grid.

## Reference

`getBoundingClientRect` in Electron 42.5.0 for Linux (Chromium 148) at 1440x920, `body` with `margin:0` and
`font:16px/20px sans-serif`. Our values come from the native layout check program built before the layout fixes of
2026-12-23; the code named here is not changed by them except by the fix below.
