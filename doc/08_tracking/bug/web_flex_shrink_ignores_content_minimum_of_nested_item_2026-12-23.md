# A shrinking flex item gets narrower than the fixed box inside it

**Bug ID:** `web_flex_shrink_ignores_content_minimum_of_nested_item_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl`
**Reproducible by:** flex row of 60 px with a nested 40 px box and a 40 px item
**Shard:** `doc/08_tracking/bug/db/web_flex_shrink_ignores_content_minimum_of_nested_item_2026-12-23.sdn`

## Description

An item with `min-width:auto` must not get narrower than its content (CSS Flexbox 4.5). We shrink it like an item
without content.

```html
<div style="display:flex;width:60px">
  <div id="o" style="display:flex"><div id="a" style="width:40px;height:20px"></div></div>
  <div id="b" style="width:40px;height:20px"></div>
</div>
```

| Box | Chromium (x y w h) | Ours |
|---|---|---|
| o | 0 0 40 20 | 0 0 30 20 |
| a | 0 0 40 20 | 0 0 30 20 |
| b | 40 0 20 20 | 30 0 30 20 |

The result is the same when `o` is `display:block` or `display:grid`, except that `a` then keeps its 40 px and sticks
out. With `min-width:0` on `o` Chromium also gives 30 and 30, so only the automatic minimum is missing.

## Occurrence

A probe of the DOM in Chromium over 36 pages (12 theme pages, 4 window manager pages, 4 shell pages and 16 pages of
the outline and text button design of 2026-12-23): none.

## Reference

`getBoundingClientRect` in Electron 42.5.0 for Linux (Chromium 148) at 1440x920, `body` with `margin:0` and
`font:16px/20px sans-serif`. Our values come from the native layout check program built before the layout fixes of
2026-12-23; the code named here is not changed by them.
