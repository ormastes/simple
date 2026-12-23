# No kerning at the edge of a b element with normal weight, and nested runs 2 px low

**Bug ID:** `web_no_kerning_into_nested_b_element_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl`
**Reproducible by:** A in b with font-weight 400 followed by V at 40px
**Shard:** `doc/08_tracking/bug/db/web_no_kerning_into_nested_b_element_2026-12-23.sdn`

## Description

Chromium shapes touching text of one font as one run, also across element edges.

```html
<div style="font-size:40px;line-height:48px"
  ><b style="font-weight:400"><span id="a">A</span></b><span id="b">V</span></div>
```

| Page | Box | Chromium, edges rounded | Ours |
|---|---|---|---|
| as above | a | 0 2 24 44 | 0 4 27 44 |
| as above | b | 24 2 26 44 | 27 2 27 44 |
| `span` instead of `b` | a | 0 2 24 44 | 0 4 24 44 |
| no nested element | a | 0 2 24 44 | equal |

Exact values of Chromium: `a` 23.719 wide, `b` at 23.719. Two separate faults: the pair `AV` is not kerned across
`b` (with a nested `span` it is), and the box of a run inside two inline elements starts at y 4 instead of 2.

## Occurrence

A probe of the DOM in Chromium over 36 pages (12 theme pages, 4 window manager pages, 4 shell pages and 16 pages of
the outline and text button design of 2026-12-23): none.

## Reference

`getBoundingClientRect` in Electron 42.5.0 for Linux (Chromium 148) at 1440x920, `body` with `margin:0` and
`font:16px/20px sans-serif`. Our values come from the native layout check program built before the layout fixes of
2026-12-23; the code named here is not changed by them.
