# A shrink-to-fit box around several text runs is 1 px off

**Bug ID:** `web_shrink_to_fit_sums_rounded_run_widths_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl`
**Reproducible by:** float with two spans at 11 12 13 14 or 21 px sans-serif
**Shard:** `doc/08_tracking/bug/db/web_shrink_to_fit_sums_rounded_run_widths_2026-12-23.sdn`

## Description

The width of each run is rounded before the sum. Chromium adds the exact widths and rounds the edges.

```html
<div style="font-size:12px;line-height:24px"><div id="o" style="float:left"
  ><span id="a">NORMAL</span><span id="b">Theme</span></div></div>
```

| Font size, first text | Box | Chromium, exact | Chromium, edges rounded | Ours |
|---|---|---|---|---|
| 11px `NORMAL` | o width | 80.5 | 81 | 80 |
| 12px `NORMAL` | o width | 87.813 | 88 | 87 |
| 13px `in NORMAL` | o width | 108.859 | 109 | 108 |
| 14px `NORMAL` | o width | 102.438 | 102 | 103 |
| 21px `NORMAL` | o width | 153.656 | 154 | 153 |
| 12px `NORMAL` | b x, width | 50.453, 37.359 | 50, 38 | 50, 37 |

One run alone (`NORMAL Theme` in one span) is right.

## Occurrence

A probe of the DOM in Chromium over 36 pages (12 theme pages, 4 window manager pages, 4 shell pages and 16 pages of
the outline and text button design of 2026-12-23): none has a shrink-to-fit box with more than one run.

## Reference

`getBoundingClientRect` in Electron 42.5.0 for Linux (Chromium 148) at 1440x920, `body` with `margin:0` and
`font:16px/20px sans-serif`. Our values come from the native layout check program built before the layout fixes of
2026-12-23; the code named here is not changed by them.
