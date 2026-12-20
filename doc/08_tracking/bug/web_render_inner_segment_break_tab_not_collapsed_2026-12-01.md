# web render: a newline or tab inside a normal-flow text node is not collapsed (paints a box)

- **Status:** fixed
- **Filed:** 2026-12-01
- **Severity:** P2. Pretty-printed HTML puts source newlines inside text all the time, so every such run shows a box glyph and is too wide.
- **Area:** HTML text layout / paint, `src/lib/gc_async_mut/gpu/browser_engine/` (the `#text` run `text_value` handed to paint)
- **Reproduces on:** `origin/release/1.0.0` at `646a0f5fe99`, seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple` (56124544 B), `cpu_simd`, device scale 1. It also reproduces on PR #13359's branch, which does not touch whitespace handling.
- **Found while:** fixing underline skip-ink on PR #13359 (`work/web-skipink-kana-20261201`).

## Symptom

Under `white-space: normal`, a segment break (LF, CR LF) or a tab *inside* a text node should collapse to a single space, as CSS Text 3 §4.1 requires.

- **What Simple does:** the raw codepoint stays in the run's Draw IR `text_value`, and the run paints a box glyph where the space belongs. Everything after it shifts right.
- **What Chrome does:** it renders `gypsy\npage` exactly like `gypsy page`. This is the spec behaviour and was not re-measured against Chrome in this session.
- **Not affected:** source whitespace at the start or end of the node is trimmed correctly. `"\n  gypsy page\n"` yields the run `gypsy page`.

## Repro

The page is `<div style="position:absolute;left:10px;top:10px">BODY</div>`, with `body` styled `margin:0;background:#fff;font:16px Liberation Sans;color:#000`, at 400x300.

Ink was measured as dark column runs over rows 0–39, from `simple_web_layout_render_html_pixels_engine2d_at_device_scale(html, 400, 300, 1, "cpu_simd")`:

| BODY | dark columns |
|---|---|
| `gypsy page` | 11-17 19-26 28-34 36-42 44-51 **57-64** 66-73 75-81 84-90 |
| `gypsy` LF `page` | 11-17 19-26 28-34 36-42 44-51 **53-57** 61-67 69-84 87-94 |
| `gypsy` TAB `page` | same as LF |
| `gypsy` CR LF `page` | … 44-51 **53-57** 61-65 69-75 77-92 95-102 (two boxes) |
| `gypsy` LF TAB `page` | same as CR LF |

- The box at 53-57 sits where the space should be.
- `page` then starts at 61 instead of 57.

Draw IR text commands (`simple_web_layout_render_html_draw_ir(html, 400, 300)`), with the control characters made visible:

```
gypsy\npage      -> [gypsy<LF>page]
gypsy\tpage      -> [gypsy<TAB>page]
gypsy\r\npage    -> [gypsy<CR><LF>page]
gypsy\n\tpage    -> [gypsy<LF><TAB>page]
```

The probe scripts are scratch `.spl` files, `ink_probe.spl` and `ws_probe.spl`. Each one renders the five bodies above and prints the column runs or the `text_value` of the text commands.

## Expected

In a `white-space: normal` / `nowrap` text node, inner tab, LF, CR and FF are collapsed together with the spaces around them into one space before measuring and painting.

- `text_value` should read `gypsy page`.
- The ink should match the `gypsy page` row.
- `pre`, `pre-wrap` and `pre-line` keep their own rules.

## Consequences seen

- The width of every affected run is wrong, so wrapping, alignment and hit areas shift.
- PR #13359's underline skip-ink gives such a run one unbroken rule, because the pen walk cannot describe a box that the painter advances. Fixing this bug lets those runs get cuts again with no skip-ink change.

## Not yet traced

Where the collapse is skipped: the HTML tree builder (`_parse_html_with_limits` in `simple_web_html_layout_renderer_foundation.spl` keeps `text_data` raw), the line builder, or the paint run split. A fix should start from a spec that pins the ink row above.
