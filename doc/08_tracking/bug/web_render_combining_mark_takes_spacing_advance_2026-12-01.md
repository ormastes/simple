# Web renderer gives a combining mark its own advance

- **Status:** OPEN (P3) — text shaping, found 2026-12-01 on Linux aarch64.
- Binary: interim seed `/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple`.
- Ran from: `work/web-bdo-nested-caption-20261201` on release/1.0.0 `ab8d0c19209`.

`<div style="font:16px sans-serif">olle&#x301;h</div>` (U+0301 COMBINING
ACUTE ACCENT after `e`, no bidi involved) paints the accent to the RIGHT of
the `e` and pushes the `h` 4 px right. Ink-run starts (ink = every channel
< 160, 400x300, k = 1):

| Renderer | Starts |
|---|---|
| Chrome 159 headless | 1, 10, 14, 17, 26 |
| Simple cpu_simd | 1, 10, 14, 17, 30 |

Chrome (HarfBuzz) zeroes a mark's advance and attaches it over its base
(GDEF mark class / GPOS mark-to-base, or the fallback mark positioning).
Simple's measure and paint (`ttf_measure_text_px_milli`,
`ttf_paint_text_aa_clip_range_adv` in
`simple_web_html_layout_renderer_paint_gradients_text.spl`) add the mark
glyph's `hmtx` advance like a spacing glyph and draw it at the pen.

## Expected

A combining mark (General Category Mn, at least the ranges
`utf8_cp_is_cluster_extend` lists) adds no advance in measure, wrap and paint,
and is drawn over the preceding base, so the ink above matches Chrome's.

## Notes

- Found while pinning bdo reversal by grapheme cluster
  (`bdo_bidi_override_chrome159_spec.spl` AC-7). That spec pins a case with
  nothing painted after the marked cluster (`<bdo dir=rtl>e&#x301;ab</bdo>`
  vs `bae&#x301;`), so it checks cluster order without depending on this bug.
- No catalog page carries a combining mark (checked `examples/06_io/ui/web_catalog/*.html`).
