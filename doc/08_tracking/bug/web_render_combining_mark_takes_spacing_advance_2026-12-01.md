# Web renderer gives a combining mark its own advance

- **Status:** FIXED 2026-12-01 (`work/web-combining-mark-advance-20261201`); was OPEN (P3) — text shaping, found 2026-12-01 on Linux aarch64.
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

## Fix (2026-12-01)

- One predicate, `codepoint_is_cluster_extend` (`std.common.encoding.utf8`),
  replaces the private `_utf8_cp_is_cluster_extend` (now in
  `simple_web_bidi_text.spl`'s bdo reversal).
- No advance, no kern for a mark in `FontRenderer._text_pen_milli` (layout,
  exact width, pen phases): the base's kern with the next glyph is moved
  onto the base, so a mark's step is exactly 0 (a negative step made
  `font_batch_apply_advances` drop the staged run). Same rule in
  `ttf_measure_text_px_milli` / `ttf_paint_text_aa_clip_range_adv`; the
  style-advance clamp in `simple_web_html_layout_renderer_core.spl` no longer
  floors a mark to 1 px.
- Paint (cpu_simd): the staged mark quads are centred on the base's advance
  box (`font_batch_center_marks`, `font_advance_layout.spl`). The gray
  `ttf_paint_text_aa_clip_range_adv` lane got the same rule but is NOT
  exercised by any spec: a `cpu_simd` render never reaches it.
- Spec: `test/01_unit/browser_engine/combining_mark_zero_advance_chrome159_spec.spl`
  AC-1..AC-6: 0/6 on the unfixed tree; AC-6 alone red without the quad
  centring (mark ink 42..52, Chrome 24..36); AC-5 alone red without the kern
  back-fill (`TA&#x301;Vo` 4 ink runs); 6/6 with the fix. The case above
  now inks 1, 10, 14, 17, 26, Chrome's.

Limits, stated (no GPOS mark positioning, no canonical composition):
- Horizontal: Chrome's mark ink centre is ~2.5 px right of the base advance
  centre at 64 px (`e`, `l`, `m`; Liberation-metric default sans); Simple's
  is on it (< 1 px at 16 px).
- Vertical: Simple keeps the font's design height for every base (acute ink
  at y 5..13 of an 80 px line at 64 px). Chrome lowers it over an x-height
  base (14..23 over `e`, ~9 px lower; ~2 px at 16 px) and raises it over a
  tall base (3..10 over `l`).
- A second mark overlaps the first instead of stacking (no mark-to-mark).
- Chrome composes `A` + U+0301 to the precomposed `Á` (different kern
  pairs: `TA&#x301;Vo` inks 1, 10, 21); Simple keeps the decomposed pair and
  the `A`/`V` kern (1, 29, as plain `TAVo`).
- Letter-spacing on a mark and a char-level wrap between base and mark are
  not covered.
