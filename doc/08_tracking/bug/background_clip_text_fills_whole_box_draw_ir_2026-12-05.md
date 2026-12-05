# `background-clip: text` paints the gradient over the whole box in the Draw IR lane

- **Id:** background_clip_text_fills_whole_box_draw_ir_2026-12-05
- **Severity:** P3. Gradient text (a common heading style) shows as a solid
  gradient bar at every device scale. The catalog has no instance.
- **Status:** fixed 2026-12-05 (work/render-bg-clip-text-20261205): A8 black-text mask in Draw IR, `render_text_clip` in `draw_ir_adv.spl`; spec `background_clip_text_chrome159_spec`.
- **Observed:** 2026-12-05, Rust seed `4782e31b6ea` (vulkan,cuda), base
  b374ee3bd03, Chrome for Testing 159.0.8154.6.

## Repro

```html
<style>.g{position:absolute;background:linear-gradient(90deg,#c00,#00c);
-webkit-background-clip:text;background-clip:text;color:transparent}</style>
<div class="g" style="left:10px;top:10px;font:16px Arial">Alpha Bxg ink</div>
```

Pixels over tolerance 8 against Chrome, on a 200x100 page with three such
runs: 1x 4770 (23.85 %), 2x 17909, 3x 39606, 4x 69500. Chrome paints only
the glyphs. Simple paints the whole border box with the gradient: cell
(10,10) is Chrome white and Simple (203,0,1).

## Cause

The Draw IR lane (`simple_web_layout_engine2d_fast`, used at every device
scale) has no `text` value for `background-clip`.
`engine2d/draw_ir_adv.spl` resolves only border-box, padding-box and
content-box. `paint_draw_ir.spl` passes `st.background_clip` through
without a text-mask command.

The hinted-outline note in rendering_parity skill.md ("the gradient-text
lane still takes the hinted outline at DSF > 1",
`paint_gradients_text.spl`) is about a different lane. That is the
framebuffer TTF painter `_ttf_rasterize_glyph_phased`, which the fb raster
path (`paint_raster.spl`) uses. It takes no device scale at all, and the
device-scale entry never reaches it. Switching that lane to
`sfnt_lcd_glyph_outline_unhinted` would change nothing at k > 1.

## Fix direction

Add a text-clip mask in Draw IR. Draw the run's glyph coverage into a mask
(whether Chrome's mask is A8 or LCD is not measured yet) and fill the
background layers through it. At k > 1 use the unhinted outline, as the
page LCD lane does since `lcd_text_unhinted_above_dsf1`.
