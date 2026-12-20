# Fixed-position text: Chrome paints some of it grayscale, Simple painted all of it LCD

- **Id:** fixed_position_text_lcd_vs_gray_rule_2026-12-05
- **Severity:** P3. Colored fringes on text that Chrome renders as gray AA.
- **Status:** the LCD / gray DECISION is fixed (rule derived from Blink and
  implemented). Two residuals stay open, listed at the end: the 1x gray
  glyph raster, and families outside the model.
- **Observed:** 2026-12-05, Chrome for Testing 159.0.8154.6 at 1x,
  `--disable-prefer-compositing-to-lcd-text`, with seed `4782e31b6ea`.
  "LCD" means at least one colored-fringe pixel.

## The rule (Chromium 159.0.8154.6 sources)

cc allows LCD text on a layer only when the layer is opaque, or its text is
known to be on an opaque background
(`content_layer_client_impl.cc`: `SetContentsOpaque` needs a non-transparent
background colour and `RectKnownToBeOpaque` containing the layer rect;
otherwise `SetContentsOpaqueForText(TextKnownToBeOnOpaqueBackground)`).
A viewport-fixed box sits behind a compositing boundary, so its paint chunks
never merge into the (opaque) scrolling contents layer. They form layers of
their own:

1. **Chunk** (`paint_chunker.cc`): `rect_known_to_be_opaque` is the
   `MaximumCoveredRect` of the opaque rects painted so far in that chunk;
   a text item sets `text_known_to_be_on_opaque_background` to "that rect
   contains the item's visual rect". Opaque rects are enclosed px
   (`drawing_display_item.cc`; a rounded rect is inset by 0.3 x radius), the
   text's visual rect is the enclosing px rect. So a shrink-to-fit `#fff`
   div 51.11 px wide (`Div one`, 16px serif) paints a 51 px background under
   a 52 px text rect: not on opaque, gray. 52 px exactly (`Div two`), a
   fraction of 1/2 or more, or 1 px of padding: LCD.
2. **Controls:** a text / button `<input>` and a `<select>` paint the label
   in a chunk of its own (clipped), with no opaque rect. A `<button>` paints
   it in the box's chunk.
3. **Layerizer** (`paint_artifact_compositor.cc` `LayerizeGroup`): each chunk
   tries to merge into the previous layers, newest first, and stops at the
   first one it overlaps. Fixed boxes with the same compositing reasons may
   merge (`TransformPaintPropertyNode::CanMergeForFixedPosition`).
4. **`PendingLayer::CanMerge`** (`pending_layer.cc`): refused when
   `union area - home area - guest area > 10000` (x dpr^2), and when the
   merged layer would not be opaque for text while either side has text that
   is. The merged opaque rect is `gfx::MaximumCoveredRect(home, guest)`: the
   home rect unless the guest is strictly larger (or their covered union).

Consequences, all measured: the label of a second fixed input stacked under
an equal first one is refused by the merged layer (its opaque rect is the
first box), overlaps it and layers alone, gray; a larger second box, or one
past the sparsity tolerance, is LCD; a submit under an input is gray, a
`<button>` there is LCD; a transparent fixed div before an input makes one
gray layer of both.

The earlier "input then `#fff` div is LCD" row was a label confound: that
div said `Div two` (52 px), the lone gray one `Div one` (51.11 px). The
"same row, 180 px right" pair overlaps by 5 px (inputs are 185 px wide), so
the covered union holds both labels.

## Implementation

`_html_draw_ir_fixed_layer_gray_text` and the `_fl_*` helpers in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_draw_ir.spl`
replay steps 1-4 over the page's fixed boxes in whole CSS px and put
`text-lcd:0` on the text commands of a layer that is not opaque for text
(`#text` runs and control values). Spec:
`test/01_unit/browser_engine/fixed_layer_merge_lcd_text_chrome159_spec.spl`.

Measured constants and assumptions in the replay:
- The UA theme frame of a control is opaque 2 px in from its box (a 185x21
  input: 181x17). Measured, not read from the theme code: an authored
  181x17 box stacked under a UA input is gray (not strictly larger), a
  182x17 one is LCD.
- A control's own label chunk is clamped into that opaque rect. This is an
  assumption that fits every lone control (input, submit, select: LCD); the
  label's real clip rect was not derived.
- No verdict above Skia's 48 device px LCD cutoff (13.333px at k = 4):
  Chrome has no LCD there, and `text-lcd:0` would drop the exact-area gray
  cells (0 -> 415 px on the submit page at 4x; the older opaque-ancestor rule
  had this bug, 952 px on a transparent fixed div at 4x, now 0).
- Outside the model a `#text` keeps the opaque-ancestor rule and a control
  value stays LCD, as before.

Decision agreement over the probe set at 1x (61 pages: v01-v16, w01-w14,
x01-x11 and 20 new ones): 40 -> 60 pages equal Chrome's LCD / gray bands, none
went from agree to disagree; 12554 -> 11353 px in total.

## Open

- **Gray glyph raster: FIXED 2026-12-07** (`gray_text_light_hint_quarter_phase_chrome159_spec`,
  red 0/5 -> 5/5). A gray run drew on the plain whole-px glyph path (about
  110-130 px per short label; 1055-1725 px per 400x120 probe page at 1x).
  Chrome draws gray text with its LCD lane's glyphs (light hinted at
  device scale 1, unhinted above, quarter-px phases) as an A8 mask through
  the luminance preblend. The run now stays on the LCD lane with `lcd_a8`
  and gray atlas cells (`lcd_a8_gray`): every probe at 12 / 13.333 / 16px
  (Arial, system-ui, coloured, white on dark, the stacked `Go`) is 0 px
  over tol 8 at 1x, and 10-12px labels are 0 at 4x. The `_gray_applies`
  route measured here before (99 / 300 px) was the wrong outline: it is
  unhinted at 1x.
- **Outside the model** (the page keeps the older "opaque ancestor" rule):
  a fixed `<textarea>` (Chrome: gray, LCD with `overflow:hidden`; the scroller
  chunks were not derived), fixed boxes with overflow clips, images, tables,
  lists, transforms, opacity, `z-index`, and positioned content painted after
  the first fixed box.
- **cc-side reasons are not modelled.** A fixed input with
  `will-change:transform` or any `filter` is gray in Chrome even alone (cc
  `kWillChangeTransform` / `kPixelOrColorEffect`). Boxes with effects,
  filters, `contain:paint`, `will-change`, and controls with positioned,
  floated or replaced descendants switch the model off: 336 px on each of
  the two probes, as on base.
- **Whole-px geometry.** Sparsity and containment use the engine's whole-px
  boxes; a box placed by a fractional `right` can sit a px off Chrome's
  bounds, which matters only within a few hundred px^2 of the 10000 px^2
  tolerance.
