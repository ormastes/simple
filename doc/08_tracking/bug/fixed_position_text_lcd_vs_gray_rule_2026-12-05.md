# Fixed-position text: Chrome paints some of it grayscale, Simple paints all of it LCD

- **Id:** fixed_position_text_lcd_vs_gray_rule_2026-12-05
- **Severity:** P3. Colored fringes on text that Chrome renders as gray AA.
- **Status:** open. The rule has not been derived, and no code has shipped.
- **Observed:** 2026-12-05, Chrome for Testing 159.0.8154.6 at 1x,
  `--disable-prefer-compositing-to-lcd-text`, with seed `4782e31b6ea`.
  "LCD" means at least one colored-fringe pixel.

## Measured variants

- Gray:
  - a fixed div with a transparent background, alone or anywhere;
  - a fixed shrink-to-fit div with `background:#fff` (a 60 px or wider
    explicit width is LCD);
  - a fixed `<textarea>`. It is LCD with `overflow:hidden`, or when it is
    absolute.
  - the 2nd and 3rd fixed `<input>` stacked under the first at the same x.
    This holds with UA and author backgrounds, and at an x offset of 80 px.
- LCD:
  - the first fixed input;
  - a 2nd input at an x offset of 160 px;
  - a 2nd input at y + 240;
  - a 2nd input in the same row, 180 px to the right;
  - a 2nd input that is wider than the first (`size=30` after `size=10`;
    the reverse is gray);
  - select then input, button then input, input then button;
  - input then a shrink-to-fit `#fff` div (the same div alone is gray).

## Cause (hypothesis)

The likely mechanism is Blink's PendingLayer merge in `pending_layer.cc`:
- a MaximumCoveredRect opaque rect;
- a merge refused when it would lose LCD text;
- the sparsity tolerance;
- the overlap stop.

That explains most rows but not all. The same-row input pair and the input
followed by a div do not fit.

Layer introspection failed. CDP `LayerTree` sent no events in headless, and
`--show-composited-layer-borders` does not reach screenshots.

## Fix direction

Derive the rule from `pending_layer.cc` and
`paint_artifact_compositor.cc`, then implement it in the Draw IR text
lane. Do not ship a tag-order heuristic. The variant HTML is under the lane
scratch `textres/fx/` (v01-v16, w01-w14, x01-x11). Regenerate it from the
table above if the scratch is gone.
