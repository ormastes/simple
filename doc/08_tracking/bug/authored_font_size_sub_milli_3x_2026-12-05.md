# An authored font size finer than milli-px keeps the truncated size at device scale 3

- **Id:** authored_font_size_sub_milli_3x_2026-12-05
- **Severity:** P4. This needs an authored size with more than three
  decimals that lands on a 26.6 boundary when scaled. The catalog has none.
- **Status:** partially fixed 2026-12-05 (branch
  `work/render-text-residuals-20261205`). 2x and 3x are 0 px on the probe
  page. Two residuals remain open: 182 px at 4x in the `10.666667px` run,
  and 440 px at 1x in the `110%` block child. The 1x residual is
  pre-existing and unchanged by the fix.
- **Observed:** 2026-12-05, Rust seed `4782e31b6ea` (vulkan,cuda), branch
  `work/render-ua-font-3x-20261205`. Chrome for Testing 159.0.8154.6 was run
  with `--force-device-scale-factor=3`.

## Repro

```html
<button style="font-size:13.333333px">Alpha</button>
<div style="font:13.333333px Arial">Alpha</div>
```

At 3x each label is 51 px over tolerance 8. An authored `13.333px` and the
UA control font are both 0 since the UA fix.

## Cause

Chrome parses the length as a float, so 13.333333 x 3 = 40.0f: font-cache
key 4000, 26.6 size 2560. Simple's parsers (`svg_number_milli`,
`parse_font_shorthand_size_milli`) keep three decimals, giving 13333 milli,
then 39.999 px at 3x: key 3999, 26.6 size 2559.

The UA control font was fixed by carrying an exact 40/3
(`Style.font_size_thirds`, `ua_control_font_size_milli_3x_2026-12-05.md`).
Authored lengths need a precision finer than milli, or the f32 size, to
reach the device-scale step without changing any size whose milli value is
exact. The 14.4px-at-4x and 18.72px pins must stay as they are.

The `em` / `%` children of a UA control are a related open case. Chrome
derives them from the float 13.333333, Simple from milli 13333. This is
unmeasured.

## Fix (2026-12-05)

Measured first, Chrome against Chrome at 3x (same page, one size changed):

- `0.9em` of `13.333333px` paints the same cells as `12px` and not as
  `11.999999px`. The em factor is a double: f32(13.33333302 x 0.9) = 12.0.
- `14.6666px` differs from `14.666666px` (39 px), while `14.666666px`,
  `14.666667px` and `14.67px` paint the same cells. f32(14.666666) x 3 is
  an exact f32 tie that rounds to even, 44.0, so Chrome multiplies the f32
  size by the scale in f32. The double model (43.999996) is ruled out.

The change:

- `Style.font_size_thirds` became `Style.font_size_nano`, Chrome's f32 size
  in nano-px. It is set only when no milli value is that float. The UA
  control font is f32(13.333333), which reproduces the old 13333, 26666,
  40000 and 53333.
- `_apply_authored_font_size_nano` covers the authored cases. A px
  `font-size` or a sized `font` is f32(value). An em or % child of a
  float parent is f32(parent x factor), and milli is re-derived from that
  float. `inherit` takes the parent's value.
- `draw_ir_font_device_size_milli` computes floor(f32(size x k) x 1000).
  It feeds the glyph raster (`font-size-milli`) and also the device
  advances (`device-advance-widths`, paint_draw_ir.spl).

Raster alone was not enough. The 110% child (44.0 px) went from 39 to 624
px off while its advances were still measured at 43.998. That moved pen 5
from 112.495 to 112.535, so `a` failed the advance check and every phase
was dropped.

A second cause turned up on the way. An unhinted (k > 1) LCD run whose
last device advance absorbs `_dir_anchor_device_advances` declined all of
its quarter phases. Only the gray lane exempted that advance.
`_lcd_apply_pen_phases` now exempts it when `lcd_hinting` is off.

Results, px over tolerance 8 against Chrome, seed 4782e31b6ea:

| page | base | fix |
|---|---|---|
| probe page (8 runs), 3x | 1804 | 0 |
| probe page, 2x | 1258 | 0 |
| probe page, 4x | 2278 | 182 |
| probe page, 1x | 440 | 440 (pre-existing, the 110% child) |
| UA button "Alpha Bxg" + 13/12 px divs, 3x | 904 | 4 |

The 4x remainder (182) is in the `10.666667px` run. Every leftover in the
em-in-button probes is the button's right border column (frame width, the
button lane).

Catalog 1x and 4x: the Simple PPMs are byte-identical to base on all 8
pages. Pinned by `authored_font_size_float_dsf_chrome159_spec`, which is
4/4 red on base b374ee3bd03.
