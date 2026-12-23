# A transform's origin leaves out the fraction of the box position

**Bug ID:** `css_transform_origin_drops_box_fraction_2026-12-23`
**Status:** open
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_paint_transform.spl` (`_wpt_own_matrix`)
**Reproducible by:** none yet; found by reading, no renderer run

## Description

The matrix of a transformed box is built from its whole-px layout position. At device scale
k > 1 the box itself is painted at its exact device position, so a box that starts at a
fraction of a px is scaled about an origin that is off by that fraction. The painted box is
then off by `(scale - 1) x fraction x k` device px. The error grows with the scale factor.

Page: white body, `position:absolute;left:100.5px;top:60.25px;width:40px;height:20px;scale:3`,
colour `#aa0000`. First and last column and row of solid px:

| Device scale | Chrome 159.0.8154.113 (Windows, headless, no GPU) | Ours, calculated |
|---|---|---|
| 4 | `242..721 161..400` | 4 px off in x, 2 px off in y |
| 2 | `121..360 81..200` | 2 px off in x |

A block in normal flow at the same fractions (`margin-left:260.5px;margin-top:60.25px`) gives
`882..1361 161..400` in Chrome at 4x.

## Next steps

1. Failing test first, with the two 4x boxes above.
2. Add the box's exact position (its line-start error and device top) to the origin at k > 1,
   for painting and hit testing alike.
