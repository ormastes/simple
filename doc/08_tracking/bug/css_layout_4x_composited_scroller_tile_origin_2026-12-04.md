# css-layout 4x residual: Chrome's composited-scroller layer moves the tile grid

**Status:** RESOLVED 2026-12-04 by the reference capture flag (owner decision),
not by a port. The catalog gate's Chrome CPU capture now passes
`--disable-prefer-compositing-to-lcd-text`, so Chrome keeps the `.scroll` box in
the page's own raster, as Simple does. Measured with seed f43f68c218e on release
286f3f83cd8 (Simple frames byte-identical, px over tolerance 8, old flags ->
flag): css-layout 4x **70 -> 6**; the 6 left are the list discs, a separate gap.
The other seven 4x Chrome frames, all eight 1x frames, the 3840x2160 frames and
both canvas fixtures (page_canvas, two_canvas) are byte-identical with the flag.
The layerization port below stays unneeded unless Chrome's default compositing
becomes the reference again.
**Severity:** Low (was). Parity only: 64 of the 70 px over tolerance on catalog
css-layout at DPR 4. 1x is unaffected.
**Affected:** the Simple web renderer's per-tile edge clipping
(`src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects.spl`, `_E2D_TILE_PITCH`,
`_e2d_path_clip_open`). That code assumes one page-aligned tile grid.
**Found by:** follow-up to PR #14226, which left two clusters open: the
`absolute` badge pill's left cap, and the nested section's top corners.

## Symptom

At `--force-device-scale-factor=4`, Chrome 159 renders the css-layout page
differently from Simple in two places:

- **Pill caps.** The `absolute` pill's left cap differs from its right cap at
  rows 907-910 and 1031-1034, by up to 63 levels.
- **Section corners.** The top corners of the nested inventory section, at
  y 1509-1551 (PR #14226), differ by up to 27 levels.

Measured with seed f43f68c218e on base 2644d65ce36, catalog 4x, tolerance 8:
70 px. The pill accounts for 34 px, the corners for 30 px, and the list discs
for 6 px (a separate gap).

## Root cause (measured)

All 64 px of the pill and corner clusters disappear when Chrome does not
composite the `.scroll` box (`overflow:auto`) at device scale 4. Without that
composited scroller, Chrome matches Simple. For the pill the mechanism below is
measured. For the corners it is presumed to be the same, but no y origin was
measured.

- **The flag removes the clusters.** Capture the page with the catalog gate's
  flags plus `--disable-prefer-compositing-to-lcd-text`. Chrome vs Simple is
  then **6 px** (only the discs). The pill and both corners match.
- **The scroller must be composited.** Each of these makes the pill symmetric
  again (0 px in the pill region):
  - `.scroll{overflow:visible}`;
  - `.scroll{overflow:hidden}` (not user-scrollable, so not composited);
  - removing `.scroll`.
- **A seam cuts the cap.** When the scroller is composited, the pill is
  rastered in a cc layer whose tile grid does not start at the page origin.
  Tiles are 256 px with a 1-texel border, so seams repeat every 254 px. That
  grid's x origin is the left edge of the inventory section's blurred shadow:
  `4 * (section_left_css - 1.5 * blur_css)` device px. A seam that crosses the
  cap's curve near its tangent changes the AAA coverage there. The same
  SkEdgeClipper chop is already ported for page-aligned seams
  (`_e2d_path_clip_open`).
- **The seam rule.** It was fitted on the default, blur 12 / 16 / 18 and
  `margin-left:80px` captures. It then PREDICTED, before capture, the rows
  marked (p) below: margin -14 / -4 / 6 and blur 13-15, 17, 20, 24 and 28-40.
  Seam positions are `origin + 3050` and
  `origin + 3304` (tile 11/12 and tile 12/13). The pill's left cap spans
  x 3074-3139 and its right cap x 3315-3379.

| variant (inventory `.feature-inventory`) | layer origin x | predicted seam(s) in a cap | Chrome pill diff columns (tol 8 vs Simple) |
|---|---|---|---|
| default (`0 6px 18px`, left 45) | 72 | left cap ~3122 | 3112-3137 (34 px) |
| (p) `margin-left:-14px` | 16 | right cap ~3320 only | 3317-3338 only |
| (p) `margin-left:-4px` | 56 | left ~3106 and right ~3360 | 3094-3111 and 3339-3358 |
| (p) `margin-left:6px` | 96 | none (3146, 3400) | none |
| `margin-left:80px` | 392 | none | none |
| (p) blur 13 / 14 / 15 | 100 / 96 / 88-90 | none or at the cap end | none |
| blur 16, 18; (p) 17, 20, 24 | 84 / 76 / 72 / 60 / 36 | left cap | 29 / 27 / 34 / 38 / 60 px |
| (p) blur 28 / 32 / 40 | 12 / <0 / <0 | left of the cap | none |
| blur 12 | 108 | none (~3158, past the cap) | none |
| `inset` shadow | (no outer ink) | none | none |

## Trigger matrix (Chrome 159 only; pill region x 3060-3400, y 890-1050)

| change to css-layout | pill px |
|---|---|
| none | 34 |
| inventory `box-shadow:none` / blur 0 / blur 2 | 0 |
| inventory `will-change:transform` | 0 |
| inventory `height:1000..8000px; overflow:hidden` | 0 |
| outer section `box-shadow:none` | 34 |
| inventory `border-radius:0` | 34 |
| inventory shadow none + a 100x20 div with a blur-18 shadow after `.scroll` | 34 |
| inventory shadow none, blur-18 shadow on `.scroll` itself | 0 |
| inventory shadow none, blur-18 shadow on `.positioned` | 45 |
| inventory content deleted (empty 300 px section kept) | 34 |
| ... and outer `section` changed to a `div` (geometry moves: pill to x ~3159, shadow ink left to -12, so no seam in a cap) | 0 |
| ... outer section kept, styling stripped, geometry held (`border:0;padding:21px;background:none;box-shadow:none;border-radius:0`) | 34 |
| ... and `main` padding 0 (geometry moves: no predicted seam in a cap) | 0 |
| `.scroll` `overflow:visible` / `overflow:hidden` / removed | 0 |
| `--disable-prefer-compositing-to-lcd-text` | 0 |

## Not established: which layer the pill joins, and its bounds

The seam rule fits css-layout, with one unexplained counterexample.
`.feature-inventory{height:1000..8000px; overflow:hidden}` gives 0 px, even
though the shadow and its ink left are unchanged and the rule predicts 34.

What decides **which** layer the pill (and the nested section's border) lands
in, and what bounds that layer, is not established. That is Blink
PaintArtifactCompositor layerization: paint order, overlap testing, and
pending-layer merging.

The css-layout origin rule did not transfer to independent minimal pages. Each
had a composited `overflow:auto` box, a following box with a `0 6px 18px`
shadow, and a pill whose cap the rule predicted a seam would cross:

- **Probe A** (pill AFTER the scroller, shadow left 76 / 86 / 96 CSS px): the
  flag does change both caps, 101 px at tolerance 0, max 8 levels. So a layer
  effect exists, but the predicted cap cut never appeared.
- **Probe B** (pill BEFORE the scroller, css-layout-like boxes, shadow left
  swept 40-106 CSS px in 6 px steps, also with a `position:relative` sibling
  or text after the shadow): byte-identical with and without the flag. That
  shows nothing observable, not that there is no split.

It is unknown whether the part that fails off-page is layer membership or
layer bounds.

No Chromium source is checked out on this host, and WebFetch is blocked, so
the merge rule could not be read. The local Skia checkout at `~/skia-n2/skia`
is from June 2025 (35d5edf), not Chrome 159's Skia. It confirms the edge side:

- `SkEdgeBuilder::buildEdges` sets `canCullToTheRight = !path.isConvex()`;
- `SkEdgeClipper::clipMonoQuad` clamps out-of-clip quads to vertical lines;
- `SkAnalyticEdgeBuilder::combineVertical` merges those vertical lines.

The cc claims are inferred from measurement only: a per-layer tile grid
anchored at the layer bounds, with bounds from the union of chunk ink.

## Hypotheses ruled out

- **The tile grid alone.** The pill crosses page seams x 3302 and y 1016, yet
  Chrome without the composited scroller matches Simple's unclipped walk.
- **The blur mask filter or saveLayer bounds of the shadow draw.** The
  `--disable-prefer-compositing-to-lcd-text` flag and the `.scroll` overflow
  variants leave the shadow draw untouched, yet each removes the effect.
- **Shadow size or section height.** A 100x20 px shadowed div triggers it as
  well as the 300 px section and the full inventory do.

## What a port would need

1. **Layer membership.** Decide, as Blink's PaintArtifactCompositor does,
   which paint chunks share a cc layer around a composited scroller at k >= 2.
   That needs the scroll hit-test / scrolling-contents layer split, overlap
   testing and merging.
2. **Layer bounds.** Compute each layer's bounds as the device-px union of its
   chunks' ink, with box-shadow outset `1.5 * blur`.
3. **Grid origin.** Anchor `_E2D_TILE_PITCH` seams at that origin in every
   tile-clipped draw:
   - stroked rrect borders: done for page seams today;
   - rrect fills: not tile-clipped today;
   - glyphs.

Porting a css-layout-specific offset would overfit, so it was not done.

## Reproduce

```sh
# catalog flags (scripts/check/check-chrome-catalog-pixel-diff.shs; the flag is ON there since 2026-12-04) +/- the flag
chrome --headless=new --disable-gpu --hide-scrollbars --no-sandbox --no-first-run \
  --no-default-browser-check --disable-extensions [--disable-prefer-compositing-to-lcd-text] \
  --force-device-scale-factor=4 --user-data-dir=<fresh> --window-size=900,960 \
  --screenshot=out.png file://.../examples/06_io/ui/web_catalog/css-layout.html
```

Diff against `css-layout.simple.ppm` from the catalog gate, with a
per-channel tolerance of 8. You get 70 px without the flag and 6 px with it.
