# Window manager chrome from the theme snapshot

Status: design, 2026-12-23. Nothing here is built or run yet.

## Problem

`_shared_wm_is_carbon_studio` (`src/lib/common/ui/window_scene.spl`) sends every
theme whose family or id says "liquid" into a fixed studio layout: radius 6,
title 28 px, square buttons, banded wallpaper, hard shadow. The other themes use
the snapshot's radius and border, but fixed titles, buttons, bar and wallpaper.
So the theme's own chrome is never shown.

## Rule

`ThemeRenderSnapshot` gets one top-level block `chrome: ThemeDesktopChrome` with
defaults (`present: false`). The theme compiler fills it; the scene code reads it.

- `present: true` selects the one theme-driven layout, at every scale. No code
  asks for a theme or family name.
- `present: false` keeps today's commands byte for byte (fluid, aqua, aetheric).
  The compiler sets `present` only when the theme package asks for it by its own
  token, because the adapter CSS defines many of the variables for every theme.
- The block is outside `material`, so `material_sha256` and the content
  provenance check do not change.
- Values are typed. No scene or kernel code parses CSS.
- Geometry and hit tests use the same functions, fed by the same block. That
  includes text widths and hit areas in the bar and the dock. A button's hit area
  is at least 24 px in each direction.
- The wire format carries the block in a versioned part: an old reader ignores
  it, a new reader without it gets `present: false`. A round trip is tested.
- `verify_snapshots.js` checks every field of the block against the composed CSS.

## Elements

"Today" is the liquid (studio) path. Values: liquid light / glass light.

| Element | Theme value | Today's code | New code | Damage area | Cost |
|---|---|---|---|---|---|
| Wallpaper | 4 radial + 1 linear / 2 radial + 1 linear layers, plus the lower veil | 96 bands of 3 colours | one image painted from the typed layers with the engine's gradient evaluators (`wm_theme_images.spl`), named by URI in the scene, over a plain fill | screen on theme or size change, else only the damage | one w x h buffer, kept and overwritten; painted in strips of 32 rows. Time to be measured |
| Window shape | radius 26 / 12, 1 px rim, strong rim when focused | 6, palette border | body box from `chrome.window_*` | window rect, as today | same command count |
| Window fill | tint 0.58 / 0.72; solid shell `#edf3fb` / `#e8eaf0` | palette | solid shell first; tint with the blur step | window rect | none / see blur |
| Title | 40 / 36 px, 14 px weight 700, no fill of its own, separator none / 1 px | 28 px, 12 px, filled | `_shared_wm_titlebar_height` reads the block; all fixed 28s in the path go through it | window rect; content rect gets 12 / 8 px smaller | none |
| Buttons | three 34x24 pills, gap 6 / one capsule of three 32x24, gap 0 | 20x15, radius 3 | `_shared_wm_csd_button_rect` from the block, group box when the theme has one | window rect | 1 more box for glass |
| Content well | margin 6, radius 20, well colour / margin 0, lower radius 11 | full width, square | content rect and clip from the block | content rect | rounded clip of the content image, to be measured |
| Top bar | 12 px side margin, 8 px from the top, 40 / 36 px, radius 999 / 12 | full-width lane | floating bar box | bar and its shadow | 2 to 3 boxes instead of 3 |
| Dock | centred, 16 / 12 px from the bottom, item 44 px, radius 999 / 16, dot 4 px | 40 px dock with slots | dock box and slots from the block, icon and label | dock and its shadow | text per item |
| Shadow | focused: ring, 0/4/8, 0/20/48; idle: ring, 0/2/4, 0/10/24 | hard offset copy, 4/5 px | own batch directly below the window, engine's typed blurred layers | window rect grown by blur, spread and offset per side | about 1.8 x the area at 460x300 (estimate) |
| Blur | 28 px, 180 % / 44 px, 125 % | none; elsewhere limit 32 or 4 by family name | limit from the block, not the name | window rect; anything below that moves | to be measured; else solid shell |

## Shadow layer

- Batch id `shadow-<window>`, z between the window below and its own window. The
  window batch keeps its origin, its bounds and its occlusion proof.
- Its rect is the union of the layer rects: per side
  `blur + spread +/- offset`, clipped to the screen. Damage uses the same
  function, so a move repaints the old and the new shadow rect.
- An occluded window may still show its shadow, so shadow and window are tested
  separately.
- Preferred: nine parts. Far enough from a corner the shadow only changes across
  the edge, so one small image per (radius, layer list, scale) gives four corners
  and four one-pixel edge strips for every window size. A window smaller than two
  corners is drawn directly. The largest difference per channel to a directly
  drawn shadow and to Chromium decides whether it is exact enough.
- SimpleOS hardly frees memory, so eviction would still grow the heap. The images
  live in a fixed pool of buffers that are overwritten in place. The rehearsal
  must show a flat heap over many sizes and theme changes.

## Blur and its replacement

If the measured time or memory is too high, the shell stays opaque and the report
says so. The first replacement is the theme's solid shell. A second one can keep
the colour of the desktop: the wallpaper layers at the window's position under
the tint. It ignores windows below, and is only used if its cost is small.

## Order and tests

Wallpaper; shape, title, buttons, bar and dock; shadow; blur. One commit each,
with a spec that fails first. Every step also checks:

1. The full command stream of all fluid, aqua and aetheric themes is unchanged,
   also with snapshots regenerated by the extended compiler.
2. A click in the middle of each drawn button hits that button.
3. The content rect of the scene, the executor and the pointer route agree.
4. A rehearsal frame at 1440x900 beside the Electron scene at 100 %.

## Not covered

Glint, caustic and sheen are gradient boxes and can follow with the wallpaper's
mechanism. The scale of the whole desktop is a separate design.

## Notes from the implementation

- The wallpaper is an image, not gradient boxes in the scene. Damage culling
  skips plain rectangles and images only, so a styled gradient box would be
  evaluated in full on every repaint.
- `present` is true when the package's own `base.css` declares
  `--ui-solid-shell`. That holds for the four liquid and glass packages only.
  A token of its own (for example `--ui-desktop-chrome: snapshot`) should
  replace this when the CSS packages may change again.
