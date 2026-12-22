# Outer shadows of square-cornered boxes differ from Chromium by up to 21 levels

**Bug ID:** `engine2d_square_outer_shadow_profile_2026-12-22`
**Status:** open (P2), follow-up RW-16
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl`
**Reproducible by:** html box-shadow of 2 px blur on a box without border-radius
**Shard:** `doc/08_tracking/bug/db/engine2d_square_outer_shadow_profile_2026-12-22.sdn`

## Description

For the outer shadow of a box without rounded corners, Chromium's software raster does not blur a mask. Skia uses
an analytic edge profile (a polynomial integral). Engine2D uses the mask blur for every shape.
Largest difference on a straight edge, in levels of 255, Python models:

| Blur | Difference |
|---|---|
| 1 px | 18 |
| 2 px | 21 |
| 3 px | 8 |
| 24 px | at most 6 |

Rounded outer shadows and inset shadows are not affected.

A Python model of the analytic profile matched every pixel of the captures of a 90x60 box from 0.5 to 8 px.

## Where it occurs

A look at the status bar, task bar and tab bar rules of the themes found one candidate: `#wm-taskbar`, with a
28 px shadow and no radius found. Other rules were not searched, and the computed radius is not confirmed.

## Open

Implement the profile for square outer shadows, with a native spec against software raster captures. No spec
covers this difference yet.
