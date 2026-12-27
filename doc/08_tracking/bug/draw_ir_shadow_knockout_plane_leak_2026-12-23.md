# Each repaint of a shadowed translucent box loses one box of pixels

Status: FIXED (P2, verified 2026-12-27 wave1a-vp-verify)

- **Date:** 2026-12-23
- **Area:** `src/lib/gc_async_mut/gpu/engine2d/draw_ir_box_effects.spl`,
  `engine2d_draw_ir_shadow_knockout_pixels`, and its caller in `draw_ir_adv.spl`

## Symptom

A window with a translucent background and an outer shadow makes the process
grow with every repaint.

## Cause

The shadow under a translucent box must not show through the box, so the pixels
from before the shadow are put back inside the box. The function did this in
`var out = post`. In compiled code a new local name bound to an array parameter
is a copy of the array. The caller released the plane from before the shadow and
the copy, but never `post`, the plane read back after the shadow.

## Fix

The cut-out is now in `engine2d/helpers/shadow_knockout.spl`. It takes `mut
post`, writes into it and returns it: one plane, which the caller releases once.
The helper does not import Engine2D, so a small program can test it.

## Evidence

- `test/01_unit/lib/gc_async_mut/gpu/engine2d/helpers/shadow_knockout_spec.spl`
  compares each pixel with the definition, in the plane that was given: 35 box
  positions and shapes. It fails on the code before the fix.
- Peak private memory of a program that repeats the painter's steps (two region
  planes, cut-out, two releases) for a 984x680 box, native, llvm,
  x86_64-pc-windows-gnu:

| | before | after |
|---|---|---|
| 20 repaints | 113.7 MiB | 11.4 MiB |
| 120 repaints | 625.2 MiB | 11.4 MiB |
| time per repaint, other builds running | 45 to 47 ms | 6.1 to 6.6 ms |

The numbers are the same when the program goes through a copy of the painter's
wrapper function. The painter itself was not measured.

## Open

- `draw_ir_shadow_knockout_spec.spl` paints a box through the whole painter. It
  needs a full renderer build and was not run. The same build should measure the
  painter itself: private memory after 120 repaints.
- The same painter also calls the cut-out for `backdrop-filter`. There `under`
  and the filtered planes are not released after the call.
- `var out = PARAMETER` is also in `css_opacity_group_composite_into`,
  `_engine2d_draw_ir_pixels_alpha_zero`, `gradient_tiles.spl` and
  `backend_emu_adv.spl`. It was not checked whether they lose a plane too.
