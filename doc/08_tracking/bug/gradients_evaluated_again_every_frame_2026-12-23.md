# Unchanged gradient layers are evaluated again in every frame

**Bug ID:** `gradients_evaluated_again_every_frame_2026-12-23`
**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`
**Reproducible by:** `test/01_unit/lib/gc_async_mut/gpu/engine2d/gradient_layer_list_spec.spl`, `test/01_unit/lib/gc_async_mut/gpu/engine2d/gradient_image_cache_spec.spl`
**Shard:** `doc/08_tracking/bug/db/gradients_evaluated_again_every_frame_2026-12-23.sdn`

## Description

Every frame evaluates every CSS gradient layer pixel by pixel, also when the page did not change. Under a
rounded clip `_engine2d_draw_ir_gradient_layer_into` also took its target as `var out = buf`: the
pure-Simple native compiler (1.0.0-rc.71) copies the whole image for that, once per tile.

## Measured before the change

Windows, rc.71 with IR repair, CPU lane, 1440 x 920, second frame of an unchanged page, sampling profiler,
three runs: gradients take 59 % (th_liquid_light_shell), 39 % (th_glass_dark_shell) and 56 %
(th_liquid_light_controls) of the frame.

## Fix

- `gradient_image_cache` keeps evaluated layer images by their inputs, up to a pixel limit; dropped images
  are released.
- `gradient_layer_list` builds the finished image of a rounded layer list, writes tiles in place and keeps
  the result.
- `gradient_pixels_round_clip` and `gradient_layer_stack_over` write into their argument.

## Evidence

Windows, rc.71 with IR repair, CPU lane, 1440 x 920, three runs per page, middle value in seconds. Both
columns contain the font atlas fix (`native_font_atlas_copied_per_glyph_2026-12-23`).

| page | first frame before / after | second frame before / after |
|---|---|---|
| th_liquid_light_shell | 7.26 / 6.65 | 4.48 / 2.40 |
| th_glass_dark_shell | 5.13 / 5.06 | 2.52 / 1.85 |
| th_liquid_light_controls | 7.95 / 7.33 | 4.84 / 2.68 |

The picture hash is the same before and after, in both frames, on all three pages.

How it was measured: the renderer of commit 5b57c59edfa4e was linked again. `gradient_layer_list` and
`gradient_tiles` are objects compiled from this source, `gradient_image_cache` was compiled from its
generated IR with the final limit. The three calls in `engine.spl` and `draw_ir_adv.spl` were put into the
IR of those modules by hand. These two files have NOT been compiled from source yet.

Limit: 8,388,608 pixels, 64 MB natively. With 4,194,304 the two liquid pages drop each image before its
next use and gain only 6 %; 16 and 32 million pixels gain nothing more. Peak memory of the pages did not
grow. A target with a small heap calls `gradient_image_cache_limit_set`.

In the "before" column the atlas fix is the object compiled from source, in the "after" column its IR-edited
twin; both gave the same times and pictures before. The effects of keeping images and of dropping the tile
copy were not separated.

Native specs: 13 of 13 cases pass. Linked with the old `gradient_tiles` object, the case "stacks a layer and
clips the corners in the array it is given" fails (864,000 bytes in ten calls each, one image per call; now 0)
and the other 12 pass. The kept images are new code, so they have no failing run against the old code; their
first version did fail the release case, because `val gone = self.entries[i].pixels` is a copy natively.
Interpreter and seed: not run.

Releasing a dropped image is safe as long as no backend keeps the array after `draw_image_blend`. Read in the
source: the software backend only reads it, and Vulkan's upload memo keeps its own copy and compares contents.
Other device backends were not examined.

## Remaining

- An unchanged page is still painted in full; kept images only save the evaluation, not the blending.
- `radial_gradient_pixels` and `linear_gradient_pixels` never release their stop and axis tables natively,
  about 18.6 KB per call.
