# Shadow blurs under 4 px used a different kernel than Chromium software raster

**Bug ID:** `engine2d_small_shadow_blur_kernel_2026-12-22`
**Status:** open (P2); fix on branch work/rel100-theme-rw8-20261222, not landed, not yet compiled or run natively
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl`
**Reproducible by:** test/01_unit/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_layers_spec.spl
**Shard:** `doc/08_tracking/bug/db/engine2d_small_shadow_blur_kernel_2026-12-22.sdn`

## Description

Box shadows with a blur under 4 px (sigma under 2) were blurred with a sampled Gaussian. Chromium's software
raster uses Skia's discrete Gaussian `exp(-v) * I_n(v)` with `v = sigma^2`, cut at the first weight of 0.01 or
less, and does not blur at all when `3 * sigma <= 1`.

The edge profile pinned before for a 3 px blur, `0 2 11 39 94 161 216 244 253`, was not wrong in itself: it is
Chromium's result too, from its GPU raster. The two raster modes of Chromium differ. Software raster
(`--disable-gpu`) is now the reference for the limits in the specs, because it does not depend on the graphics
card. GPU results are reported beside it.

## Fix on the branch

`_e2d_mask_blur_weights` computes the software raster weights without libm, which halts the SimpleOS kernel.
So far only a Python model of the same integer steps has been compared with software raster captures, at 0.5, 1,
1.5, 2, 3 and 3.9 px (levels of 255):

| Shape | Largest difference |
|---|---|
| rounded outer shadow | 1 |
| square inset | 1, except 6 on the outermost pixel ring at 1.5 px |
| inset, 12 px corners, Chromium's own mask as input | 0 at 0.5; 4 at 1 (8 pixels); 3 at 1.5; 2 at 2 (2 pixels); 1 at 3 and 3.9 |

Draw commands carry whole pixels, so 0.5, 1.5 and 3.9 px do not reach the kernel from a page today.

## Tests

`test/01_unit/lib/gc_async_mut/gpu/engine2d/draw_ir_glass_layers_spec.spl`: "matches Chromium's software mask blur below sigma 2",
"blurs a small inset shadow's corner like Chromium", "blurs a small rounded inset shadow's corner like Chromium",
"blurs small shadows without libm, which halts the freestanding kernel".

## Open

- The native run of these tests.
- The cause of the inset differences at 1, 1.5 and 2 px. They are not pinned in a spec.
- Square-cornered outer shadows: `engine2d_square_outer_shadow_profile_2026-12-22`.
