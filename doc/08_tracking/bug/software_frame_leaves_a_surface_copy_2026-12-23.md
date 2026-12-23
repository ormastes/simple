# Every damaged software frame leaves a copy of the surface behind

**Bug ID:** `software_frame_leaves_a_surface_copy_2026-12-23`
**Status:** open (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`
**Reproducible by:** `test/01_unit/lib/gpu/engine2d/backend_software_frame_arrays_spec.spl`
**Shard:** `doc/08_tracking/bug/db/software_frame_leaves_a_surface_copy_2026-12-23.sdn`

## Description

Compiled code copies a whole array at `val/var x = self.field` or `var x = parameter` and never frees the
copy (`native_struct_array_field_read_leaks_copy_2026-11-24`, open). In the software backend this left
behind, per call:

- `read_pixels_damaged`: the whole mirror, 8 bytes per pixel;
- a filled row of 32 pixels or more (`_sw_ensure_fill_memo`): the row;
- `draw_image_scaled`: the source image, a row, the column table;
- `draw_image`: one empty array.

## Fix

Fields are written and passed on in place. What a function makes and holds alone is released. The replaced
row of the fill memo is released as well: the field is its only holder. A source image is still
copied first when it may be the surface itself.

## Evidence

Native Windows programs, rc.71 with the local workaround patches, 1440 x 920, 3 runs each, before / after:

| | before | after |
|---|---|---|
| array bytes left per damaged frame | 10,600,192 | 1,760 |
| time per damaged frame (24 x 24 px changed) | 76 to 83 ms | 0.05 to 0.08 ms |
| array bytes left per scaled image (400 x 300 to 600 x 400) | 982,400 | 0 |
| private memory, 300 frames and 50 images | 3.1 GB | 27 MB |

The after column for memory and time was taken before the last change (the array of `draw_image`); one later
run shows the same frame figures and 0 bytes per image, down from 12,800.
The sums of all pixels of mirror and surface are equal before and after.
`backend_software_frame_arrays_spec.spl`: 2 of 7 cases pass before, 7 of 7 after; the two are the pixel cases.

## Remaining

- The compiler still makes these copies; other places in the engine and the web renderer have the same shape.
