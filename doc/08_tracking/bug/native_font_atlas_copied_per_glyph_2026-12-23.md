# Native code copies the whole font atlas for every glyph it adds

**Bug ID:** `native_font_atlas_copied_per_glyph_2026-12-23`
**Status:** FIXED (P1, verified 2026-12-27 wave1a-vp-verify)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/nogc_sync_mut/text_layout/font_types.spl`
**Reproducible by:** `test/01_unit/lib/nogc_sync_mut/text_layout/font_atlas_glyph_rows_in_place_spec.spl`
**Shard:** `doc/08_tracking/bug/db/native_font_atlas_copied_per_glyph_2026-12-23.sdn`

## Description

`FontAtlasPixels.write_glyph_rows` took the atlas off its field, wrote the glyph's rows and put it back:

```
var atlas = self.pixels
self.pixels = []
...
atlas.write_span(...)
self.pixels = atlas
```

The seed moves the array in this form. The pure-Simple native compiler (1.0.0-rc.71) lowers
`var atlas = self.pixels` to a loop that reads and pushes every element: 1,048,576 elements, 8 MB, per
glyph. The copies are not released.

## Measured

Windows, rc.71 with IR repair, CPU lane, 1440 x 920, one document per row, sampling profiler, three runs.
Share of `write_glyph_rows` in the first frame:

| page | first frame | in the copy |
|---|---|---|
| th_liquid_light_shell | 18.3 s | 59 % |
| th_glass_dark_shell | 17.2 s | 67 % |
| th_liquid_light_controls | 17.9 s | 54 % |

## Fix

Compiled lanes write each row into `self.pixels` in place; the interpreter keeps the take-off, because
there a span written through the field copies the array
(`interpreter_field_array_write_span_copies_whole_array_2026-11-23`). `SoftwareBackend.sw_buf_write_span`
has used the same split since 2026-11-23.

- Native spec with the fix: 3 of 3 cases pass, ten glyphs grow the array heap by 1,600 bytes.
- The same program with only this module's object replaced by the unfixed one: the memory case fails with
  83,887,680 bytes, ten atlas copies; the two pixel cases pass, so the atlas bytes were right before too.
- The renderer relinked with only this module's object replaced (the new object has one more undefined
  symbol, `heap_arrays_owned_by_value`). Both frames of all three pages keep their picture hash. Seconds,
  middle of three runs, CPU lane:

| page | first frame before | after | second frame before | after |
|---|---|---|---|---|
| th_liquid_light_shell | 17.8 | 7.2 | 4.5 | 4.4 |
| th_glass_dark_shell | 16.2 | 5.1 | 2.5 | 2.5 |
| th_liquid_light_controls | 17.2 | 7.8 | 4.9 | 4.6 |

- Peak memory of the process: 1.8 to 2.0 GB before, 0.4 to 0.9 GB after.

## Other lanes

- Seed JIT: `jit_nested_field_place_array_takeoff_copies_2026-12-01` lists both forms at no copy
  (2,560 B and 1,280 B over 10 calls), so the change costs nothing there. Not measured again here, and
  not measured for the seed's ahead-of-time kernel build.
- riscv64 freestanding: `heap_arrays_owned_by_value()` calls `rt_is_interpreter_runtime`, which traps in
  `baremetal_runtime_core.inc.c`. `SoftwareBackend` calls it for every fill already, so a desktop that
  draws rectangles there meets the trap before the first glyph.

## Remaining

The compiler should move an array out of a field that the next statement overwrites, as the seed does.
Until then every `var x = self.array_field` followed by `self.array_field = []` copies natively.
