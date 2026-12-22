# x86_64 SimpleOS: runtime functions of the paint path are missing or wrong

- **Status:** OPEN. Fixes for the first table are committed and unproven in the guest.
- **Date:** 2026-12-22
- **Area:** `examples/09_embedded/simple_os/arch/x86_64/boot/`

A runtime function without a definition links to a weak stub in `auto_stubs.c`
that returns 0. Nothing is reported, and the paint path then uses a wrong value.

## Fixed in the source

| function | fault |
|---|---|
| `rt_array_extend_i64` | stub; a `mut` array parameter came back empty |
| `rt_any_sub/mul/div/gt/ge/cast_int` | stubs; arithmetic on erased values gave 0 |
| `rt_any_add` | ignored floats |
| `rt_array_clear` | did not clear a packed byte array |
| `rt_value_int`, `rt_value_as_int` and relatives | lost the top bits or the sign of wide numbers |
| `rt_value_to_string` | an f64 printed as its raw bits: `"{20.75}"` gave `4626533823448875010` |
| `rt_to_int_dynamic`, `rt_native_eq` and others | took a small raw integer that ends in binary 001 for a pointer and read low memory |
| `rt_slice_text_bytes` | native code sends `array.slice(a, b)` here too; every array slice came back broken |
| `rt_collection_remove` | took the array payload at offset 16; `items.remove(i)` returned an address and destroyed the array, so raising a window lost the window list; dicts were ignored |

The slice fault also hid in the material check. The visible part of the material
list is cut with `slice`, so its SHA-256 was that of empty text (`e3b0c442...`)
for every window, and the check accepted it.

129 functions in the desktop kernel both box a float and build text, among them
the gradient, SVG shape and computed style code. The low-memory read stayed
silent in the guest because that memory is mapped there.

Test: `test/01_unit/os/x86_64_boot_runtime_contract_test.shs` runs the production
boot runtime on a Linux host. Each case was red before its fix.

## Still open

- 81 weak stubs remain in the desktop kernel. Reachable from live code: CUDA,
  Vulkan and DirectX probes, `rt_engine2d_*` spans, `rt_enum_new_none`, enum
  metadata, `rt_font_bitmap_xoff/yoff`, file and process functions, and some
  release functions, which only leak.
- Defined, but always nil: `rt_font_load`, `rt_font_glyph_bitmap`,
  `rt_font_width/height/get_pixel/free/advance`, `rt_simd_has_*`,
  `rt_fb_blit32/fill32`, `rt_io_file_*`, `rt_file_hash_sha256`,
  `rt_cstring_to_text`.
- `rt_utf8_validate` always answers true. `rt_string_free` does nothing.
- An interpolated f32 prints as empty text: `rt_raw_f32_to_string` is a stub.
  The desktop kernel does not refer to it.
- `{x:.2f}` on a float prints zeros (`rt_value_format_string`). The desktop
  kernel does not refer to it.
- `baremetal_runtime.h` declares `RuntimeArray` with the elements at offset 16.
  That is a tuple; an x86_64 array has a pointer at offset 24. `primitives.c`
  still reads arrays that way in `array_get`, `array_set`, `sort_values` and one
  byte copy. The desktop kernel does not call them.
- `DECODE_INT` shifts in zeros, so negative numbers decode wrongly wherever it is
  used for a signed value. The arm64 runtime has the same macro.
