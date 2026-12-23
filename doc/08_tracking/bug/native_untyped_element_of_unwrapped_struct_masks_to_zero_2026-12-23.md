# Native: shift and mask of an untyped array element from an unwrapped struct give 0

**Bug ID:** `native_untyped_element_of_unwrapped_struct_masks_to_zero_2026-12-23`
**Status:** open (P2)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `test/01_unit/lib/skia/svg_render_spec.spl`
**Reproducible by:** val img = r.unwrap() then val got = img.pixels[i] then (got >> 24u32) & 255u32 with [u32] pixels and compiler rc.71
**Shard:** `doc/08_tracking/bug/db/native_untyped_element_of_unwrapped_struct_masks_to_zero_2026-12-23.sdn`

## Description

Built natively with the installed compiler rc.71 (Windows, LLVM). `r` is a `Result<SvgImage, text>`, `SvgImage.pixels`
is `[u32]`, and the element is 4281558681 (0xFF336699):

| Code | Result | Right |
|---|---|---|
| `val got = img.pixels[i]`, printed | 4281558681 | yes |
| `((got >> 24u32) & 255u32).to_i64()` | 0 | no, 255 |
| `(got & 255u32).to_i64()` | 0 | no, 153 |
| `(got >> 16u32).to_i64()` | 0 | no, 65331 |
| the same with `val got: u32 = img.pixels[i]` | 255 | yes |
| the same with `val img: SvgImage = r.unwrap()` | 255 | yes |
| the same through `val list: [u32] = img.pixels` | 255 | yes |

No error and no warning: the program computes with 0.

## Effect

`svg_render_spec` was red natively in its nine comparisons with the CoreSVG pictures although the pictures were right:
its own pixels were read as 0, and the reported mean equalled the mean alpha of the reference picture. The spec now
declares the type. Any other code of this shape gives wrong numbers silently.

## Open

Cause in the compiler: not looked for. Not checked with a newer compiler than rc.71, on Linux, or for other element
types. A text scan of 525 files (Skia, engine2d, browser_engine, theme reader, image codecs)
found no other place with `unwrap()`. Two places take the struct from a `match` or `?`
payload instead (skia/backend/vulkan/backend.spl:163, variety_web_quality_suite.spl:1885);
whether that form is affected was not tested.
