# The seed copies a read-only array argument when the callee writes another array

**Bug ID:** `seed_read_only_param_beside_written_array_copied_2026-12-23`
**Status:** open, workaround in place for one function (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs` (`callee_keeps_param`)
**Reproducible by:** `sh scripts/check/check-simpleos-repaint-memory.shs --elf <kernel>` on a kernel built by the seed from d2d41db6cfde7
**Shard:** `doc/08_tracking/bug/db/seed_read_only_param_beside_written_array_copied_2026-12-23.sdn`

## Description

A plain array parameter that the callee only reads is copied at the call when the callee also takes an array that it
writes, and the caller changes the passed array again later. The copy is never released. In the SimpleOS kernel,
which is built by the seed and frees no dead arrays by itself, every such call leaves the whole array behind.

Measured in the desktop kernel run as a host process, at 3840x2160, without the collector: `_e2d_glass_blur_line`
called `rt_array_copy` three times per blurred line, 29,373 copies and 936 MB in one F11 repaint. The desktop stopped
after 10 of 82 steps with a 1700 MB heap, and after 2 with 512 MB and the collector.

## The deciding condition

From reading the source. The copy is made when all of these hold:

1. The parameter is not `mut`. For a `mut` parameter `callee_param` finds no body and no copy is considered.
2. `callee_keeps_param` is true: the callee does not write the parameter, and not both of
   `callee_other_args_scalar_read_only` and `param_only_scalar_reads` hold. The first of these is false as soon as
   another array argument is `mut` or written, so a callee that reads `src` and writes `dst` counts as one that may
   keep `src`.
3. `needs_copy` finds that the caller changes the passed array after the call, enclosing loops included.

Condition 2 is meant for a callee that stores the parameter. It cannot tell that case from one that only reads it.

## Example

```simple
fn copies(src: [i64], mut dst: [i64]):       # src is copied
    dst[0] = src[0]

fn shares(mut src: [i64], mut dst: [i64]):   # no copy
    dst[0] = src[0]

fn caller(mut a: [i64], mut b: [i64]):
    copies(a, b)
    a[0] = 1                                 # without this line there is no copy
```

This example has not run by itself yet. What was measured is the real function: `_e2d_lane3_box(src, .., mut dst, ..)`
with a plain `src` gives three copies in its caller, with `mut src` none.

## Workaround

`_e2d_lane3_box` in `src/lib/gc_async_mut/gpu/engine2d/helpers/blur_kernel.spl` takes `mut src` and only reads it. With
it F11 at 3840x2160 draws all 82 pictures with a 512 MB heap, peak 296 MB. Every picture that the old code could draw
is equal: 10 of F11 and 82 of the theme switch. Every SimpleOS image needs this change before a boot.

`scripts/check/check-simpleos-repaint-memory.shs` finds the fault in a kernel (`--elf`) and in the log of an F11 run
(`--log`: 1,092 MB between two frames before, 156 MB after, limit 256 MB). No gate calls it.

## Other places

Bytes left by copies in one step at 3840x2160, before the workaround:

| Function | first desktop picture | F11 | F11 back |
|---|---|---|---|
| `_e2d_glass_blur_line` | 70.1 MB | 935.7 MB | - |
| `_e2d_inset_strip` | 15.2 MB | 15.4 MB | 5.1 MB |
| `_engine2d_draw_ir_render_box` | 5.3 MB | 1.9 MB | 3.6 MB |
| `_glass_paint_plane` | 5.4 MB | 0.9 MB | - |
| `_simple_web_content_frame_cached_impl` | 2.3 MB | - | 0.7 MB |
| `StaticPixelCache.retain_result_for_html` | 2.3 MB | - | 0.7 MB |

These are all copies in those functions; whether each comes from this condition was not checked. 706 functions of the
kernel contain a call of `rt_array_copy`.

## Open

The compiler is unchanged. The pure-Simple compiler was read, not measured: it copies at other places.
