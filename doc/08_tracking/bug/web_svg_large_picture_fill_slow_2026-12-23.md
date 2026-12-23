# Large SVG pictures within the limits take seconds to draw

**Bug ID:** `web_svg_large_picture_fill_slow_2026-12-23`
**Status:** open (P3)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/skia/backend/cpu/raster_prims.spl`
**Reproducible by:** logos.svg of the vendored logos crate at 1400x1400
**Shard:** `doc/08_tracking/bug/db/web_svg_large_picture_fill_slow_2026-12-23.sdn`

## Description

Measured with rc.71 and local build aids, one run each, on the CPU:

| Picture | Size | Pixels filled | Time |
|---|---|---|---|
| `src/compiler_rust/vendor/logos/logos.svg` | 512x512 | 1.9 million | 0.47 s |
| the same | 1400x1400 | 14.5 million (86 % of the limit) | 2.4 s |
| 64 rectangles over the whole picture | 512x512 | just under 16.8 million | 4.1 s |
| 8192 line pieces with round joins | 512x512 | few | 2.9 s |

The limit on filled pixels cannot be lowered: the first picture is a normal one and needs 86 % of it at 1400x1400.
A picture is drawn once per size and then kept, so the time is spent on the first frame and after a resize.

## Open

Faster filling: whole spans of one opaque colour without a blend per pixel. Not implemented.
