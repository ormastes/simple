# An unchanged web page is painted again in every frame

**Bug ID:** `web_unchanged_page_painted_again_2026-12-23`
**Status:** open (P1)
**Created:** 2026-12-23
**Updated:** 2026-12-23
**File:** `src/lib/gc_async_mut/gpu/browser_engine/simple_web_layout_engine2d_fast.spl`
**Reproducible by:** `test/01_unit/lib/gc_async_mut/gpu/browser_engine/web_unchanged_frame_repeat_spec.spl`
**Shard:** `doc/08_tracking/bug/db/web_unchanged_page_painted_again_2026-12-23.sdn`

## Description

The composed document of an unchanged page is reused, but every frame paints it in full. At 1440 x 920 on the
CPU lane that is 1.85 to 2.68 s for the second frame, although the parked engine still shows the picture.

## Fix

The engine slot keeps what its surface shows: the display list and the receipt of that painting. A frame reads
the surface again instead of painting when all of this holds:

- the CPU lane (`software`, `cpu`), a complete frame, no skipped command, no degraded layout;
- the display list is equal by content (no hash, no serial number), and so are size, device scale, animation
  clock, `SIMPLE_WEB_LCD_TEXT` and the effect override;
- nobody took the engine since: taking it, the only way to draw on it, drops the record;
- no animation instance, page scroll, text input overlay or image resource;
- the sum of the pixels read equals the sum of the painting.

The receipt then says `frame_repeated`. Draining the document cache (new fonts) drops the record too.

## Remaining

- NOT compiled and NOT run yet: neither the change nor its spec.
- Pages with image resources are always painted: a caller may redraw an image in place.
- A moving animation clock always paints, also on a page without animations.
- Reading the surface takes about 0.1 s; a caller that keeps the picture itself needs no read.
