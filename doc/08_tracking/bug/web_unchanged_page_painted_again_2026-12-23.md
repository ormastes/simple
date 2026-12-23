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

The engine slot keeps what its surface shows (`web_shown_frame.spl`): the conditions and the display list of
that painting. A frame reads the surface again instead of painting when all of this holds:

- the display list is equal by content (no hash, no serial number);
- size, device scale, animation clock, `SIMPLE_WEB_LCD_TEXT` and the effect override are equal;
- nobody took the engine since: taking it, the only way to draw on it, drops the record;
- no animation instance, page scroll, text input overlay, caret or image resource;
- the painting was complete: CPU lane (`software`, `cpu`), no skipped command, no degraded layout;
- the sum of the pixels read equals the sum of the painting. This is only a second line of defence: it does
  not see pixels that changed places.

The receipt then says `frame_repeated`. Draining the document cache (new fonts) drops the record too.

## Evidence

- `web_shown_frame_spec.spl`, native Windows program, 26 cases, all pass. Switching off any one condition makes
  the case for it fail (14 variants).
- Its first run failed: compiled programs compare the elements of a `[struct]` by address
  (`struct_eq_is_pointer_identity_on_native_2026-09-25.md`), so `draw_ir_composition_content_equal` called every
  list that was built again different. It now compares each field; `draw_ir_content_equal_spec.spl` changes 76
  single items in turn, and each is noticed.

## Remaining

- The renderer side is NOT compiled and NOT run: its 462 modules did not fit into 8 GB (stopped
  by the cap after 83). To prove in the next renderer build with
  `web_unchanged_frame_repeat_spec.spl`: a repeated picture equals a full repaint, a changed page is
  painted, and the time of one repeat.
- Pages with image resources are always painted: a caller may redraw an image in place.
- A moving animation clock always paints, also on a page without animations.
- Reading the surface takes about 0.1 s; a caller that keeps the picture itself needs no read.
