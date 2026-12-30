# SimpleOS desktop: every repaint uses memory that never comes back

- Status: OPEN
- Found: 2026-12-22
- Severity: a long session runs out of memory and the desktop stops.

The kernel frees an object only where the code releases it explicitly. Each
repaint creates objects that nobody releases, so the free heap shrinks with every
repaint until an allocation fails. A larger heap delays this; it does not fix it.

## Measured

The desktop kernel was run as a host process at 3840x2160 in the fluid light
theme, with all windows present. After start-up and two F11 changes, a window
was moved until the heap was exhausted. This says nothing about the boot loader.

| Heap | Free at the start | Repaints until the allocation failed |
|---|---|---|
| 768 MB | 737 MB | 200 |
| 1 GB | 993 MB | 285 |

- One window-move repaint loses about 3.1 MB, the same amount every time.
- The first repaints after a theme change or F11 cost 80 to 137 MB once.
- With 512 MB, about 100 repaints are expected (calculated, not run).
- Neither run reached the 300 repaints it was meant to do.

## What one window-move repaint allocates and never frees

3,155,760 bytes in 28,158 blocks, from 4,823 different call chains. The list
names the function that allocated, largest first. No single source dominates, so
releasing them one by one is not a repair.

| Bytes | Blocks | Allocated in |
|---|---|---|
| 303,792 | 3,094 | a nested struct copied with the scene composition, mostly in `Engine2dWmFrameExecutor.render` (`spl_copy_container_ty_5787`) |
| 178,144 | 1,583 | `draw_ir_command_has_unsupported_v4_state` |
| 142,304 | 1,026 | `font_render_config_identity` |
| 128,000 | 800 | `_glass_gradient_tint` |
| 126,048 | 1,241 | `_engine2d_draw_ir_nth_int` |
| 97,008 | 891 | `_engine2d_draw_ir_command_samples_parent` |
| 84,384 | 1,296 | `font_render_config_normalize` |
| 83,696 | 694 | `_engine2d_draw_ir_render_box` |
| 78,224 | 457 | `draw_ir_empty_glyph_run_payload` |
| 75,744 | 154 | `draw_glyph_quad_memo` |

These ten are 42 % of the loss, the first 34 functions 74 %.

## Repair

Stopgap: a collector that frees unreachable blocks between two events, off by
default (`SIMPLEOS_HEAP_COLLECT`). Design:
`doc/05_design/simpleos_repaint_memory_region.md`.

First version, desktop kernel as a host process, not booted:

- Pattern mode with a collection after every event: 300 drags, 20 theme switches and
  20 F11 pairs, each at 1440x900 and 3840x2160, give the same pictures as without the
  collector. F11 at 3840x2160 ran with a heap of 1,700 MB, the others with 512 MB.
- Mode 1 with 512 MB: the pictures are equal, 300 drags stay below 372 MB. One
  collection takes 535 to 715 ms, mostly for freeing.
- Mode 1 with 512 MB fails at the third F11 at 3840x2160: 256 MB are free, the largest
  piece has 61.7 MB, the request is 62.0 MB.

The second version frees in portions and also starts when the free memory is in pieces
too small for a screen. It passes the self-check and has not run in the kernel yet.

Proper repair: the compiler releases texts, structs and arrays by ownership. The
record stays open until then.
