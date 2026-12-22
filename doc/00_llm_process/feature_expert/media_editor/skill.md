# Media editor — feature expert

The product is [`ormastes/simple-media-editor`](https://github.com/ormastes/simple-media-editor).
This repository owns the reusable libraries under it.

| Need | Owner |
|---|---|
| Layers, masks, groups | `src/lib/common/drawing/document.spl` |
| Pixel words and codec conversion | `src/lib/common/drawing/pixel.spl` |
| Blending and flattening | `src/lib/common/drawing/composite.spl` |
| Strokes, patches, undo | `src/lib/common/drawing/raster_edit.spl` |
| Interactive tool state | `src/lib/nogc_sync_mut/drawing/tool_app.spl` |
| Clip edits, timecode | `src/lib/common/media/timeline.spl`, `timecode.spl` |

## Rules that are easy to break

- A layer pixel is an RGBA word. PNG, JPEG and Engine2D take ARGB `u32`. Convert with
  `pixel.spl`; a buffer passed straight through swaps channels without an error.
- Prepare a stroke, then apply its patch. `raster_apply_patch` compares the "before" words, so
  a patch prepared on an older document returns `StalePatch`.
- Overlapping dabs keep the largest coverage. Do not composite each dab by itself.
- `flatten_document` refuses a group whose layers are not contiguous.
- Specs run in the interpreter, so keep fixtures at 64x64 or less. Check large canvases with
  `simple run`, which uses the JIT.

## Specs

`test/01_unit/lib/common/drawing/raster_*_spec.spl` and `tool_app_stroke_spec.spl`.
Gap history: `doc/08_tracking/bug/layered_raster_editing_gaps_2026-12-09.md`.

## Compiled code differs from the interpreter

Run every spec twice: `simple test SPEC`, and `SIMPLE_JIT_SPEC_ENTRY=1 simple run SPEC`.

- `xs.push(y)` used as an expression changes `xs` when compiled. Write `xs + [y]`.
- `Result ?? default` gives a pointer when compiled. Use `match`.
- The native compiler refuses `E.V(before: a, after: b)`; construct such variants by position.
- Native builds truncate some fractions (`native_int_field_to_f64_truncates_fractions_2026-12-23`).
  The editor refuses to run in such a build. Compare native output with the JIT before trusting it.
