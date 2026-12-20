# JIT: a take-off of an array through a nested field place copies the whole array (2026-12-01)

**Status:** open in the seed; worked around at one site. **Severity:** P2
(perf and memory; no wrong values).

## Symptom

Seed `/home/yoon/dev/simple/bin/local/simple` sha256 `db800f2d82523104`,
JIT (`SIMPLE_EXECUTION_MODE=jit simple run`). A 1,048,576-element `[u32]`
held by a class `Holder` that is a field of another class `R`.
`heap_array_capacity_bytes()` growth over 10 or 20 calls:

| shape, inside a method of `R` | growth |
|---|---|
| `var a = self.live.pixels; self.live.pixels = []; a.write_span(..); self.live.pixels = a` (20 calls) | 335,549,440 B (about 16.8 MB per call) |
| the same take-off on `self.pixels` inside a `Holder` method, called as `self.live.write(..)` (10 calls) | 2,560 B |
| the same take-off on a direct field `self.atlas_pixels` of the receiver (10 calls) | 2,560 B |
| `self.pixels.write_span(..)` in place inside a `Holder` method (10 calls) | 1,280 B |
| class-reference field store `self.live = park.holder` (40 calls) | 11,520 B |
| `Batch(pixels: self.live.pixels, ..)` struct literal (20 calls) | 0 B |

The interpreter shows 0 B for every row.

## Cause (not located)

`src/compiler_rust/compiler/src/mir/lower/array_move.rs` admits a hand-over
for `Let { value: FieldAccess { Local(s), .. } }` and for `obj.f = Local(o)`.
A two-level place `self.live.pixels` matches neither shape, so the `Let`
copies and the store copies again.

## Workaround

`FontAtlasPixels.write_glyph_rows`
(`src/lib/nogc_sync_mut/text_layout/font_renderer.spl`) does the take-off on
`self.pixels` inside the holder. See
`doc/08_tracking/bug/font_atlas_restore_copies_atlas_per_face_switch_2026-12-01.md`.

## Fix direction

Extend the move pass to nested field places whose root is a unique `me`
receiver (a hand-over for the `Let` and for the store back), or reject the
pattern with a diagnostic that names the copy.
