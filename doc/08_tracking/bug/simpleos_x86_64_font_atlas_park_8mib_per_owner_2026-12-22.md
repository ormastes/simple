# x86_64 WM: each font owner's atlas park costs a fresh 8 MiB buffer on the never-freeing bump heap

Status: CLOSED (P3) — 2026-12-22: Fixed in `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`

## Resolution

- `_reset_font_atlas` now initializes `atlas_live` lazily (`pixels: []`) instead of eagerly allocating the 1,048,576-slot (8 MiB) buffer before any glyph is inserted.
- `_insert_font_atlas_glyph` allocates the backing array only when a valid glyph is actually packed into the atlas.
- `_switch_font_atlas` respects `SIMPLE_FONT_ATLAS_PARK_MAX` (clamped to `[0, FONT_ATLAS_PARK_MAX]`, default `11`) so bump-heap targets can bound parked atlas count without changing the public default or aliasing live parked/in-flight buffers.

## Verification

- Reproducer: `test/01_unit/lib/common/text_layout/font_atlas_park_heap_repro_spec.spl` (2/2 PASS, interpreter)
- Prevention: `test/01_unit/lib/common/text_layout/font_atlas_park_heap_prevention_spec.spl` (2/2 PASS, interpreter)
