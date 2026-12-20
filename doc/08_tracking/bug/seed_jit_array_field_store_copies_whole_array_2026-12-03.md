# Seed JIT copies a whole array on a field store from a parameter or local (2026-12-03)

- **Status:** open (compiler). Worked around at the two hot sites below.
- **Binary:** `bin/local/simple`, seed rev `0ddecf0d828a`, sha256
  `ea197a5440096eb5...`, cranelift JIT (`SIMPLE_JIT_SPEC_ENTRY=1`).
- **Found by:** lane `gui-host-mem-growth`, while bisecting
  `gui_content_engine_recreate_array_capacity_growth_2026-12-03.md`.

## What happens

Under the seed JIT these statements allocate a full copy of a `[u32]` of
1,048,576 elements (8,192 KB of `heap_array_capacity_bytes`). The replaced
field value is never freed, so each copy is kept for the life of the process.

| statement (inside a `me` method) | copy |
|---|---|
| `self.parked = a` (`a` a `[u32]` parameter) | 8,192 KB |
| `self.parked = b.atlas_pixels` (`b` a struct parameter) | 8,192 KB |
| `val px = b.atlas_pixels; self.held = Holder(pixels: px)` | 8,192 KB |
| `self.held = Holder(pixels: a)` | 0 |
| `self.held = Holder(pixels: b.atlas_pixels)` | 0 |
| `consume(self.held.pixels)`, `val px = self.held.pixels; consume(px)` | 0 |

The probes were 20-line `@jit_spec_entry` specs; the numbers are the capacity
delta around the one statement.

In product code the same shape copied the 1024x1024 glyph atlas twice for
every text run that inserted a glyph on a fresh Vulkan engine:
`self.font_atlas_deferred_pixels = batch.atlas_pixels`
(`backend_vulkan_font.spl`), and the drain's
`val pixels = self.font_atlas_deferred_pixels` followed by a reset of the
field (`backend_vulkan_helpers.spl`). Both now go through the holder class
`VulkanFontAtlasUploadPixels`.

## Expected

A field store of an array the caller still holds shares it (the language's
compiled lanes treat arrays as shared heap objects), or, if a copy is
required, the replaced value is released. Neither a holder constructor nor a
direct call argument copies, so the three copying forms are inconsistent
with the rest of the lane.

## Related, same lane

`step "text":` written as a block (instead of `step("text")`) in a spec
compiled and passed with its body never run: the first draft of
`test/05_perf/memory/gui_content_host_churn_memory_spec.spl` reported
`2 passed` with no output from either example. A silently skipped body
should be a compile error.
