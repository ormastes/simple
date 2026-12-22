# 14 of 22 embedded SPIR-V tables are not checked against their shader source

**Bug ID:** `spirv_tables_without_glsl_source_check_2026-12-22`
**Status:** open (P2)
**Created:** 2026-12-22
**Updated:** 2026-12-22
**File:** `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_spirv.spl` and others below
**Shard:** `doc/08_tracking/bug/db/spirv_tables_without_glsl_source_check_2026-12-22.sdn`

## Description

Eight tables are compiled again from GLSL and compared (`check-*-spirv-pinned.shs`): blit, blur_rect,
css_group_restore, font_atlas_composite, glass_material, gradient_layer, rect_batch, shadow_rect.
No check compares these fourteen with a shader source:

- backend_vulkan_spirv.spl: noop_storage, clear, rect_filled, resident_scene_consume
- backend_vulkan_spirv_raster_blobs.spl: rect_outline, circle_filled, circle_outline, line, rounded_rect,
  triangle_filled, gradient_rect
- own files: affine_coverage_rect, glyph_outline_coverage, rounded_rect

A shader edit without a new table, or a table from other source, would go unnoticed there.

## What the unit specs do cover

`vulkan_spirv_module_structure_spec.spl` checks that a module is well formed (magic number, version,
instruction lengths, one compute entry), not what it computes. It does not include glyph_outline_coverage or
the rounded_rect in its own file. `spirv_blob_bare_hex_words_spec.spl` only checks how the bytes are written.

## Partly closed

`check-spirv-table-bytes.shs` records the byte count and hash of all 22 tables, so a silent change is refused.
It does not show that the bytes belong to the GLSL.
It runs by hand only and is not a push gate:

    sh scripts/check/check-spirv-table-bytes.shs
    sh scripts/check/check-spirv-table-bytes.shs --selftest
    sh scripts/check/check-spirv-table-bytes.shs --write     (after an intended shader change)

Suggestion for the owner: register it in `config/check/must_check_gates.sdn`. That is a rule for everybody,
so it is left to the owner's decision.

## Open

Find the GLSL source and the compiler flags of each of the fourteen, then add them to a source check. Whether
their present bytes match their GLSL is unknown.
