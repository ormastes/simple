# Specs call .unwrap() on [u8]-returning file_read_bytes (SPL-PAT-001, 0 examples run)

Date: 2026-12-19
Status: CLOSED (P3)
Class: (c) stale spec after API change

Since the lib split (74f73ab3a2e) `file_read_bytes(path) -> [u8]` (rt_path_prims,
re-exported by std.nogc_sync_mut.io.file_ops). Specs that still write
`file_read_bytes(p).unwrap()` fail type check with
`SPL-PAT-001: Option method 'unwrap' requires an optional receiver, found Array`
and execute 0 examples, so the whole file reads as ERROR.

Fixed in PR #18436 for test/01_unit/lib/scv/storage_failure_spec.spl
(0 -> 10/10) and structural_storage_v1_spec.spl (0 -> 11/11) by dropping
`.unwrap()` (an empty read still fails the equality assertion).

Remaining files (`grep -rln 'file_read_bytes(.*).unwrap()' test src`, 2026-12-19):

```
test/01_unit/browser/script/canvas_chrome/canvas_arc_fill_aaa_chrome159_spec.spl
test/01_unit/browser/script/canvas_chrome/canvas_text_dpr1_light_hint_chrome159_spec.spl
test/01_unit/browser/script/canvas_chrome/canvas_text_dpr4_subpixel_chrome159_spec.spl
test/01_unit/browser/script/canvas_chrome/two_canvas_render_chrome_spec.spl
test/01_unit/compiler/backend/linker/elf32_dynamic_spec.spl
test/01_unit/compiler/backend/linker/elf_dso_needs_export_spec.spl
test/01_unit/compiler/backend/linker/elf_link_parallel_elf32_spec.spl
test/01_unit/compiler/backend/linker/elf_symver_object_spec.spl
test/01_unit/compiler/backend/linker/elf_x64_dynamic_spec.spl
test/01_unit/compiler/backend/linker/simpleos_internal_entry_spec.spl
test/01_unit/compiler/loader/module_loader_relocation_spec.spl
test/01_unit/compiler/loader/module_loader_unload_exec_mapping_release_spec.spl
test/01_unit/lib/skia/ot_layout_gpos_spec.spl
test/01_unit/lib/skia/selected_arabic_spec.spl
test/01_unit/lib/skia/selected_devanagari_spec.spl
test/01_unit/lib/skia/shaper_spec.spl
test/01_unit/lib/skia/shared_font_layout_regression_spec.spl
```

Fix: drop `.unwrap()`, or use `file_read_bytes_result(p).unwrap()` where a
read failure must be distinguished from an empty file. Rerun each spec.

## Closure Evidence (2026-12-19)

Audit of all 17 remaining files confirmed that 15 already unwrap `decode_png_to_argb`,
`elf_parse_object`/`elf_parse_shared`, or `parse_offset_table` (NOT `file_read_bytes`).
Only 2 files still called `file_read_bytes(...).unwrap()`:
- `test/01_unit/compiler/loader/module_loader_relocation_spec.spl:82`
- `test/01_unit/compiler/loader/module_loader_unload_exec_mapping_release_spec.spl:35`

Both `.unwrap()` calls were removed and verified on `SEED_TIP` (`--mode=interpreter`,
`PATH="/usr/lib/llvm-23/bin:$PATH"`):
- `module_loader_relocation_spec.spl`: 1/1 PASS (`outcome=OK`)
- `module_loader_unload_exec_mapping_release_spec.spl`: 1/1 PASS (`outcome=OK`)
- `ot_layout_gpos_spec.spl`: 28 examples executed (26 passed, 2 pre-existing layout failures; 0 `SPL-PAT-001`)
