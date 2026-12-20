# web_render_dir_attr_rtl_ignored_2026-11-29

- Bug ID: `web_render_dir_attr_rtl_ignored_2026-11-29`
- Status: fixed
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_dir_attr_rtl_ignored_2026-11-29.sdn](db/web_render_dir_attr_rtl_ignored_2026-11-29.sdn) (exact ID `web_render_dir_attr_rtl_ignored_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core.spl); historical source line `233`.
- Existing cited test: [test/01_unit/browser_engine/rtl_dir_attr_align_start_chrome159_spec.spl](../../../test/01_unit/browser_engine/rtl_dir_attr_align_start_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `fixed`
- After fixing `src/lib/nogc_sync_mut/text_layout/font_renderer.spl` (`mutex_new_gate(0)`):
  - `test/01_unit/browser_engine/rtl_dir_attr_align_start_chrome159_spec.spl`: 8/8 PASS (`--mode=interpreter`, including AC-8 nested `dir` subtree skipping).
  - `test/01_unit/browser_engine/text_align_spacing_pen_chrome159_spec.spl`: 6/6 PASS (`--mode=interpreter`, AC-6 `dir=rtl` letter-spacing at 1x and 4x).
