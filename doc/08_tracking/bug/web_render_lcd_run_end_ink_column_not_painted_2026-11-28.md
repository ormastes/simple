# web_render_lcd_run_end_ink_column_not_painted_2026-11-28

- Bug ID: `web_render_lcd_run_end_ink_column_not_painted_2026-11-28`
- Status: fixed
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_lcd_run_end_ink_column_not_painted_2026-11-28.sdn](db/web_render_lcd_run_end_ink_column_not_painted_2026-11-28.sdn) (exact ID `web_render_lcd_run_end_ink_column_not_painted_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl](../../../src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl); historical source line `3234`.
- Existing cited test: [test/01_unit/browser_engine/lcd_run_end_ink_column_chrome159_spec.spl](../../../test/01_unit/browser_engine/lcd_run_end_ink_column_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `fixed`
- `test/01_unit/browser_engine/lcd_run_end_ink_column_chrome159_spec.spl`: 3/3 PASS (25s, `--mode=interpreter`)
- `test/01_unit/browser_engine/lcd_run_last_advance_device_anchor_chrome159_spec.spl`: 4/4 PASS (16s, `--mode=interpreter`)
