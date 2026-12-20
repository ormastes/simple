# web_render_sized_button_label_center_subpixel_2026-11-29

- Bug ID: `web_render_sized_button_label_center_subpixel_2026-11-29`
- Status: FIXED
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_sized_button_label_center_subpixel_2026-11-29.sdn](db/web_render_sized_button_label_center_subpixel_2026-11-29.sdn) (exact ID `web_render_sized_button_label_center_subpixel_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl); historical source line `1828`.
- Existing cited test: [test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl](../../../test/01_unit/browser_engine/button_input_percent_width_chrome159_spec.spl).

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 — ARM64 Linux P3 audit (a3-5)

- Reverted stale `fixing` status (no `bug_fix_claims` row since 2026-11-29) to `open`.
- Fractional-width `<input>` button `pen_origin_milli` (`box_frac_w != 0` in `_html_draw_ir_input_label_pen_milli`, `paint_draw_ir.spl`) remains unimplemented per the 2026-11-29 log.
- Under `bin/local/simple --mode=interpreter`, `button_input_percent_width_chrome159_spec.spl` (0/4) and `form_control_sizing_label_chrome159_spec.spl` (0/7) currently error with `semantic: undefined field '_handle': cannot access field on value of type 'i64'` in `font_renderer.spl`.

## 2026-12-08 — FIX-P3-HIR-SPECS Verification & Closure (`work/goal-fix-p3-hir-specs-20261208`)

- Prior in-tree commits already resolved both blockers cited above:
  - `23f6ff79a8c`: fixed `_html_draw_ir_input_label_pen_milli` fractional `box_frac_w != 0` centering in `paint_draw_ir.spl` / `paint_layout.spl` and pinned `test/01_unit/browser_engine/form_control_followups_chrome159_spec.spl` AC-5.
  - `fefa19395d4`: fixed `mutex_unlock_gate` in `font_renderer.spl` (eliminating the `_handle` on `i64` error).
- Added compact Chrome159 prevention spec `test/01_unit/browser_engine/sized_button_label_center_subpixel_chrome159_spec.spl` covering k=1 and k=4 label ink columns across 390 px flex `30%` `<button>Go</button>` (`50..66` / `201..266`), 390 px flex `50%` `<input type=submit value="Go">` (`89..105` / `357..422`), content-box `10%` `<input type=button value="x">` (`296..300` / `1182..1206`), 333 px block `30%` `<button>Go</button>` (`42..57` / `167..232`), 333 px block `50%` `<input type=submit value="Go">` (`175..190` / `700..765`), and 390 px flex `15%` `<input type=submit value="Go">` (`60..75` / `240..305`).
- Verified PASS under 50s budget:
  - `SIMPLE_LIB=/home/yoon/dev/simple-wt-goal-bugs-5/src SIMPLE_BIN=/home/yoon/dev/simple/bin/local/simple timeout 50 /home/yoon/dev/simple/bin/local/simple test test/01_unit/browser_engine/sized_button_label_center_subpixel_chrome159_spec.spl --mode=interpreter` -> `Outcome=OK executed=1 passed=1 failed=0` (`rc=0`, 41s).
