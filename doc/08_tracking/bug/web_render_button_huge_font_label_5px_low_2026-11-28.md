# web_render_button_huge_font_label_5px_low_2026-11-28

- Bug ID: `web_render_button_huge_font_label_5px_low_2026-11-28`
- Status: CLOSED (P3)
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_button_huge_font_label_5px_low_2026-11-28.sdn](db/web_render_button_huge_font_label_5px_low_2026-11-28.sdn) (exact ID `web_render_button_huge_font_label_5px_low_2026-11-28`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_text.spl); historical source line `1`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V3)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl` timed out (>50s) in the Rust seed interpreter on `thor`.
- Pending: compiled/native verification of `form_control_sizing_label_chrome159_spec.spl`.

## 2026-12-19 Lane G2 receipt (`thor`, `4157005c745`)

- `SEED_TIP` (`59dced1d`) `test test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl --mode=interpreter --timeout 600 --no-session-daemon`: `rc=5` (`child-timeout budget_ms=600000`).
- Status remains `verification_pending` (`wait-verify`) awaiting compiled/native verification.

## 2026-12-21 Wave K Lane K3 closure (`linux_aarch64`, `e0fc1e0f0bf3e682c5aaa7bb2c4356aa49a77f7c`)

- Status: CLOSED (P3) as `fixed` (`allowed_common_global`).
- Frozen seed `<tip-seed>` (`sha256: c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`), `--mode=interpreter --no-session-daemon`:
  - Reproducer `test/01_unit/browser_engine/form_control_sizing_label_chrome159_spec.spl`: `7/7 PASS` (`89793ms`, `rc=0`, including AC-7 200px and 100px box/label ink rows vs Chrome 159).
  - Prevention `test/01_unit/browser_engine/form_control_huge_font_line_height_prevention_spec.spl`: `3/3 PASS` (`2466ms`, `rc=0`).
- Evidence: [doc/08_tracking/evidence/wave_k3_p3_web_cuda_vp_2026-12-21.md](../evidence/wave_k3_p3_web_cuda_vp_2026-12-21.md).
