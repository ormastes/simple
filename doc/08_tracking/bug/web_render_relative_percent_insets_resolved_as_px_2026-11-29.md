# web_render_relative_percent_insets_resolved_as_px_2026-11-29

- Bug ID: `web_render_relative_percent_insets_resolved_as_px_2026-11-29`
- Status: wait-verify
- Priority: P3
- Canonical record: [doc/08_tracking/bug/db/web_render_relative_percent_insets_resolved_as_px_2026-11-29.sdn](db/web_render_relative_percent_insets_resolved_as_px_2026-11-29.sdn) (exact ID `web_render_relative_percent_insets_resolved_as_px_2026-11-29`).
- Source: [src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl](../../../src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_foundation.spl); historical source line `1008`.
- Existing cited test: no exact test path recorded in the canonical source row.

This is a registration index for the existing canonical record, not a new defect, alias, or verification receipt. Lifecycle and priority are copied unchanged from the canonical row. No test was run and no fix or closure is asserted by this note.

## 2026-12-08 ARM64 Linux verification (A3-V4)

- **Status:** `wait-verify`
- `test/01_unit/browser_engine/relative_percent_insets_chrome159_spec.spl`: 10/10 PASS (66s, `--mode=interpreter`)
- `test/01_unit/browser_engine/abspos_percent_insets_containing_block_chrome159_spec.spl`: 4/4 PASS (73s, `--mode=interpreter`)
- `test/01_unit/browser_engine/css_length_percent_insets_chrome159_spec.spl`: 2/2 PASS (28s, `--mode=interpreter`)
- Pending: dedicated second relative-percent-insets prevention spec and remaining log 2 follow-ups (grid `%` top/bottom, flex `min-height`).

## 2026-12-21 ARM64 Linux verification (Wave I2)

- **Status:** `wait-verify` (HOLD — `verification_pending`)
- Base: `ec3a81ca2d421df1d3d027f71ec4217c8ce04626`; seed: `<tip-seed>` (`sha256=c72b931ea488489cc2d7e59a71ba7650acdd5d572a24d64ab5dee90f9a16fc0e`)
- `test/01_unit/browser_engine/relative_percent_insets_chrome159_spec.spl`: 10/10 PASS (39s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/relative_percent_insets_prevention_chrome159_spec.spl` (new): 4/4 PASS (9s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/abspos_percent_insets_containing_block_chrome159_spec.spl`: 4/4 PASS (44s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/css_length_percent_insets_chrome159_spec.spl`: 2/2 PASS (15s, `RC=0`, `--mode=interpreter`)
- Held honestly because two unsplit follow-ups in `bug_investigation_logs[2]` and `bug_fix_claims` remain open in `layout_engine.spl`: grid item `%` top/bottom passes `cb_h=0` (line `5172`), and flex item `%` top/bottom passes `container_h`/`content_height_limit` without checking `st.height_px > 0` (lines `1230`, `7005`).
- Evidence: [doc/08_tracking/evidence/wave_i2_p3_web_render_a_2026-12-21.md](../evidence/wave_i2_p3_web_render_a_2026-12-21.md)
