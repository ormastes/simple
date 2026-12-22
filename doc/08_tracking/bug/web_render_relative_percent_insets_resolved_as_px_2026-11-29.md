# web_render_relative_percent_insets_resolved_as_px_2026-11-29

- Bug ID: `web_render_relative_percent_insets_resolved_as_px_2026-11-29`
- Status: closed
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

## 2026-12-22 Windows x86_64 fix & closure (goal-easy-web-insets-20261222)

- **Status:** `closed` (`fixed`)
- Base: `034a1fc5c2fc5dfdd76c214fff2420c26c526a16`; seed: `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` (`sha256=f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`); Chrome oracle: `159.0.8154.108`
- Fixed both remaining follow-ups in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl`:
  - Grid item `%` `top`/`bottom` resolves against grid area height in pass 1 (fixed rows) and pass 2 (auto/stretched rows, re-resolved from raw `styles[final_node]`).
  - Flex containers with only `min-height` pass `rel_cb_h = if st.height_px > 0: content_height_limit else: 0` to `relative_percent_inset_style` (row, wrap, column, and column-reverse `flow_y`).
- `test/01_unit/browser_engine/relative_percent_insets_chrome159_spec.spl`: 12/12 PASS (44.5s, `RC=0`, `--mode=interpreter`, includes new `AC-11`/`AC-12`)
- `test/01_unit/browser_engine/relative_percent_insets_prevention_chrome159_spec.spl`: 5/5 PASS (11.3s, `RC=0`, `--mode=interpreter`, includes new `AC-5`)
- `test/01_unit/browser_engine/abspos_percent_insets_containing_block_chrome159_spec.spl`: 4/4 PASS (32s, `RC=0`, `--mode=interpreter`)
- `test/01_unit/browser_engine/css_length_percent_insets_chrome159_spec.spl`: 2/2 PASS (14s, `RC=0`, `--mode=interpreter`)
- Blocker `blk_i2_rel_pct_grid_flex_followups_20261221` removed; fresh passing receipts recorded for all 5 acceptance criteria.
- Evidence: [doc/08_tracking/evidence/goal_easy_web_insets_2026-12-22.md](../evidence/goal_easy_web_insets_2026-12-22.md)
