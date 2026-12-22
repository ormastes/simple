# Goal Easy Evidence — Web Render Relative % Insets Fix & Closure (2026-12-22)

- **Lane:** Lane 4 (`goal-easy-web-insets-20261222`)
- **Branch:** `work/goal-easy-web-insets-20261222`
- **Base (`origin/release/1.0.0`):** `034a1fc5c2fc5dfdd76c214fff2420c26c526a16`
- **Host / Environment:** `windows_x86_64`
- **Chrome Oracle:** Google Chrome `159.0.8154.108` (`--headless=new --disable-gpu --dump-dom`)
- **Seed Binary:** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
- **Seed SHA-256:** `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`
- **Execution Mode:** `interpreter` (`SIMPLE_LIB=src simple.exe test <spec> --mode=interpreter`)
- **Verdict:** **CLOSED (`fixed`)** for `web_render_relative_percent_insets_resolved_as_px_2026-11-29`

## Summary of Fixes

Both remaining open follow-ups from `bug_investigation_logs[2]` and `bug_fix_claims` were small, focused fixes in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl`:

1. **Grid item `%` `top`/`bottom` resolved against grid area height (previously passed `cb_h=0`):**
   - In grid pass 1, moved `grid_rows_final` computation above `relative_percent_inset_style` and passed `grid_rel_cb_h = if grid_rows_final: grid_track_span_size(grid_rows, st.row_gap_px, grid_row, grid_row_span) else: 0`.
   - Recorded `grid_item_rel_cb_ws` and `grid_item_rel_cb_hs` per item.
   - In grid pass 2 (after content-sized auto rows and `grid_definite_h` / `min-height` stretching finalize `grid_rows`), if a relative item has `top_pct != 0` or `bottom_pct != 0` and `final_area_h != grid_item_rel_cb_hs[grid_final_item]`, re-resolved its vertical inset fields from raw `styles[final_node]` against `final_area_h` and included `final_rel_h_changed` in the re-layout guard.
   - Covers definite-height stretched auto rows (`100x40` auto grid), `min-height` stretched auto rows, explicit row tracks (`grid-template-rows: 40px`), and content-sized auto rows (Chrome 159 uses the resolved grid area height in all four).

2. **Flex container with only `min-height` (no definite `height`) leaves relative `%` `top`/`bottom` as `auto` (0):**
   - Added `val rel_cb_h = if st.height_px > 0: content_height_limit else: 0` right next to `content_height_limit` (matching block flow line 7392).
   - Added `rel_cb_h: i32` parameter to `flex_item_percent_style` so `style_with_resolved_percent_min_max` continues to receive `container_h` while `relative_percent_inset_style` receives `rel_cb_h`.
   - Updated all 10 `flex_item_percent_style` call sites plus column flex and column-reverse `flow_y` adjustment to pass `rel_cb_h`.

## Chrome 159.0.8154.108 Oracle Measurements

Measured via headless Chrome `--dump-dom` with `getBoundingClientRect()` on 40x20 `.r{position:relative}` boxes (2026-12-22):

| Case | Container & Item | Chrome (x, y) |
|------|------------------|---------------|
| `a1` | `100x40` auto grid at `(10,10)`, `left:10%;top:20%` | `20, 18` |
| `a2` | `100` wide grid, `grid-template-rows:40px` at `(130,10)`, `bottom:20%` | `130, 2` |
| `a3` | `100` wide auto grid (20px item) at `(250,10)`, `left:10%;top:20%` | `260, 14` |
| `a4` | `100` wide flex row, `min-height:50px` at `(10,70)`, `left:10%;top:20%` | `20, 70` |
| `a5` | `100` wide flex column, `min-height:50px` at `(130,70)`, `left:10%;top:20%` | `140, 70` |
| `a6` | `100` wide flex column-reverse, `min-height:50px` at `(250,70)`, `left:10%;top:20%` | `260, 100` |
| `p1` | `100` wide grid, `min-height:40px` auto row at `(10,140)`, `top:20%` | `10, 148` |
| `p2` | `100x40` auto grid at `(130,150)`, `bottom:25%` | `130, 140` |
| `p3` | `100` wide flex row, `min-height:50px` at `(10,210)`, `bottom:20%` | `10, 210` |
| `p4` | `100` wide flex column, `min-height:50px` at `(130,210)`, `bottom:20%` | `130, 210` |

## Live Spec Execution Table

Run on `windows_x86_64` with `SIMPLE_LIB=src C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe test <spec> --mode=interpreter` against base `034a1fc5c2fc5dfdd76c214fff2420c26c526a16` plus the focused changes in this branch:

| Spec | Executed | Passed | Failed | Skipped | Exit Code | Elapsed | Execution Mode |
|------|----------|--------|--------|---------|---------|---------|----------------|
| `test/01_unit/browser_engine/relative_percent_insets_chrome159_spec.spl` | 12 | 12 | 0 | 0 | `0` | 44.5s | `interpreter` |
| `test/01_unit/browser_engine/relative_percent_insets_prevention_chrome159_spec.spl` | 5 | 5 | 0 | 0 | `0` | 11.3s | `interpreter` |
| `test/01_unit/browser_engine/abspos_percent_insets_containing_block_chrome159_spec.spl` | 4 | 4 | 0 | 0 | `0` | 32s | `interpreter` |
| `test/01_unit/browser_engine/css_length_percent_insets_chrome159_spec.spl` | 2 | 2 | 0 | 0 | `0` | 14s | `interpreter` |

New regression assertions added:
- `relative_percent_insets_chrome159_spec.spl`: `AC-11` (`k=1`) and `AC-12` (`k=4`) covering `a1..a6`.
- `relative_percent_insets_prevention_chrome159_spec.spl`: `AC-5` (`k=1`) covering `p1..p4`.

All 5 acceptance criteria now have fresh passing receipts (`crit_grid_flex_followups` executed count `3`: `AC-11`, `AC-12`, and `AC-5`), blocker `blk_i2_rel_pct_grid_flex_followups_20261221` is removed, and `web_render_relative_percent_insets_resolved_as_px_2026-11-29` is closed as `fixed`.
