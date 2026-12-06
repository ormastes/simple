# Plan + Status: Simple Web Render — Chrome 159 CSS Parity & 2D/Vulkan/Skia Wave (`release/1.0.0`)

- **Updated:** 2026-12-06
- **Target branch:** `release/1.0.0` (every lane lands by PR, reviewed before merge)
- **Truth source:** Chrome 159 (`chromium_headless_shell-1255` / `chromium-1255`, local), compared at `k=1` and `k=4` (`>=300` DPI, same font on both sides; pass `CHROME_NO_SANDBOX=1` on this host for Chrome viewport probe)
- **Wiki:** `doc/00_llm_process/feature_expert/rendering_parity/skill.md` and `doc/00_llm_process/feature_expert/web_render_css_parity/skill.md`
- **Bug shards:** `doc/08_tracking/bug/db/web_render_*.sdn`

## Lane Protocol

1. Fresh worktree from `origin/release/1.0.0`, branch `work/<topic>-<date>`.
2. TDD: a Chrome-measured (or upstream oracle) spec at `k=1` and `k=4`, red on base, then the fix.
3. Gates, lane against a fresh base: targeted unit/regression specs, pre-PR guards (`direct-env-runtime-guard.shs --working`, zero `.spl` under `doc/06_spec`, single `.csm` seal on `doc/08_tracking/todo/`), and 1x/4x Chrome catalog pixel diff (`worst=0.00`).
4. Independent diff review + PR comment with verified numbers, standalone `gh pr checks`, then `gh pr merge --admin --merge` and delete remote branch / worktree.

## Current Gate Numbers (Verified 2026-12-06)

| Gate | Value |
|---|---|
| 1x Chrome 159 catalog (`cpu_simd`, 8 pages) | `0.00` worst row (`overview`, `html`, `css-layout`, `css-paint`, `forms-media`, `animation`, `evidence`, `tab-bar`) |
| 4x Chrome 159 catalog (`cpu_simd`, 8 pages) | `0.00` worst row (all 8 pages) |
| Vulkan 2D parity (NVIDIA GB10) | Byte-identical to `cpu_simd` on the 8 catalog pages (1x and 4x) and the 8 `canvas_chrome` probe pages |
| RenderDoc verification | Verified on lavapipe |
| Skia unit specs (`test/01_unit/lib/skia/*_spec.spl`) | 87/87 spec files PASS, 0 FAIL |
| Upstream Skia Ganesh oracle (`tools/upstream-skia-ganesh-vulkan`) | 3/4 fixture scenes pass hash compare (`corpus-case02` blocked: 4 of 914 edge px over 16-channel bound) |

## Landed (2026-12-06 Waves 1–5 + Recent Prerequisite PRs)

| PR | Lane / Summary |
|---|---|
| `#14608` | Spaced intrinsic width (`letter-spacing`/`word-spacing` widens controls and shrink-to-fit boxes) |
| `#14622` | Normal line height at 4x — exact cell content height; wrapped normal lines keep device fraction (`td{height}` 2191 -> 0 px, wrapped blocks 18000 -> 0 px at 4x) |
| `#14628` | Reseal `todo_db.sdn` |
| `#14638` | Repoint `vulkan_engine2d_frame_batch_contract_spec` to renamed symbols (3/3 PASS) |
| `#14643` | Table row heights keep their fractional height at `k > 1` (bars after tables 305/451/536 dev px = Chrome; were 308/456/540) |
| `#14646` | Reseal `todo_db.sdn` |
| `#14654` | Skia CPU `_edge_x_at_y` scalar coordinate refactor + `_fill_transformed_rect` `y0` floor (`canvas_transform_spec` 9/9 PASS) |
| `#14655` | Align 3 drifted Vulkan Engine2D contract specs (`image_source_pool`, `trace_hot_path`, `image_upload_scratch`) and drop `@tag:in-development` |
| `#14660` | Carry authored `td`/`tr`/`table` height fractions at `k > 1` (`table_authored_height_fraction_4x_chrome159_spec` 2/2 PASS; preserves `relative_layout_result` and `box_device_extra_h_record`) |
| `#14661` | Carry edge and cross-node `(space, glyph)` kerning in spaced runs (`spaced_run_space_kerning_chrome159_spec` 2/2 PASS at 1x and 4x) |
| `#14662` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 1) |
| `#14665` | Include `white_space_pre`, `white_space_newline`, and `white_space_spaces_kept` in `Style.inherited_digest` (`inline_whitespace_between_elements_chrome159_spec` 6/6 PASS) |
| `#14666` | Batch `bench_2d_vulkan.spl` clear + 100 rects into 1 command buffer per frame (`compute_submits_per_frame=1`, live Vulkan `2038 us/frame`; `vulkan_2d_benchmark_batch_contract_spec` 1/1 PASS) |
| `#14667` | Align 3 single-failure Skia specs (`upstream_ganesh_vulkan_provider_spec` 15/15, `pixel_font_stepped_alignment_spec` 5/5, `skia_simple2d_font_specimen_parity_spec` 4/4) |
| `#14668` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 2) |
| `#14680` | Fix `'avar'` tag `1634492786` -> `1635148146` (`0x61766172`) in `ot_parser_fvar.spl` (`ot_parser_layout_selector_spec` 28/28 PASS, `ot_parser_spec` 50/53 PASS) |
| `#14685` | Align remaining 5 Skia OT/shaper unit specs with current layout engine (`ot_parser_spec` 53/53, `ot_layout_gpos_spec` 28/28, `ot_layout_apply_spec` 22/22, `selected_arabic_spec` 1/1, `shaper_spec` 65/65; full sweep `87/87` PASS, `0` FAIL) |
| `#14697` | Keep interior edge spaces inside `<span>` children (`foo<span> Yeta</span>`, `<span>Yeta </span>bar`) in spaced runs and sync `inline_element_ua_display_table_spec` AC-2 to Chrome 159 `17px` (`8/8` PASS; `spaced_run_span_interior_edge_chrome159_spec` 2/2 PASS at 1x/4x; Chrome catalog 1x/4x `worst=0.00`) |
| `#14699` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 4 + 12-spec `@tag:in-development` triage) |
| `#14706` | Allow negative `letter-spacing` / `word-spacing` in form control measurers with non-negative intermediate clamp (`spaced_control_negative_spacing_chrome159_spec` 2/2 PASS at 1x/4x; spacing regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14718` | Honor cell child `min-width`, `max-width`, and `box-sizing: border-box` in auto-table column sizing (`table_auto_child_min_max_width_chrome159_spec` 2/2 PASS at 1x/4x; table regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14719` | Align & graduate 3 Engine2D/Vulkan contract specs (`engine2d_readback_mirror_abi`, `vulkan_async_session_lifecycle`, `vulkan_direct_compute_ownership`; all 3 + 2 batch regressions PASS, `@tag:in-development` dropped) |

<details>
<summary>Earlier Landed Wave (2026-11-28 .. 2026-11-29): #12441 .. #12499</summary>

- `#12441`: negative lengths keep their sign (`text-indent`, `outline-offset`, start insets)
- `#12443`: text above 512 device px (2048 cap, atlas tile fallback)
- `#12445`: percent width on button and input buttons
- `#12446`: units and calc for `text-indent`, `outline-offset`, logical insets
- `#12450`: one 2048px font cap; linear tile staging; text background = ascent+descent
- `#12453`: percent insets against the containing block; `right:auto`
- `#12457`: abs-pos containing block = nearest positioned ancestor's padding box
- `#12468`: relative percent insets; definite-height rule
- `#12472`: end-anchored RTL lines start at Chrome's LayoutUnit pen
- `#12478`: abs/fixed boxes clipped by their containing-block chain
- `#12480`: aligned LTR/RTL pen phase; indent fraction counted once
- `#12485`: a transformed ancestor is the containing block for fixed boxes
- `#12494`: LCD run end ink column; letter/word-spacing on aligned lines
- `#12497`: form control px width/max-width; flex input+button follower; huge-font button label
- `#12499`: class transform/contain style-cache copy; inline-inset translate fold; static fold; leading-dot `.1em` / `line-height:.5`; fixed `%` in transform

</details>

## Wave 6 Backlog (Next Lanes)

### 1. Upstream Skia Ganesh Vulkan Oracle
- **Upstream Ganesh Vulkan provider (`tools/upstream-skia-ganesh-vulkan/provider.cpp`):**
  - Currently `render()` draws only solid rects with rect clip + affine; extend for text, rounded rects, shadows, and images so `check-skia-web-reference-compare.shs` can run catalog pages against Chrome 1x/4x and rebuild qualification binary.
  - Resolve `corpus-case02` (4 of 914 edge px over 16-channel bound: align coverage vs tolerance decision).

### 2. Vulkan Engine2D Contract & Performance Gaps (9 `@tag:in-development` Specs Remaining)
- **Load/compile error before execution (1 spec):**
  - `test/01_unit/check/retained_frame_schedule_engine2d_consumer_contract_spec.spl`: `outcome=ERROR declared>=3 executed=0` (`Engine2D.present_retained_schedule` is not yet implemented in `src/lib/gc_async_mut/gpu/engine2d/engine.spl`, and `build_damage_frame_plan` is not exported by `common.ui.render_opt.damage_plan`).
- **Source-snippet / assertion drift specs (8 specs):**
  - `vulkan_engine2d_readback_mode_contract_spec.spl` (2/6 PASS): shell/Rust/command-buffer string assertions + `expected 0 to equal 2`, `expected 47563 to be less than 44454` (`runtime_compute.rs` `dst_stage`, `device.rs` wait ordering, `command.rs`).
  - `vulkan_transfer_completion_ownership_contract_spec.spl` (2/4 PASS): device/buffer/image/compute Rust code-snippet assertions.
  - `hosted_winit_vulkan_existing_window_contract_spec.spl` (0/3), `vulkan_damage_transfer_contract_spec.spl` (0/2), `vulkan_draw_ir_no_readback_present_contract_spec.spl` (0/4), `vulkan_engine2d_swapchain_bridge_contract_spec.spl` (0/4), `vulkan_presenter_device_adoption_contract_spec.spl` (0/2, `-1 < -1`), `web_draw_ir_vulkan_damage_present_contract_spec.spl` (0/3).

### 3. Web Rendering Parity Residuals
- **Spaced runs & inline edges:**
  - Pre-existing `table_cell_max_content_inline_chrome159_spec.spl` `AC-9` regression (`<span>ab </span>cd` wrapping to `54px` vs `30px` since `#14697`).
  - Floats or inline-blocks of multiple spaced runs wrapping in whole-px max-content walk; spaced span on parent line wrapping early.
- **Tables & Layout:**
  - Full HTML `rowspan` table layout + `k > 1` fractional height carry (`layout_table.spl:327` currently notes `NOT modelled: rowspan`).
  - Un-sized `position:absolute` container wrapping a multi-column `<table>` (`flex_item_max_content_width` currently takes widest `<td>` rather than summing row columns), plus `table_column_edge_frac_milli` right-border delta on mixed exact/non-exact columns.
  - Remaining open CSS items: `<select>` 1px width (`76` vs `77`), flex `flex:1` grow whole-px rounding at 4x, `scale:1.5` float parsing, `dir=auto`, lone `&nbsp;` height, caret/selection fractional anchor, `af_latin` A/B perf.
