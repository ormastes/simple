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
| Upstream Skia Ganesh oracle (`tools/upstream-skia-ganesh-vulkan`) | 3/4 default scenes pass hash compare (`web-box`, `corpus-case01`, `corpus-case06`); `corpus-case02` pinned as Skia edge-policy FAIL on GB10 (`exact_mismatch=0`, 4 corner px over 16-channel bound from Ganesh `QuadPerEdgeAA` miter coverage) |

## Landed (2026-12-06 Waves 1–7 + Recent Prerequisite PRs)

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
| `#14723` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 5) |
| `#14728` | Use `resolved_space_advance` for unspaced span interior edge spaces, fixing `table_cell_max_content_inline_chrome159_spec` `AC-9` (`12/12` PASS; 4 regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14735` | Sum multi-column auto-table widths in shrink-to-fit `position:absolute`, `float`, and `inline-block` containers (`abs_float_table_shrink_to_fit_chrome159_spec` 2/2 PASS; 6 regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14739` | Align & graduate 2 Vulkan contract specs (`vulkan_transfer_completion_ownership` 4/4, `vulkan_engine2d_readback_mode` 6/6; all 7 Vulkan contracts 23/23 PASS, `@tag:in-development` dropped) |
| `#14748` | Fix `<select>` word-split 1px width (`select_space_word_width_chrome159_spec` 3/3 PASS) and CSS `scale` / `transform: scale()` permille precision (`css_scale_float_precision_chrome159_spec` 2/2 PASS); confirm `dir=auto` (`rtl_dir_attr_align_start_chrome159_spec` 8/8 PASS); Chrome catalog 1x/4x `worst=0.00` |
| `#14817` | Align & graduate 4 live Vulkan/Engine2D contract specs (`vulkan_damage_transfer` 2/2, `vulkan_draw_ir_no_readback_present` 4/4, `vulkan_engine2d_swapchain_bridge` 4/4, `web_draw_ir_vulkan_damage_present` 3/3; `vulkan_engine2d_frame_batch` 3/3 PASS) and update gap reasons on 2 remaining `@tag:in-development` specs |
| `#14818` | Snap `flex:1` / `flex-grow` fractional edges to Chrome 159 LayoutUnit grid at 1x and 4x (`flex_grow_4x_layout_unit_chrome159_spec` + 13 flex/grid regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14825` | Export `build_damage_frame_plan` in `damage_plan.spl`, implement `Engine2D.present_retained_schedule` with guard-ordered validation in `engine.spl`, and graduate `retained_frame_schedule_engine2d_consumer_contract_spec` (`3/3` PASS; 11+ Engine2D specs PASS, `@tag:in-development` dropped) |
| `#14836` | Preserve exact whole-px columns & mixed prefix/trailing edges in `explicit_auto_table_column_offsets` and `table_column_edge_frac_milli` (`table_mixed_exact_column_edge_4x_chrome159_spec` 5/5 PASS; 5 table regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14837` | Implement full HTML `rowspan` table layout + `k > 1` fractional height carry (`layout_table.spl` + `layout_engine.spl`; `table_rowspan_height_fraction_4x_chrome159_spec` 3/3 PASS; 7 table regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |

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

## Wave 8 Backlog (Next Lanes)

### 1. Upstream Skia Ganesh Vulkan Oracle
- **Host SDK & `provider.cpp` Findings (verified on GB10):**
  - Pinned Skia checkout at `/home/yoon/skia-n2/skia` compiles `tools/upstream-skia-ganesh-vulkan/provider.cpp` directly with `clang++` to exact `libsimple_upstream_skia_ganesh_vulkan.so` (`758f717f...`), `upstream_ganesh_vulkan_provider_spec.spl` is `15/15` PASS, and `check-skia-web-reference-compare.shs` passes `3/3` default scenes (`web-box`, `corpus-case01`, `corpus-case06`).
  - `build-linux.shs` is currently blocked on `verify-skia-deps.shs` because `third_party/externals/swiftshader` and `unicodetools` were pruned for disk space, and `libskia.a` has `skia_use_fontconfig=false` / `skia_use_system_freetype2=false` (no text support). Extending `provider.cpp` for rounded rects/text/shadows/images requires restoring those external deps (or rebuilding `libskia.a` with freetype/fontconfig) and coordinating `provider.spl` + `vulkan_2d_qualification`.
  - `corpus-case02` fails deterministically at 4 corner pixels (`(47,40)`, `(214,161)`, `(290,40)`, `(290,320)`) due to Ganesh `QuadPerEdgeAA::Tessellator` miter interpolation (`min(cov_x, cov_y)` vs exact area `cov_x * cov_y`); `worker-engine2d-corpus-case02` passes on GB10 and owner policy keeps the strict oracle.

### 2. Vulkan Engine2D Contract & Feature Gaps (2 `@tag:in-development` Specs Remaining, Down from 12)
- **`hosted_winit_vulkan_existing_window_contract_spec.spl`:** `src/lib/nogc_sync_mut/gpu/engine2d/vulkan_presenter.spl` was removed; `spl_winit/src/lib.rs` exports Xlib handles only (no `RawWindowHandle::Wayland` or `rt_winit_window_vulkan_*`); compositor/hosted_entry use `Engine2dCompositorBackend.create_vulkan_external_window_present` rather than DynLib presenter.
- **`vulkan_presenter_device_adoption_contract_spec.spl`:** `rt_vulkan_selected_device_index` missing in `vulkan_graphics_runtime_device.rs`; `vulkan_session.spl` queries index `0` metadata instead of selected device; `engine2d_presenters` shutdown guard absent in `vulkan_graphics_runtime_core.rs`.

### 3. Web Rendering Parity Residuals
- **Spaced runs & inline edges:**
  - Floats and inline-blocks holding multiple fractional spaced runs / nested `<span>`s wrapping early (requires `box_frac_w` handover in `layout_engine.spl:6880,7692`, `float_mode != 0` in `layout_foundation.spl:1572` `flex_item_text_frac_delta_milli_px`, nested `<span>` `run_fits_exact` / `inline_box_exact_milli_with_edges` in `layout_engine.spl:7135,7358`, and `spaced_run_exact_milli` negative-space + `_lay_intrinsic_text_width_inner` exact-run alignment in `layout_text.spl`).
- **Paint, Caret / Selection, Typography & CSS:**
  - Caret / selection fractional anchor (`4x` Chrome 159 focused `<input>` caret at `x=95..98` vs `24*4=96`; input selection & `<textarea>` & `::selection` CSS support) — requires coordinated edits in `paint_text_control.spl`, `paint_layout.spl` (overlay vector-font gate), `core_selectors.spl` (`::` rejection), `Style` / `decl_apply.spl`, and an overlay hook in `simple_web_layout_engine2d_fast.spl`.
  - CSS `scale` fractional `height_milli` precision (requires adding `height_milli` to `Style` in `simple_web_html_layout_renderer_style.spl` + `layout_engine.spl`).
  - Remaining open CSS items: lone `&nbsp;` height, `af_latin` A/B perf.
