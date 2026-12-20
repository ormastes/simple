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

## Landed (2026-12-06 .. 2026-12-07 Waves 1–17 + Polish)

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
| `#14840` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Waves 1–7) |
| `#14847` | Preserve U+00A0 in `decode_html_entities` and ASCII-trim generated content in `foundation.spl` so lone `&nbsp;` lines keep full `line-height` (`lone_nbsp_height_chrome159_spec` 5/5 PASS; 4 regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14848` | Propagate `box_frac_w` across `float`, `inline-block`, and nested/negative-spaced `<span>` runs (`spaced_float_inline_block_wrap_chrome159_spec` 2/2 PASS at 1x/4x; 8 regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14851` | Split size-invariant SFNT AF-Latin glyph prepare, hoist allocs, fuse vertical bounds, and add bounded 1024-entry LCD outline memo (`sfnt_af_latin_perf_equivalence_spec` 4/4 PASS; warm JIT `12.7x–13.1x` faster, `1,508/1,508` bit-exact; 6 font specs + 1x/4x Chrome catalog `worst=0.00`) |
| `#14852` | Add fractional caret/selection anchor scaling (`k > 1`), `<textarea>` overlay fallback, and `::selection` CSS matching (`caret_selection_fractional_anchor_chrome159_spec` 5/5 PASS; 3 regressions + 1x/4x Chrome catalog `worst=0.00`) |
| `#14894` | Update `sfnt_glyf_public_api_spec` (`13/13` PASS) & `sfnt_batch_glyph_advances_equivalence_spec` (`4/4` PASS) bounds from obsolete `513` to `SFNT_RASTER_MAX_SIZE_PX + 1` (`2049`); all 19 SFNT/font encoding specs PASS |
| `#14895` | Export `rt_vulkan_selected_device_index`, adopt selected device metadata in `vulkan_session.spl`, and guard shutdown on active `engine2d_presenters` (`cargo test` `13/13` default + `24/24` `--features vulkan`; `vulkan_presenter_device_adoption_contract_spec` 2/2 PASS, `@tag:in-development` dropped) |
| `#14896` | Align & graduate 3 live Engine2D/WM contract specs (`backend_software_damage_8k` 2/2, `draw_ir_damage_present_route` 3/3, `wm_retained_damage` 2/2 PASS) and update exact gap reasons on 6 unimplemented specs |
| `#14897` | Add Linux Wayland (`kind=2`) + Xlib (`kind=1`) external-window surface adoption in `vulkan/instance.rs`, `vulkan/surface.rs`, `vulkan_graphics_runtime_swapchain.rs`, and `spl_winit/src/lib.rs`, and graduate `hosted_winit_vulkan_existing_window_contract_spec` (`4/4` PASS, `@tag:in-development` dropped; **0** Vulkan `@tag:in-development` specs left) |
| `#14900` | Propagate `Style.height_milli` and `size_fold_h_milli` across CSS `scale`/`transform` and layout (`css_scale_fractional_height_chrome159_spec` 3/3 PASS at 1x/4x; 10 regressions PASS; Chrome catalog 1x/4x `worst=0.00`) |
| `#14901` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Waves 8–9) |
| `#14907` | Promote `underscore_bottom_row_chrome159_spec` (`1/1` PASS; verified baseline-anchored AF-Latin vertical framing in `sfnt_glyf.spl` keeps 16px `_` quarter-covered row 56; `19/19` SFNT specs PASS, 1x/4x Chrome catalog `worst=0.00`) |
| `#14908` | Wire `WmRetainedDamageConsumer`, `RetainedFrameSchedule`, `render_draw_ir_composition_scheduled`, `perf_stats_p95` calibration, `admitted_retained_damage_schedule`, and `retained_damage_resource_manifest` in `compositor_engine2d.spl` and graduate `retained_compositor_schedule` (`5/5`) + `wm_multiscale_retained_damage_consumer` (`4/4`) (`15/15` specs / `64/64` examples PASS) |
| `#14909` | Propagate first-line `text-indent` (`text_indent_round_px` + `box_device_dx_record` sub-pixel residual + wrap budget + alignment) to atomic inlines in `layout_engine.spl` without double-indenting text runs (`negative_end_insets_chrome159_spec` 4/4 PASS at 1x/4x; Chrome catalog 1x/4x `worst=0.00`) |
| `#14910` | Add `engine2d_simd_fill_span_u32` in `simd_native_rows.spl`/`simd_kernels.spl`, update `simd_isa_fill_const` & `simd_span_batch_execute` in `simd_isa_provider.spl`, route scratch span blend/fill in `backend_software.spl`, and graduate `backend_software_blend_span` (`4/4`) + `simd_isa_span_dispatch` (`3/3`) (`10/10` core SIMD specs PASS, 1x/4x Chrome catalog `worst=0.00`) |
| `#14920` | Replace pixel-copy cache with `GUI_CONTENT_TARGET_PIXEL_BUDGET = 7680 * 4320` + `GuiContentPersistentTarget` LRU/resize/oversized eviction, `composition_damage_between` LOCAL replay, and `gui_content_frame_invalidate` compositor wiring (`gui_8k_cache_budget` 3/3 + `gui_persistent_target` 3/3 + 10 GUI/compositor specs PASS; **0** Engine2D/GUI/WM `@tag:in-development` contract specs remaining) |
| `#14921` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 10) |
| `#14927` | Promote `border_radius_antialias_spec` (`1/1` PASS; `border_radius_antialias_engine2d_spec` `3/3` PASS; 8/8 border-radius specs `20/20` PASS) |
| `#14929` | Implement RFC 8259 `js_json_parse` / `js_json_stringify` in `js_compat.spl`, graduate `js_compat_json_spec` (`6/6` PASS), and align `js_compat_spec` (`49/49` PASS; `js_compat_number_parsing` `22/22`, `cors_safelist_and_uri_component` `24/24` PASS) |
| `#14932` | Implement `BrowserClockSnapshot`, `update_clock_snapshot`, `new_with_strict_clock_snapshot`, `set_timeout_at`, `set_interval_at`, and `request_animation_frame_at` in `event_loop.spl`/`timer_api.spl` (`timer_api_clock_snapshot_spec` 5/5, `timer_api_spec` 14/14, `event_loop_spec` 12/12 PASS, standalone `tid=1 pending=1`) |
| `#14933` | Audit compiler profile contract specs and document absent durable `SIMPLE_COMPILER_PHASE_PROFILE_FILE` launch/worker/driver/`log_module_surface_released` writes + `driver_source_parse_streaming.spl` split (`native_build_phase_profile_launch` + `stage4_phase2_parse_profile` retain `@tag:in-development`) |
| `#14939` | Add GDEF `GlyphClassDef` + GSUB coverage lookup propagation (`Single`/`Multiple`/`Alternate`/`Ligature`/`Extension`/`ReverseChaining`) and Arabic/Latin cmap style ranges in `sfnt_glyf.spl`; graduate `devanagari_corpus` (`11/11`), `devanagari_glyph_hint` (`1/1`), `devanagari_mark_position` (`9/9`); improve `glyph_vertical_raster_phase` (`1/5 -> 2/5`); `15/15` SFNT specs (`64/64`) + `10/10` `devanagari_render` + 1x/4x Chrome catalog `8/8 PASS, worst=0.00` |
| `#14942` | Move pure-Simple `ml_dsa`, `ml_dsa_ntt`, `ml_dsa_sample` into `src/lib/common/crypto/` with explicit `os.crypto.ml_dsa*` re-export shims and switch `purpose.spl` to `std.common.crypto.ml_dsa` (`purpose_crypto_facade_spec` `11/11`, `ml_dsa_65_spec` `22/22` PASS; unblocked `push-lib-common-no-os-import`) |
| `#14943` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 11) |
| `#14944` | Promote `engine2d_wm_frame_executor_spec` (`5/5` PASS; `wm_retained_damage_contract_spec` `2/2` + `wm_retained_damage_behavior_spec` `8/8` PASS) |
| `#14945` | Modernize `vulkan_present_damage_gate_branch_coverage_spec` onto `VulkanFrameReceipt` + `vulkan_present_damage_gate.spl` and graduate (`14/14` PASS; all Vulkan/hosted contract specs PASS) |
| `#14947` | Persist `SIMPLE_COMPILER_PHASE_PROFILE_FILE` durable receipts (`native-build:worker-launch`, `worker-enter`, `driver-enter`, `phase2:surface:release`) via facades across `native_build_main.spl`/`native_build_worker.spl`/`compile_targets.spl`/`driver_log_helpers.spl` and graduate both compiler-profile specs (`2/2` + `2/2` PASS; **0** `@tag:in-development` specs left anywhere in `test/01_unit/check/`) |
| `#14950` | Implement `NavigatorGpuBridge` / `NavigatorGpuAdapter` / `navigator_gpu_*` WebGPU APIs in `navigator_api.spl` and graduate `navigator_api_spec` (`7/7` PASS; `13/13` `canvas_chrome/*` `76/76`, `27/28` `webgpu*` specs `436/436` PASS) |
| `#14958` | Add `AF_STYLE_ARAB = 7` + `sfnt_hinted_gray_4x4_raster` (`>48px` slight-hinted grayscale in `sfnt_glyf.spl` + `font_renderer.spl`); graduate `glyph_vertical_raster_phase_chrome159_spec` (`5/5` PASS); improve `devanagari_render_k4_chrome159_spec` (`6/10 -> 8/10`); `15/15` SFNT specs (`61/61`) + `10/10` `devanagari_render` + 1x/4x Chrome catalog `8/8 PASS, worst=0.00` |
| `#14961` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 12) |
| `#14964` | Complete `render_scene` / `frame_checksum` / `mismatch_count` and graduate `engine2d_x86_simd_execution_spec` (`1/1` PASS; `fill_hits`/`copy_hits`/`alpha_hits > 0`, `mismatch_count == 0`; SIMD span contract specs `4/4` PASS) |
| `#14965` | Implement & export `shared_wm_nested_content_frames` and recursive nested content-frame DrawIR projection/clipping/cycle-protection in `window_scene_draw_ir.spl`; graduate `wm_nested_content_frame_spec` (`11/11` PASS; `19/19` sibling `window_scene*`/`wm_retained_damage*` specs `114/114` PASS) |
| `#14966` | Add `_upload_host_rect` partial host-mirror upload telemetry (`damage_upload_calls`/`rects`/`bytes`/`full_fallbacks`) in `backend_vulkan.spl` and align/graduate `vulkan_damage_present_spec` (`4/4` PASS on live Vulkan; `44/44` `backend_vulkan_drawing`, `6/6` `engine2d_vulkan_damage_scoped_mirror`, `7/7` `vulkan_clear_and_damage_readback`, 4 Vulkan contracts PASS) |
| `#14970` | Sync Chrome 159 / 2D / Vulkan / Skia parity plan (Wave 13 + Wave 14 backlog triage) |
| `#14971` | Fix `detect_arch()` in `platform.spl` (`compiled_host_arch_v1()` + `uname -m` fallback); `cross_env_2d_web_gui_acceptance_spec` **7/7 PASS** (+ 4/4 platform specs PASS) |
| `#14973` | Restore `BrowserSession.dispatch_dom_event` in `browser_session_runtime.spl` and set `margin:0` on `<body>` in `request_animation_frame_alignment_spec` (**3/3 PASS**; `timer_api` `14/14`, `timer_api_clock_snapshot` `5/5`, `event_loop` `12/12`, `animation_revision_hot_path` `1/1`) |
| `#14976` | Export `JsError` from `browser_js_host.spl` and align `script_runner.spl` imports to eliminate `JsError` class-owner mismatch (`complete_simple_web_browser_spec` **4/4 PASS**, `page_scripts_bom_globals_spec` **19/19 PASS**) |
| `#14982` | Add `_worker_clip_damage_rects` in `hosted_browser_renderer_worker.spl` (keeping strict capability enforcement) and align capability/DOM-route helpers in `hosted_browser_renderer_worker_spec` (`10/44 -> 32/44`) and `simple_web_browser_engine_production_hardening_spec` (`4/24 -> 6/24`) |
| `#14991` | Implement FreeType `cyrl`-first GSUB priority + AAA `sfnt_hinted_gray_4x4_raster` in `sfnt_glyf.spl` and pass `"device-glyph-pen-q4"` -> `"glyph-pen-q4"` across `paint_draw_ir.spl` + `draw_ir_device_scale.spl`; graduate `devanagari_render_k4_chrome159_spec` (**10/10 PASS**, **0** active `@tag:in-development` specs left in `test/01_unit/browser_engine/`); `15/15` SFNT specs + 1x/4x Chrome catalog `8/8 PASS, worst=0.00` |
| `#14992` | Preserve `simple-renderer://document` and `simple://` in `normalize_browser_url` / `_normalize_network_navigation_url_checked` (`browser_session_url_spec` **6/6 PASS**, `hosted_browser_renderer_worker_spec` `32/44 -> 34/44` before combined merge) |
| `#14993` | Bump `ui_access_revision` on dirty `document.title`, prevent stale `host_document_cookie_value` resync overwriting ordered cookie writes, and reclaim `SimpleScript` owners via `publish_dom_snapshot` on `close()` (`browser_session_runtime_regression_spec` **7/7 PASS**, `hosted_browser_renderer_worker_revision_counters_spec` **1/1**, `animation_revision_hot_path_spec` **1/1**) |
| `#14994` | Update `BrowserProfileStore` DDL/queries in `browser_profile_store.spl` for `PureDatabase` compatibility (`browser_profile_store_spec` `1/7 -> 3/7`, focused profile slice **2/2 PASS**, unblocked bookmark persistence in `hardening_spec`) |
| `#14997` | Preserve active `SimpleScriptExecutor` callbacks/state across same-document `body_html`/`body_text` updates (`simple_script.spl` + `browser_session_loading.spl`) and sync `_set_simple_script_title` to JS runtime (`hosted_browser_renderer_worker_spec` **36/44 PASS** combined, `simple_web_browser_engine_production_hardening_spec` **8/24 PASS** combined) |
| `#15002` | Sync Chrome 159 / 2D / Web Wave 14–15 plan status |
| `#15032` | Accept `simple-renderer://document` initial bootstrap history, handle empty-history `begin_resume_site_swap`, and gate `authorize_renderer_navigation` cleanly in `hosted_browser_renderer_process.spl` (`hosted_browser_renderer_worker_spec` `"brokers a clicked form submission..."` **PASS**) |
| `#15034` | Add `_worker_cull_composition_to_viewport` offscreen non-fixed DrawIR culling in `hosted_browser_renderer_worker.spl` (`"scrolls pixels and hit testing together..."` **PASS**, `"should anchor fixed CSS image backgrounds to the viewport"` **PASS**) |
| `#15035` | Sweep 39 `test/03_system/app/browser/feature/*_spec.spl` specs and migrate 11 API-drifted specs (`BrowserRendererCapabilityMessage`, `DomNodeRoute`, `layout_target_key_for_route`) (`16 -> 18` full PASS cleanly; remaining failures & timeouts cataloged below) |
| `#15038` | Align `simple_web_browser_engine_production_hardening_spec` (`styled.pixel_data`, `margin:0`, key-based bookmark prop lookup -> **12/24 PASS** combined) and `hosted_browser_renderer_worker_spec` (`margin:0`, checkbox hit point, `entry.raster_closed` teardown reset -> **40/44 PASS** combined; zero assertion weakening) |
| `#15045` | Sync Chrome 159 / 2D / Web Wave 16 PRs and 39-spec SPipe sweep |
| `#15056` | Preserve existing `data-submitted` in `dom_accessors.spl`, collapse `../` link navigations in `browser_session_ui_access.spl`, populate SimpleScript `vm.id_to_node_id` after load in `browser_session_loading.spl`, and align 3 specs (`browser_associated_form_controls` **1/1**, `browser_invalid_form_method` **1/1**, `browser_session_ui_access_controls` **5/5**, `ss_event_turn_index` **5/5 PASS**) |
| `#15062` | Raise `BROWSER_RENDERER_MAX_STYLE_PROPS` `192 -> 256` (197 measured on themed `wm-app-content`) in `browser_renderer_protocol.spl` and repair `browser_renderer_protocol_spec` (**12/12 PASS**; `hosted_browser_renderer_worker_spec` `"restarts a themed generation..."` **PASS**) |
| `#15065` | Admit packed local delta rows (`material_fallback_kind == "none"`, `_hosted_packed_backend_matches`) and preserve pending Home address draft in `hosted_browser_renderer_registry.spl` (`hosted_browser_renderer_worker_spec` `"publishes chained retained animation rows..."` **PASS**, `browser_home_pending_address_spec` `12 -> 4` failed assertions) |
| `#15067` | Sync empty `document.title` and split semicolon inline DOM+JS actions in `browser_session_runtime.spl` (`browser_checkable_canceled_pointer_focus`, `browser_pointer_compatibility_suppression`, `browser_space_modifier_activation_order`, `browser_focus_editability_order` all **1/1 PASS**) |
| `#15068` | Align `input_text_paint_plan` click baselines in `paint_text_control.spl` with Liberation Sans vector advances (`53`/`102`) (`hosted_browser_renderer_worker_spec` **43/44 PASS** combined; 15/15 Chrome159 input/text specs + 1x/4x Chrome catalog `8/8 PASS, worst=0.00`) |
| `#15090` | Align `hardening_spec` pre-callback empty title (**12/24 PASS**), fix `browser_input_event_payload_spec` (**1/1 PASS**), `browser_fieldset_disabled_controls_spec` (**1/1 PASS**), and `non_ascii_byte_index_helpers_spec` `AC-10` Liberation Sans vector coords `[74, 81, 89, 96]` (**11/11 PASS**) |
| `#15091` | Preserve `"about:blank"` title fallback in `browser_session_runtime.spl` and factor `_begin_navigation_impl(url, clear_draft)` in `browser_session.spl` to eliminate double `ui_access_revision` bump (`browser_home_pending_address_spec` **1/1 PASS**; combined 15/15 Wave 17 specs PASS + `hosted_browser_renderer_worker_spec` **43/44 PASS**) |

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

## Remaining Backlog (Post-Wave 17 + Polish)

### 1. Upstream Skia Ganesh Vulkan Oracle
- **Host SDK & `provider.cpp` Findings (verified on GB10):**
  - Pinned Skia checkout at `/home/yoon/skia-n2/skia` compiles `tools/upstream-skia-ganesh-vulkan/provider.cpp` directly with `clang++` to exact `libsimple_upstream_skia_ganesh_vulkan.so` (`758f717f...`), `upstream_ganesh_vulkan_provider_spec.spl` is `15/15` PASS, and `check-skia-web-reference-compare.shs` passes `3/3` default scenes (`web-box`, `corpus-case01`, `corpus-case06`).
  - `build-linux.shs` is currently blocked on `verify-skia-deps.shs` because `third_party/externals/swiftshader` and `unicodetools` were pruned for disk space, and `libskia.a` has `skia_use_fontconfig=false` / `skia_use_system_freetype2=false` (no text support). Extending `provider.cpp` for rounded rects/text/shadows/images requires restoring those external deps (or rebuilding `libskia.a` with freetype/fontconfig) and coordinating `provider.spl` + `vulkan_2d_qualification`.
  - `corpus-case02` fails deterministically at 4 corner pixels (`(47,40)`, `(214,161)`, `(290,40)`, `(290,320)`) due to Ganesh `QuadPerEdgeAA::Tessellator` miter interpolation (`min(cov_x, cov_y)` vs exact area `cov_x * cov_y`); `worker-engine2d-corpus-case02` passes on GB10 and owner policy keeps the strict oracle.

### 2. Contract & Browser-Engine Unit Specs (`0` Active `@tag:in-development` Remaining)
- **0** active `# @tag:in-development` specs remain under `test/01_unit/check/` or `test/01_unit/browser_engine/` (`devanagari_render_k4_chrome159_spec.spl` graduated `10/10` in `#14991`; 1x/4x Chrome 159 catalogs `8/8 PASS, worst=0.00`).

### 3. Remaining External-Dependency `@tag:in-development` Specs (2 Unit Specs + 1 CUDA Hardware Spec)
- **`test/01_unit/lib/gc_async_mut/gpu/browser_engine/browser_http_transport_spec.spl`:** missing `std.gc_async_mut.gpu.browser_engine.net.browser_http_transport`.
- **`test/01_unit/os/compositor/desktop_shell_jit_entry_spec.spl`:** seed JIT lowering blocker (`cap_read_pixel` untyped receiver).
- **`test/02_integration/rendering/processing_cuda_hal_live_spec.spl`:** CUDA hardware + missing `ProcessingCudaExecutor` buffer methods (`vulkan_damage_present`, `wm_nested_content_frame`, and `engine2d_x86_simd_execution` all graduated in Wave 13).

### 4. SPipe System / Acceptance & Hosted Worker Verification (Verified Post-Wave 17 + Polish on `origin/release/1.0.0`)
- **Top-level acceptance/evidence & protocol SPipe specs (PASS):** `cross_env_2d_web_gui_acceptance_spec` (`7/7`), `complete_simple_web_browser_spec` (`4/4`), `request_animation_frame_alignment_spec` (`3/3`), `gui_content_consumer_backend_spec` (`3/3`), `gui_content_retained_engine_spec` (`5/5`), `browser_webgpu_chrome_compute_evidence_spec` (`2/2`), `browser_webgpu_chrome_draw_evidence_spec` (`2/2`), `animation_revision_hot_path_spec` (`1/1`), `browser_renderer_protocol_spec` (`12/12`), `non_ascii_byte_index_helpers_spec` (`11/11`).
- **`hosted_browser_renderer_worker_spec.spl` (`43/44 PASS`, `1` seed-blocked failure remaining):**
  - `fails closed on malformed UTF-8 address drafts through Backspace actions`: blocked under Rust seed `rt_bytes_to_text` returning `nil` on invalid UTF-8 (`src/compiler_rust/compiler/src/interpreter_extern/conversion.rs:190-196`).
- **`simple_web_browser_engine_production_hardening_spec.spl` (`12/24 PASS`, `12` failed):**
  - `4` intentional `_require_production_browser_evidence()` placeholders (`REQ-WEB-BROWSER-001..009`), `4` `HOSTED_WM_ARTIFACT`-gated, `1` seed sandbox unavailable (`rt_browser_renderer_spawn_sandboxed` returns `-1`), `1` bounded replacement serialization (`expected -1` / `160 to equal 1`), `1` `<br>` inline box height (`17` vs `20` in `layout_engine.spl:7625-7636`), `1` hyphenated wrap (`"tree-visible"` wrapped as `"tree-"` + `"visible"` in `width:24px`).
- **Full `test/03_system/app/browser/feature/*_spec.spl` sweep (39 specs excl. `hardening_spec` — Waves 16–17 + Polish brought PASS from `16` -> `29`!):**
  - **PASS (29 specs — 16 Wave 16 baseline + 2 Wave 16 + 11 Wave 17/Polish):** `agent_script_structural_effect` (`8/8`), `animation_revision_hot_path` (`1/1`), `browser_address_url_reference` (`1/1`), `browser_associated_form_controls` (`1/1`), `browser_cdp_debug_contract_slice` (`1/1`), `browser_checkable_canceled_pointer_focus` (`1/1`), `browser_checkable_control_rendering` (`1/1`), `browser_cookie_name_token` (`1/1`), `browser_csp_css_animation_clock` (`1/1`), `browser_disabled_fieldset_sequential_focus` (`1/1`), `browser_fieldset_disabled_controls` (`1/1`), `browser_focus_editability_order` (`1/1`), `browser_home_pending_address` (`1/1`), `browser_hosted_hsts_transport_boundary` (`1/1`), `browser_https_303_head_redirect` (`1/1`), `browser_input_button_keyboard_activation` (`1/1`), `browser_input_event_payload` (`1/1`), `browser_invalid_form_method` (`1/1`), `browser_negative_tabindex_pointer_focus` (`1/1`), `browser_pointer_compatibility_suppression` (`1/1`), `browser_session_ui_access_controls` (`5/5`), `browser_space_modifier_activation_order` (`1/1`), `browser_stop_partial_focus` (`1/1`), `browser_webgpu_chrome_compute_evidence` (`2/2`), `browser_webgpu_chrome_draw_evidence` (`2/2`), `complete_simple_web_browser` (`4/4`), `request_animation_frame_alignment` (`3/3`), `ss_event_turn_index` (`5/5`), `wasm_validate_general` (`14/14`).
  - **FAIL (8 specs remaining):** `browser_address_selection_backspace` (seed `rt_bytes_to_text`), `browser_text_edit_cancellation`, `browser_css_animation_equal_replacement`, `browser_hosted_disabled_control_pointer` (inline `onclick` `this`-binding + `(4, 44)` hit), `browser_chrome_pointer_cancellation` (`HOSTED_WM_ARTIFACT`), `browser_eval_error_side_effects` (`"Uncaught: "` prefix), `browser_live_default_action` (`1/2`), `browser_script_history_traversal` (`6/7`, `close()` `current_index = -1`). Note: follow-up fix recommended for quote-aware `html_to_text()` in `src/lib/gc_async_mut/web/browser_session_html.spl:140`.
  - **TIMEOUT (2 specs at 900s):** `browser_dom_identity_generation_spec.spl`, `webgpu_js_wasm_simple_spec.spl`.
