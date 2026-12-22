# Wave 1 VP-5 Verification & Closure Evidence (`2026-12-22`)

- **Lane:** `lane-vp-5` (`work/vp-close-wave1-lane5-20261222`)
- **Code SHA:** `209b2a75a3a916d11b21120f51ce8936fa42be07` (post-merge against `origin/release/1.0.0` @ `3ff8d437a93ad74126d495ba80f0274e82812b81`; `src/` and `test/` identical to `d84d906149c1b490ad2f1ba820ea2de188a99bc6`)
- **Environment:** `linux_aarch64` (`spark-f0ce`)
- **Runner:** `bin/local/simple` (`rust_seed`, `stage=seed`, `execution_mode=interpreter`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`)
- **Containment:** `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 180`

## Post-Merge Spec Runs

| Spec | Result | Executed | Run SHA |
|---|---|---|---|
| `test/01_unit/lib/nogc_sync_mut/text_layout/first_run_atlas_visible_spec.spl` | PASS | 4/4 | `d84d906149c` |
| `test/01_unit/browser_engine/font_cache_key_size_chrome159_spec.spl` | PASS | 5/5 | `d84d906149c` |
| `test/01_unit/browser_engine/raster_font_cache_key_size_chrome159_spec.spl` | PASS | 1/1 | `d84d906149c` |
| `test/01_unit/browser_engine/glyph_run_over_512_device_px_chrome159_spec.spl` | PASS | 9/9 | `d84d906149c` |
| `test/01_unit/browser_engine/huge_font_caps_unified_chrome159_spec.spl` | PASS | 12/12 | `d84d906149c` |
| `test/01_unit/browser_engine/css_scale_float_precision_chrome159_spec.spl` | PASS | 2/2 | `d84d906149c` |
| `test/01_unit/browser_engine/css_scale_fractional_height_chrome159_spec.spl` | PASS | 3/3 | `d84d906149c` |
| `test/01_unit/browser_engine/css_scale_inflow_origin_chrome159_spec.spl` | PASS | 4/4 | `d84d906149c` |
| `test/01_unit/browser_engine/css_scale_decimal_chrome159_spec.spl` | PASS | 6/6 | `d84d906149c` |
| `test/01_unit/lib/gc_async_mut/gpu/browser_engine/css_decl_apply_transform_spec.spl` | PASS | 61/61 | `209b2a75a3a` |
| `test/01_unit/app/cli/full_cli_native_source_admission_spec.spl` | PASS | 9/9 | `209b2a75a3a` |

Note: pre-merge in the same lane (identical `src/`/`test/`), `test/01_unit/app/cli/native_build_49gb_pool_admission_spec.spl` passed `4/4` and `test/01_unit/compiler/driver/hir_shard_timeout_state_spec.spl` passed `7/7`.

## Code Changes in This Lane

- `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`: tracks `self.staged_atlas_empty` and retains `defer_cells` on atlas reset before falling back to non-deferred staging.
- `src/lib/gc_async_mut/gpu/browser_engine/{simple_web_html_layout_renderer_core,simple_web_html_layout_renderer_decl_apply,simple_web_html_layout_renderer_layout_engine,simple_web_html_layout_renderer_layout_foundation,simple_web_html_layout_renderer_style}.spl` and `script/layout_readback.spl`: applies paint-time `transform: scale(...)` for in-flow boxes about `transform-origin` without folding into layout size or pushing siblings (matching Chrome 159).
- `src/app/cli/_CliMain/native_request_policy.spl` and `src/app/io/_CliCompile/native_build_snapshot_roots.spl`: splits `native_build_authority_selected_roots_v1` so CLI admission deduplicates MC/DC owner admission files.
- `config/build/carbon_lib_packs.sdn`: bumps `simple_gc_async_mut` `3.6.0 -> 3.7.0` (`scripts/build/build-carbon-libs.shs --check-versions` passes with `version_bump_required: 0`).
- Specs: adds `test/01_unit/browser_engine/css_scale_inflow_origin_chrome159_spec.spl`, updates `css_scale_fractional_height_chrome159_spec.spl` AC-3 and `css_decl_apply_transform_spec.spl`, adds `# @jit_spec_entry` to `glyph_run_over_512_device_px_chrome159_spec.spl` and `huge_font_caps_unified_chrome159_spec.spl`.

## Bug Verdicts

### Closed (`3`)

1. `web_render_glyph_run_over_512_device_px_not_painted_2026-11-28` -> `closed` (`fixed`)
   - Reproducer: `glyph_run_over_512_device_px_chrome159_spec.spl` (9/9 PASS)
   - Prevention: `font_cache_key_size_chrome159_spec.spl` (5/5 PASS), `raster_font_cache_key_size_chrome159_spec.spl` (1/1 PASS), `first_run_atlas_visible_spec.spl` (4/4 PASS)
2. `web_render_huge_font_caps_not_unified_and_tile_cost_2026-11-29` -> `closed` (`fixed`)
   - Reproducer: `huge_font_caps_unified_chrome159_spec.spl` (12/12 PASS)
   - Prevention: `font_cache_key_size_chrome159_spec.spl` (5/5 PASS), `raster_font_cache_key_size_chrome159_spec.spl` (1/1 PASS), `first_run_atlas_visible_spec.spl` (4/4 PASS)
3. `web_render_scale_origin_top_left_not_centre_2026-11-29` -> `closed` (`fixed`)
   - Reproducer: `css_scale_inflow_origin_chrome159_spec.spl` (4/4 PASS)
   - Prevention: `css_scale_decimal_chrome159_spec.spl` (6/6 PASS), `css_scale_float_precision_chrome159_spec.spl` (2/2 PASS), `css_scale_fractional_height_chrome159_spec.spl` (3/3 PASS), `css_decl_apply_transform_spec.spl` (61/61 PASS)

### Retained `verification_pending` (`3`)

4. `native_build_default_worker_budget_26gib_refuses_pool_at_49gb_free_2026-11-09` — unit spec `native_build_49gb_pool_admission_spec.spl` 4/4 PASS; awaits live compiled self-hosted `native-build src/app/mcp/main.spl` CLI run on a `< 91 GB` host.
5. `native_build_shard_timeout_reported_as_crash_2026_11_11` — unit spec `hir_shard_timeout_state_spec.spl` 7/7 PASS; awaits Stage-3 `native-build --timeout` deadline reap verification.
6. `full_cli_native_target_admission_and_refresh_2026_11_30` — post-merge `full_cli_native_source_admission_spec.spl` 9/9 PASS; awaits rebuilt native CLI compiler qualification for outside-src Hello and 7 ABI scenarios.
