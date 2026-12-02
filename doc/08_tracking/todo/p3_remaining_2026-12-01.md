# P3 remaining work after the 2026-12-01 parallel sweep

Snapshot of release/1.0.0 P3 work that the 2026-12-01 sweep could not close.
Landed in 2026-12-01 sweep: #13212, #13216, #13230, #13249, #13258, #13264, #13280, #13288, #13350, #13386, #13464, #13472, #13476, #13478, #13484, #13488, #13489.
Landed in 2026-12-02 closeout sweep: #13551 (`panel2d` + `wine_process_session`), #13553 (`analysis_single_flight`), #13554 (`task_runner` journal cluster), #13582 (`file_capture`), #13592 (`sffi-v2-authority` 43/44 child guards).
Landed in 2026-12-02 Carbon/Pro-reviewed closeout PRs: #13735 (W1), #13737 (Z1), #13750 (Y1), #13758 (Y2), #13770 (`bodyless-block-parity`), #13773 (`seed-extern-registry`), #13777 (`wsffi` Windows `describe_v1`), #13782 (M6 default flip).

## Open items

1. **core-lib-purity residue** (`scripts/check/check-core-lib-purity.shs`).
   The 2026-12-01 gate reported 44 new violations. Lanes A–D (#13464, #13386, #13472, #13476) cut that to 12; the 2026-12-02 sweep (#13551, #13553, #13554, #13582) cleared `task_runner` journal cluster (6 files), `analysis_single_flight.spl`, `file_capture.spl`, `panel2d.spl`, and `wine_process_session.spl`, leaving 3 UI/font files requiring architectural redesign (plus any pre-existing `common/processing/arrow_primitive_slice.spl` outside that batch):
   - ~~task_runner journal cluster~~ — **LANDED (#13554)**: all 6 files moved to `src/lib/nogc_sync_mut/task_runner/`, importers repointed, 6 friend helpers kept `fn` + `internal_export`.
   - ~~`common/task_runner/analysis_single_flight.spl`~~ — **LANDED (#13553)**: `exists_fn` DI (`*_with_v1`) with fail-closed defaults + `nogc_sync_mut/task_runner/negative_dependency_fs.spl`.
   - ~~`common/spec/evidence/format/file_capture.spl`~~ — **LANDED (#13582)**: split impure `capture_file`/`file_json_to_evidence` into `nogc_sync_mut/spec/evidence/format/file_capture_io.spl` and repointed 36 test importers.
   - `common/encoding/font_registry.spl` (cleared: `common/ui/panel2d.spl` via DI + `nogc_sync_mut/ui/panel2d_text.spl`; `common/wine_process_session.spl` via DI + `nogc_async_mut/wine_hello_fixture.spl` in #13551):
     - `common/encoding/font_registry.spl`:
       - Impure externs/imports: `rt_file_exists` (`:22,:803`), `rt_file_hash_sha256` (`:29,:814,:820`), `rt_file_read_bytes` (`:21,:815`) all inside `load_selected_font_file`, plus `std.io_runtime.env_get` (`:19,:383,:521,:541,:558,:613,:696,:710,:725,:781`).
       - `load_selected_font_file` callers in `common`/host/`os`: `src/lib/common/renderdoc/native_glyph_contract.spl:18,104` (core-tier caller), `src/lib/nogc_sync_mut/io/font_sffi.spl:9,148`, `src/lib/nogc_sync_mut/sffi/spl_fonts.spl:39,218,344`, `src/os/port/font_bundle.spl:11,100`, plus specs (`font_asset_manifest_spec.spl`, `font_registry_static_axes_validation_spec.spl`, `ot_layout_pinned_inventory_spec.spl`, `sfnt_parse_rss_spec.spl`).
       - Source-reading contract pin: `test/01_unit/lib/engine/font_ffi_spec.spl:81,91` asserts `src/lib/common/encoding/font_registry.spl` contains `"fn load_selected_font_file(path: text) -> ([u8], FontAssetRuntimeValidation)"`.
       - Baselines: `private_import_baseline.txt` (17 rows), `raw_sffi_unsafe_baseline.tsv` (3 rows), `use_target_resolves_baseline.txt` (5 rows).
       - Redesign needed: decouple `native_glyph_contract_resolve` from disk loading (pass bytes or move `renderdoc` harnesses out of `common`), update `font_ffi_spec.spl`, split `load_selected_font_file` to `nogc_sync_mut`, and invert `env_get` (`SIMPLE_ASSET_ROOT`, `SIMPLE_RUNTIME_MODE`).
     - `common/ui/widget_draw_ir.spl`:
       - Impure import: `std.nogc_sync_mut.text_layout.font_renderer.{resolve_font_metrics_with_language}` (`:61,:333` in `_default_text`).
       - Core-tier callers expecting 0-resolver-arg DrawIR projection: `src/lib/common/ui/ui_gui_packed_producer.spl:34` (implements `UiPackedProducer` trait), `src/lib/common/renderdoc/gui_button_scene.spl:9`, `src/lib/common/renderdoc/gui_input_scene.spl:7,31` (via `gui_input_qualification.spl:97,124` asserting resolved `font-identity` / `glyph_run`).
       - Host/app/spec callers & source-reading contracts: `src/app/ui.browser/backend.spl:17`, `src/app/ui_showcase/showcase_core.spl:37`, `src/app/slop/native_frame.spl:5`, `src/lib/gc_async_mut/ui/{android_vulkan_host,ios_metal_host,interactive_desktop_scene}.spl`, `src/lib/nogc_sync_mut/ui/session_draw_ir.spl:18`, plus ~20 specs including `test/03_system/app/simple_2d/feature/legacy_web_gui_wm_font_route_spec.spl:20,153,235` (calls `widget_tree_to_draw_ir_cpu` without a resolver arg and reads `src/lib/common/ui/widget_draw_ir.spl`) and `test/03_system/check/draw_ir_web_renderer_text_contract_spec.spl:80`.
       - Redesign needed: introduce a core-tier font-metrics port / `UiPackedProducer` & `renderdoc` host split (or move DrawIR font-resolving producers out of `common` and update contract specs).
     - `common/ui/window_scene_draw_ir.spl`:
       - Impure import: `std.nogc_sync_mut.text_layout.font_renderer.{resolve_font_metrics_with_language}` (`:30,:793,:811` in `_wm_draw_ir_text` and `_wm_draw_ir_window_title_text`), plus raw-ptr `SharedWmPixelBufferBackend` externs (`:208-237`: `rt_alloc`, `rt_ptr_write_i32`, `rt_ptr_read_i64`, `rt_memcpy`, `rt_memset`, `rt_u32s_from_raw`, `rt_write_u32s_strided_to_raw`).
       - Core-tier & baremetal callers: `src/lib/common/ui/wm_packed_producer.spl:51` (implements `UiPackedProducer` trait), `src/os/desktop/shell_baremetal.spl:11`, `src/os/compositor/{engine2d_wm_frame_executor,host_compositor_core,host_gui_event_router,shared_mdi_framebuffer_scene,wm_action_applier,wm_action_lifecycle}.spl`, `src/os/hosted/hosted_entry.spl:62`, `src/app/wm_showcase/session.spl:56`.
       - Source-reading contract pins: `test/01_unit/lib/common/ui/window_scene_draw_ir_spec.spl:138`, `test/01_unit/lib/common/ui/wm_canned_content_provenance_marker_spec.spl:32`, `test/03_system/app/ui_test_api/feature/draw_ir_inspection_contract_spec.spl:56`, `test/03_system/gui/linux_hosted_wm_live_window_spec.spl:185`, `test/03_system/app/simple_2d/feature/legacy_web_gui_wm_font_route_spec.spl:23,139,237`.
       - Baselines: `private_import_baseline.txt` (18 rows), `raw_sffi_unsafe_baseline.tsv` (5 rows), `no_direct_rt_allowlist.txt`, `ui_backend_isolation_baseline.txt`, `unsafe_call_site_baseline.txt`.
       - Redesign needed: split `SharedWmPixelBufferBackend` and host font resolution from pure WM scene geometry/DrawIR projection, and align `wm_packed_producer` + contract specs.
   Gate hole (**CLOSED #13489**): `scripts/check/check-core-lib-purity.shs` now matches `^(export )?use` (selftest 8), and Lanes C/D + #13489 removed the `font_provider`, `fs_module`, and `common/js/node/` re-export shims.
   Moving a file breaks path-keyed rows in `private_import_baseline.txt` and `use_target_resolves_baseline.txt`, and source-reading specs and scripts that hard-code the path. Repoint those in the same change.
2. ~~**seed-extern-registry**~~ — **LANDED (#13773)**: 64 existing runtime externs (60 C-backed under `src/runtime/`, 3 Rust `spl_winit`, 1 `rt_thread_sleep_ms` alias) registered (`runtime_symbols.rs`, `runtime_sffi.rs`, `interpreter_extern/{mod.rs,system.rs,winit_sffi_window.rs}`), 172 stale baseline rows pruned (`0` new, `0` stale); Fable hold lifted via Carbon/Pro review.
3. ~~**bodyless-block-parity**~~ — **LANDED (#13770)**: parser parity verified across Rust (`run`, `SIMPLE_NATIVE_BUILD_RUST=1` Cranelift, `bodyless_condition_block_gate` 5/5) & pure-Simple (`parser_bodyless_block_header_parity_spec.spl` 4/4, `parse_module` probes) for shapes A–D; `check-bodyless-block-parity.shs` non-vacuity hardened (`PASS — 8 case(s) checked, 0 divergent`); 3 unrelated pure-Simple `native-build` blockers (`SCV-E-ADMISSION` on `/tmp`, `_read_no_follow_failure_code` visibility, `BootLogger` vs `Logger` overload ambiguity) documented in `seed_accepts_bodyless_if_native_build_rejects_2026-08-22.md`.
4. **sffi-v2-authority**: 43/44 child guards now PASS individually on Windows; 1/44 (`sffi-unsafe-backlog.shs`) is `linux-only` (times out at >300s / >600s on Windows NTFS due to full-tree `find`+`xargs` across 48,953 `.spl` files inside `sffi-contract-inventory.shs` and `sffi-unsafe-backlog.shs`; `--rev` extraction lacks `.git`).
   Fixed 13 stale/fork-heavy `.shs` guards (0 `seed-blocked`, 0 remaining `.spl` defects):
   - `backend-exhaustiveness-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`f6e5b673051`).
   - `bootstrap-main-sffi-authority.shs`: `rt_native_build` removed for pure compiler lineage (`20a103ecbe95`).
   - `bootstrap-probe-args-sffi-authority.shs`: `rt_get_args` -> `[text]?` (`f6e5b673051`).
   - `compiler-cache-lease-sffi-authority.shs`: 6 -> 7 raw-owner `unsafe(ffi)` blocks (`lease_dir_exists_raw`, `8e7e147fb79`).
   - `dashboard-remote-collector-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `dashboard-schedule-collector-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `engine-math2d-sffi-authority.shs`: `math3d.spl` 1 -> 3 `rt_math_*` externs/calls (`5e6101a56f2`).
   - `io-sffi-authority.shs`: replaced 70-grep loop + `sed` `_trim` with single-pass `awk` + POSIX trim (307s timeout -> 34s) and updated counts after `io_runtime` consolidation (`35/36/27/18`, `31/4/0` providers).
   - `lint-cross-ref-sffi-authority.shs`: `dir_list` -> `dir_list_or_empty` (`eaa5bf5f190`).
   - `play-session-store-sffi-authority.shs`: `rt_file_read_text` replaced by `std.io_runtime.{file_read}` (`578f255f228`).
   - `portal-template-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `test-runner-single-sffi-authority.shs`: gated calls `10/1` -> `12/3` with total call-site ceilings (`9a2b898be64`, `fc256d936b6`).
   - `time-utils-sffi-authority.shs`: `raw_calls` `6` -> `7` after `timestamp_now()` (`ae2838529da`).

   | # | Guard (`scripts/audit/...`) | Before | After | Classification / Notes |
   |---|-----------------------------|--------|-------|------------------------|
   | 01 | `app-check-sffi-authority.shs` | PASS (29s) | PASS | unchanged |
   | 02 | `app-io-hub-sffi-authority.shs` | PASS (60s) | PASS | unchanged |
   | 03 | `backend-compile-c-sffi-authority.shs` | PASS (35s) | PASS | unchanged |
   | 04 | `backend-exhaustiveness-sffi-authority.shs` | FAIL(1) (20s) | PASS (14s) | fixed (`-> text?`) |
   | 05 | `bench-report-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 06 | `bootstrap-main-sffi-authority.shs` | FAIL(1) (17s) | PASS (12s) | fixed (`rt_native_build` removed) |
   | 07 | `bootstrap-probe-args-sffi-authority.shs` | FAIL(1) (19s) | PASS (8s) | fixed (`-> [text]?`) |
   | 08 | `compiler-cache-admission-sffi-authority.shs` | PASS (28s) | PASS | unchanged |
   | 09 | `compiler-cache-cas-store-sffi-authority.shs` | PASS (34s) | PASS | unchanged |
   | 10 | `compiler-cache-fast-gc-sffi-authority.shs` | PASS (50s) | PASS | unchanged |
   | 11 | `compiler-cache-lease-sffi-authority.shs` | FAIL(1) (20s) | PASS (9s) | fixed (6 -> 7 raw owners) |
   | 12 | `compiler-cache-mark-sweep-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 13 | `dashboard-remote-collector-sffi-authority.shs` | FAIL(1) (27s) | PASS (9s) | fixed (`-> text?`) |
   | 14 | `dashboard-schedule-collector-sffi-authority.shs` | FAIL(1) (28s) | PASS (7s) | fixed (`-> text?`) |
   | 15 | `dashboard-scheduler-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
   | 16 | `dashboard-stats-clock-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
   | 17 | `engine-math2d-sffi-authority.shs` | FAIL(1) (22s) | PASS (8s) | fixed (`math3d` 1 -> 3) |
   | 18 | `gpu-engine3d-math-sffi-authority.shs` | PASS (20s) | PASS | unchanged |
   | 19 | `interpreter-env-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 20 | `interpreter-error-sffi-authority.shs` | PASS (19s) | PASS | unchanged |
   | 21 | `interpreter-eval-ast-sffi-authority.shs` | PASS (19s) | PASS | unchanged |
   | 22 | `io-sffi-authority.shs` | TIMEOUT (307s) | PASS (34s) | fixed (awk/trim + drift) |
   | 23 | `jwt-clock-sffi-authority.shs` | PASS (47s) | PASS | unchanged |
   | 24 | `legacy-actor-hook-sffi-authority.shs` | PASS (31s) | PASS | unchanged |
   | 25 | `lint-cross-ref-sffi-authority.shs` | FAIL(1) (22s) | PASS (15s) | fixed (`dir_list_or_empty`) |
   | 26 | `log-sffi-authority.shs` | PASS (54s) | PASS | unchanged |
   | 27 | `parse-probe-all-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 28 | `play-session-store-sffi-authority.shs` | FAIL(1) (41s) | PASS (8s) | fixed (`std.io_runtime.{file_read}`) |
   | 29 | `portal-server-sffi-authority.shs` | PASS (57s) | PASS | unchanged |
   | 30 | `portal-template-sffi-authority.shs` | FAIL(1) (21s) | PASS (6s) | fixed (`-> text?`) |
   | 31 | `redis-clock-sffi-authority.shs` | PASS (36s) | PASS | unchanged |
   | 32 | `rt-time-contract.shs` | PASS (270s) | PASS | unchanged |
   | 33 | `scalar-math-sffi-authority.shs` | PASS (81s) | PASS | unchanged |
   | 34 | `sffi-unsafe-backlog.shs` | TIMEOUT (322s/>600s) | TIMEOUT | `linux-only` (48,953-file Windows NTFS walk) |
   | 35 | `simd-text-sffi-authority.shs` | PASS (55s) | PASS | unchanged |
   | 36 | `ssh-gcm-sffi-v2-authority.shs` | PASS (128s) | PASS | unchanged |
   | 37 | `ssh-unbacked-sffi-authority.shs` | PASS (38s) | PASS | unchanged |
   | 38 | `test-codegen-quick-sffi-authority.shs` | PASS (42s) | PASS | unchanged |
   | 39 | `test-runner-single-sffi-authority.shs` | FAIL(1) (29s) | PASS (7s) | fixed (`10/1` -> `12/3`) |
   | 40 | `tiered-jit-clock-sffi-authority.shs` | PASS (43s) | PASS | unchanged |
   | 41 | `time-utils-sffi-authority.shs` | FAIL(1) (23s) | PASS (9s) | fixed (`raw_calls` `6` -> `7`) |
   | 42 | `tls-oidc-clock-sffi-authority.shs` | PASS (44s) | PASS | unchanged |
   | 43 | `torch-dyn-sffi-authority.shs` | PASS (39s) | PASS | unchanged |
   | 44 | `wm-lane-boundary-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
5. ~~**Held seed commits**~~ — **LANDED** (core held seed commits/PRs after Carbon/Pro review): `#12538`, `#12572`, `#12573` previously merged, plus `#13735` (W1), `#13737` (Z1), `#13750` (Y1), `#13758` (Y2), `#13777` (`wsffi` Windows `describe_v1`), `#13782` (M6 default flip), and rebuilt local Windows seed `C:/dev/keep/seeds/simple-local-20261202-carbon.exe` (`SEED_REV=79c37ff993725aff4de254acf59cf04a4c600957`, `71,053,824` B, SHA-256 `C51EC2EB5FF1C6575ADDEBDAF6E238EE3E77E54A850DEC7BBAB7023290EF7846`); `p3-x3` ledger `#12844` merged; only optional diagnostic tracer `a5560d8a016` (`SIMPLE_TRACE_IMPORT_LOAD`, reverted in `5685d3801bd` prior to `#12844`) remains unmerged on `work/p3-x3-20261129` (`windows_mcp_native_build_blocked_at_hir_entry_2026-09-01.md:225`).
6. **Strict `use` default**: the census stands at 31.
   All remaining files are owner, deleted-API, CSS or no-definition cases. Owner decision: flip the default only when the census reaches 0.
7. **CSS/HTML/browser work**: postponed by the owner.
8. ~~**MCP CLI passthrough argv conversion**~~ — **LANDED (#13179 + #13484)**: `src/app/mcp/cli_passthrough.spl` uses `mcp_run_argv`, contract spec `mcp_cli_argv_passthrough_contract_spec.spl` (7/7) landed in #13484, bug `mcp_app_vcs_tools_shell_injection_2026-12-01.md` is `fixed-verified`, and `todo_db.sdn` row 534 is `closed`.
