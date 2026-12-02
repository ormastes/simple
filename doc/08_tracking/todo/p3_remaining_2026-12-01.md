# P3 remaining work after the 2026-12-01 parallel sweep

Snapshot of release/1.0.0 P3 work that the 2026-12-01 sweep could not close.
Landed in that sweep: #13212, #13216, #13230, #13249, #13258, #13264, #13280, #13288, #13350, #13386, #13464, #13472, #13476.

## Open items

1. **core-lib-purity residue** (`scripts/check/check-core-lib-purity.shs`).
   The 2026-12-01 gate reported 44 new violations. Lanes A–D (#13464, #13386, #13472, #13476) cut that to 12.
   Remaining, each needing a redesign rather than a move:
   - task_runner journal cluster: `distributed_operation_journal_v2`, `distributed_operation_owner_health_v2`, `distributed_operation_journal_replay_v3`, `distributed_operation_assessment_io_v3`, `journal`, `snapshot`.
     `journal_v2` calls private fns of `owner_health_v2`, so moving part of the cluster breaks it: a partial move took `distributed_operation_checkpoint_v2_spec` from 22/22 to 1/22. Move the cluster together or split its host I/O.
   - `common/task_runner/analysis_single_flight.spl`: it probes the filesystem inside `attach_waiter`, and `__init__` and `scheduler` re-export it.
   - `common/spec/evidence/format/file_capture.spl`: about 35 test importers call the impure `capture_file`.
     The fix is to split `capture_file` and `file_json_to_evidence` into a host-tier `file_capture_io.spl`.
   - `common/encoding/font_registry.spl` (cleared: `common/ui/panel2d.spl` via DI + `nogc_sync_mut/ui/panel2d_text.spl`; `common/wine_process_session.spl` via DI + `nogc_async_mut/wine_hello_fixture.spl`):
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
   Gate hole: the gate's import regex misses `export use std.nogc_sync_mut...` lines, so re-export shims in `common` pass it. Lanes C and D deleted the `font_provider` and `fs_module` shims; any others that remain (e.g. under `common/js/node/`) still rely on the hole. Close the hole by matching `export use` too.
   Moving a file breaks path-keyed rows in `private_import_baseline.txt` and `use_target_resolves_baseline.txt`, and source-reading specs and scripts that hard-code the path. Repoint those in the same change.
2. **seed-extern-registry**: 64 new unregistered `rt_*` externs need registration in the Rust seed, and 172 baseline rows are stale.
   Blocked: seed changes are held for the Fable review after 2026-12-04.
3. **bodyless-block-parity**: native-build diverges on `shapeB` and `shapeD`.
   Blocked: needs native-build, which is unavailable on the Windows dev host.
4. **sffi-v2-authority**: about 14 of the 44 aggregated guards fail, and the run times out at 1500s on Windows.
   Needs a separate multi-lane effort.
5. **Held seed commits**: `work/p3-y1`, `y2`, `z1` and `w1-20261130`, `work/p3-x3-20261129`, and PRs #12538, #12572 and #12573.
   Blocked: Fable review after 2026-12-04.
6. **Strict `use` default**: the census stands at 31.
   All remaining files are owner, deleted-API, CSS or no-definition cases. Owner decision: flip the default only when the census reaches 0.
7. **CSS/HTML/browser work**: postponed by the owner.
8. **MCP CLI passthrough argv conversion**: a follow-up to #13179, which added quoting and validation.
   Convert the shell-string assembly to argv passthrough, with contract spec `mcp_cli_argv_passthrough_contract_spec.spl`.
   Bug: `mcp_app_vcs_tools_shell_injection_2026-12-01`, fix-implemented-verification-pending.
