# Local Research: Complete Simple Web Browser (Pure-Simple Web + GUI + Vulkan/CPU + Security + Scripts)

**Date:** 2026-11-30
**Worktree / Baseline:** `/Users/ormastes/work/simple_web_browser_complete` (`origin/release/1.0.0`, branch `work/complete-simple-web-browser-vulkan-cpu-20261130`)
**Authoritative Contract:** [simple_web_browser_fable_guide.md](../../07_guide/app/simple_web_browser_fable_guide.md)

---

## 1. Browser Shells, Entrypoints & Current Capabilities

### 1.1 Three Distinct Browser Fronts in Tree
1. **`src/app/browser/`** — Hosted CLI + GUI window browser on the `app.ui.render` contract (`RenderConfig` / `RenderResult`), using `GuiRenderer` (`build/sffi/libspl_winit.dylib`) and `render_lane`. This is the canonical Pure-Simple Web Browser target.
2. **`src/app/ui.browser/`** — Standalone `.ui.sdn` widget-tree + Draw IR app (`BrowserApp` at `src/app/ui.browser/app.spl:96`, `BrowserBackend` at `src/app/ui.browser/backend.spl:217`, `event_bridge.spl:13-96`). Not a URL-navigating HTML/JS/TLS web browser shell.
3. **`src/os/apps/simple_browser/`** — Baremetal/freestanding SimpleOS kernel app (`spl_start()`), VFS-only, fixed `160x120`, software-only.

### 1.2 Detailed Line Audit of `src/app/browser/`
- **`src/app/browser/main.spl`:**
  - `main()` (`:35`), `browser_open_window(url: text)` (`:97`), `browser_clean_log_args` (`:210`), `browser_first_unknown_option` (`:223`).
  - Supported options (`:43-76`, `:174-178`): `-h`/`--help`, `-v`/`--version`, `--sandbox-status`, `--open`, positional `[url]` (default `simple://home`). Missing `--backend=vulkan|cpu|auto`, `--bookmarks-file`, `--export-bookmarks-json`, `--import-bookmarks-json`, `--url`.
  - Default viewport: `browser_viewport()` (`render_adapter.spl:64-74`) defaults to `3840x2160` (`SIMPLE_BROWSER_ENGINE_VIEWPORT_W/H` at `:43-44`) unless `SIMPLE_BROWSER_VIEWPORT` is set.
  - Inside `browser_open_window` (`:112-161`): runs a `while state.width > 0` loop using `BrowserWindowState` (`window_state.spl:22`). On every render (`:113-132`), it calls `browser_page_document_html(state.url)` (`:116`), then runs a full `simple_web_layout_render_html_draw_ir_result_with_overlay_at_scroll_time(...)` probe just to clamp scroll bounds (`:117-122`), and **immediately runs layout+paint a second time** inside `browser_engine_frame_at_scroll(state.url, w, h, state.scroll_y)` (`:123`)!
- **`src/app/browser/gui_window.spl`:**
  - `browser_window_open` (`:31`), `browser_window_drawable` (`:40`), `browser_window_present` (`:49`), `browser_window_wait_action` (`:58`), `browser_window_wait` (`:114`), `run_browser_window_gui_frames` (`:129`).
  - **Load-bearing isolation boundary (`:58-63, 136-139`):** Never import or invoke `browser_engine` or `BrowserSession` inside `gui_window.spl`. Calling the engine from `gui_window.spl` triggers silent whole-module JIT lowering fallback into the tree-walk interpreter (~10-50x slowdown; `doc/08_tracking/bug/gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`).
  - **Current event-bridge gap (`:22-29, 78-102`):** `BrowserWindowAction` already exposes `None`, `Close`, `Resize(width, height)`, `Click(x, y)`, `Move(x, y)`, `Wheel(dy)`, and `Key(keycode, scancode)` — **however**:
    - `GUI_EVT_TEXT_INPUT (11)` (`gui_renderer.spl:76, 454-467`) is NOT handled in `browser_window_wait_action` (`gui_window.spl:69-103`).
    - `ev.mods` (`gui_renderer.spl:91, 448-453`, via `rt_winit_event_key_shifted`) is dropped when constructing `BrowserWindowAction.Key(keycode, scancode)`.
    - Right/middle clicks (`ev.btn != 0`) and button release events are ignored.
    - Verified via `nm -gU build/sffi/libspl_winit.dylib`: the staged macOS dylib exports `_rt_winit_event_text_len`, `_rt_winit_event_text_byte`, `_rt_winit_event_key_shifted`, `_rt_winit_event_key_packed`, `_rt_winit_event_key_keycode`, `_rt_winit_event_key_scancode`, `_rt_winit_event_key_pressed`, `_rt_winit_window_scale_factor_milli`, `_rt_winit_window_present_staged`.
- **`src/app/browser/window_state.spl`:**
  - `BrowserWindowState` (`:22`), `BrowserHitTarget` (`:35`), `BrowserKeyEffect` (`:43`), `browser_window_state_navigate` (`:111`), `browser_window_state_back` (`:135`), `browser_window_state_forward` (`:154`), `browser_hit_test_link_or_button` (`:237`), `browser_apply_click_result` (`:297`), `browser_apply_hover_result` (`:328`), `browser_apply_key_event` (`:352`).
  - **Gaps:**
    - `BrowserWindowState` duplicates a thin `history: [text]` instead of delegating to `BrowserSession`.
    - `browser_resolve_relative_url` (`:194-198`) still allows `target.starts_with("file://")`.
    - `browser_apply_hover_result` (`:328-333`) calls `browser_hit_test_link_or_button` -> `simple_web_layout_render_html_draw_ir_result_with_overlay_at_scroll_time(...)` on **every mouse move**, re-parsing and re-layouting the full document per pointer motion!
    - `browser_apply_key_event` (`:352-365`) unconditionally maps `CANON_ESCAPE` to `should_close: true` and `CANON_BACKSPACE` to `Back`, with zero focus model, zero editable `address_draft`, zero printable text input, and zero bookmark/chrome handling.
- **`src/app/browser/render_adapter.spl` & `render_lane.spl`:**
  - `render_browser` (`render_adapter.spl:94`), `browser_engine_pixels_at` (`:196`), `browser_engine_frame_at` (`:222`), `browser_engine_frame_at_scroll` (`:231`), `browser_session_pixels_at_time` (`:261`), `browser_chrome_html` (`:430`).
  - `BROWSER_RENDER_LANE_DEFAULT = BROWSER_RENDER_LANE_VULKAN` (`render_lane.spl:60`), `BrowserVulkanFrame` (`:102`), `_browser_vulkan_present_pixels` (`:107`), `browser_render_html_vulkan` (`:120`), `browser_render_html_frame_via_at_scroll` (`:141`).
  - **Gaps:** `browser_chrome_html` (`render_adapter.spl:430-448`) is HTML-string-only static chrome (`<span>` buttons, no `Go`/`Bookmark`/`SecurityBadge`, not rendered in `--open`). `browser_session_pixels_at_time` (`:272`) creates and discards a fresh `BrowserSession.new()` per frame. `browser_render_html_vulkan` (`render_lane.spl:129-130`) renders on CPU then uploads full frame via `draw_image` rather than tracking direct `VulkanBackend` draw vs readback.
- **`src/app/browser/page_loader.spl`, `subresource_pump.spl`, `sandbox_*.spl`:**
  - `browser_url_scheme_allowed` (`page_loader.spl:42-47`) allows `simple://home`, `http://`, `https://` only. `browser_load_page_html` (`:77`) caches one URL via `FetchEngine.new(...)` (`:59`) — note `_fetch_page` returns generic `Err("fetch failed: {e.message}")` without surfacing structured `TlsFailureKind` or `401` challenge details.
  - `subresource_pump.spl:42, 65` caps pump iterations at `512` and refuses `"document"` requests (`"the app render lane does not navigate"`).
  - `sandbox_status.spl:26` defaults to `unjailed-in-process`; when `SIMPLE_BROWSER_SANDBOX=1`, `main.spl:61-64` fails closed unless `SIMPLE_BROWSER_RENDERER_WORKER` (`sandbox_routing.spl:30`) resolves a worker calling `rt_browser_renderer_sandbox_enter`.

---

## 2. `BrowserSession` State Machine (`src/lib/gc_async_mut/web/`)

`BrowserSession` (`src/lib/gc_async_mut/web/browser_session.spl:2969`) already implements the full Pure-Simple tab state machine:
- **Navigation & History (`browser_session.spl`):** `stop_loading` (`:3491`), `begin_network_navigation` (`:3521`), `reload_target_url` (`:3581`), `reload` (`:4680`), `go_back` (`:4704`), `go_forward` (`:4731`), plus `SimpleBrowserHistory` (`simple_browser_page.spl:472`) and `simple_browser_anchor_href_at` (`simple_browser_page.spl:533`).
- **Address Bar Draft (`browser_session_url.spl` & `browser_session_ui_access.spl`):**
  - `browser_address_update` (`browser_session_url.spl:112`), `browser_address_backspace` (`:121`), `normalize_network_navigation_url` (`:209`).
  - Note hazard: `normalize_browser_url` (`browser_session_url.spl:165-182`) turns `/path` into `file:///path` and arbitrary words into `https://search.example.com/?q=...`. Top-level address-bar navigation MUST route through `normalize_network_navigation_url` + `browser_url_scheme_allowed`.
  - `apply_address_update` (`browser_session_ui_access.spl:345`), `activate_address` (`:357`), `ui_access_snapshot` (`:366`), `ui_access_act` (`:421`).
- **Bookmarks (`browser_session.spl:4855-4910`):**
  - `try_add_favorite` (`:4855`), `bookmark_snapshot` (`:4875`), `load_bookmark_snapshot` (`:4881`), `remove_favorite` (`:4902`).
  - **Gap:** Memory-only! No `bookmarks.sdn` (`std.common.sdn.encode.sdn_encode_canonical` at `encode.spl:28`, `std.common.sdn.parser.parse` at `parser.spl:32`) persistence or explicit JSON export/import (`std.common.json`) exists in `src/app/browser/`.

---

## 3. Vulkan & CPU Backends (`engine2d` & SFFI Provider Status)

- **Staged SFFI & Host Toolchain State on Apple Silicon (`arm64` macOS):**
  - Staged in worktree `build/sffi/`: `libspl_winit.dylib` and `libspl_metal.dylib`.
  - Present on host: `/opt/homebrew/lib/libMoltenVK.dylib`, `/opt/homebrew/lib/libvulkan.dylib`, `/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`, `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome`, `/opt/homebrew/bin/cliclick`.
  - **Current Vulkan Gap in Worktree:** `build/sffi/libsimple_gpu_vulkan.dylib` is not staged yet (`scripts/build/build_simple_runtime_sffi.shs` builds it from `simple-runtime` with `--features runtime-symbol-table,vulkan`).
- **`sffi_vulkan.spl` (`src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`):**
  - Declares `rt_vulkan_*` externs (`:27-105`), `VulkanFfi` (`:340`), `GpuFfiMode` (`:341`), `loader_probe` (`:428`). Dynamic mode only probes `vkEnumerateInstanceVersion`; operational calls require `GpuFfiMode.Static` or the compiled `simple-runtime` Vulkan provider.
- **`VulkanBackend` (`src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`):**
  - `VulkanBackend.create` (`:594`), `init` (`:924`), `init_with_session` (`:998`), `mark_cpu_fallback` (`:1137`), `_draw_image_composite_native` (`:2004`), `_draw_image_native` (`:2213`), `draw_image` (`:2244`), `read_pixels_with_source` (`:2964`).
  - Enforces fail-closed provenance: `read_pixels_with_source` checks `cpu_fallback_used` and `completion_unknown`, returning `source == "device_readback"` only when genuinely computed and read back from device memory.
- **`SoftwareBackend` (`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`):**
  - `create()` (`:378`, defaults `native_simd_spans: false`), `create_cpu_simd()` (`:406`), `init` (`:416`), `clear` (`:460`), `draw_rect_filled` (`:482`), `draw_triangle_filled` (`:675`), `draw_text` (`:728`), `draw_image` (`:801`), `read_pixels_with_source` (`:929`), `draw_rect_blend` (`:1098`), `draw_image_blend` (`:1110`), `draw_blur_rect` (`:1297`), `indexed_fill` (`:1553`), `ensure_kernel_table` (`:1578`), `_sw_snapshot_buffer` (`:2442`).
  - **CPU Hotspots:** `SoftwareBackend.create()` defaults off SIMD spans; `_sw_snapshot_buffer` performs full-frame copies on `read_pixels_with_source`; `draw_blur_rect`, `draw_triangle_filled`, `indexed_fill`, and fallback `draw_image_blend` execute scalar Simple loops; `simple_web_html_layout_renderer_paint_raster.spl:2440` (`paint_tiled`, gated by `SIMPLE_WEB_TILE_PAINT` at `paint_tiles.spl:313`) needs consistent activation/dirty-rect culling, and `main.spl:117-123` + `window_state.spl:331` trigger redundant full-document layout passes.

---

## 4. Chrome Speed & Quality Compare (`test/05_perf/web_render_chrome/`)

- **`chrome_runner.spl` (`:1-149`):** Locates `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome` (`:34`), executes `--headless=new --window-size=3840,2160 --force-device-scale-factor=1 --run-all-compositor-stages-before-draw --virtual-time-budget=1000 --screenshot=...` (`:81-87`), verifies PNG IHDR width/height (`:62-68`) and SHA-256 (`:93`). Gap: `frame_ms_p50` and `frame_ms_p95` are hardcoded `0.0` (`:54`) because only process spawn wall time is measured (`first_frame_ms`).
- **`simple_runner.spl` (`:140-345`):** Runs CPU-only `simple_web_layout_render_html_software_result` (`:201, 212`), verifies non-background pixels (`:147`) and FNV-1a `pixel_hash` (`:171`), writes `simple_<fx>.json` (`:324`). Gaps: no `VulkanBackend` runner (`simple_web_layout_render_html_engine2d_result` at `simple_web_layout_engine2d_fast.spl:1323`), no PNG dump via `common.image.png_encode`, no decoded Chrome PNG comparison (`decode_png_to_argb`), per-stage timings (`parse_ms`..`present_ms`) are `0.0`.
- **`trace_normalizer.spl` (`:145-252`):** Leaves `pixel_hash_chrome` empty (`""`), uses exact hash equality (`pixel_match_pct = 0.0` on real runs at `:174-180`), and `main()` (`:251`) passes stale path `"test/perf/web_render_chrome"` instead of `"test/05_perf/web_render_chrome"`.
- **`report_spec.spl` (`:220-254`):** Uses inline synthetic fixtures (`simple_source = "synthetic"`, `chrome_source = "synthetic"`), ignoring measured JSON artifacts.
- **Reusable Diff Primitives:** `src/app/ui/chrome_showcase/pixel_diff.spl` (`diff_argb` with `TOLERANCE = 8`), `src/lib/common/ui/compare_view.spl` (`_cv_compute_visual_diff`), and `src/lib/nogc_sync_mut/ui/compare_view_host.spl` (`compare_view_inspect`).

---

## 5. HTTPS / TLS & Credential Isolation

- **Runtime TLS Stack:**
  - `src/compiler_rust/runtime/src/value/net_tls.rs:111-120` configures `rustls::ClientConfig` with `.with_safe_default_protocol_versions()` (`:115`) and `.with_platform_verifier()` (`:117`), enforcing chain, expiry, and SAN/CN verification via macOS Security.framework.
  - `src/runtime/runtime_https_openssl_core.c:95-105, 307-319, 368-405` enforces `TLS1_2_VERSION`, `SSL_VERIFY_PEER`, `X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS`, and `X509_V_OK`.
  - `src/lib/nogc_sync_mut/io/tls_sffi.spl:58-65` exposes `rt_tls_get_protocol_version`, `rt_tls_get_cipher_suite`, `rt_tls_get_negotiated_alpn`, and `rt_tls_is_handshake_complete`, while `TlsConnectionInfo` (`:92, 316`) hardcodes `peer_cert_subject: None`.
  - `src/lib/nogc_sync_mut/io/browser_net_runtime.spl:25-36` collapses all `rt_tls_client_connect*` failures into `"TLS connect failed"` / `"TLS address connect failed"`.
- **Simple-Side TLS Bugs & Gaps (`src/lib/gc_async_mut/gpu/browser_engine/net/tls.spl`, `fetch.spl`):**
  1. **TLS 1.2 False Rejection (`tls.spl:116, 170-177`, `fetch.spl:661`):** `default_tls_config()` sets `min_version: TlsVersion.Tls13`, and `TlsManager._handshake_target` (`tls.spl:116`) rejects any config with `min_version != TlsVersion.Tls13`, while `validated_negotiated_tls_version` (`:173-176`) supports `TlsVersion.Tls12` only when `min_version == TlsVersion.Tls12`. Thus valid TLS 1.2 servers are rejected post-handshake! Fix: accept `TlsVersion.Tls12` and `TlsVersion.Tls13` (TLS >= 1.2), hard-reject TLS < 1.2 (`SSLv3`, `TLSv1.0`, `TLSv1.1`, unknown).
  2. **Hardcoded Cipher & Unchecked Handshake/Subject (`tls.spl:136, 161, 246-251`):** `TlsConnection.cipher` uses `default_cipher(version)` instead of querying `rt_tls_get_cipher_suite`, and `rt_tls_is_handshake_complete` is never queried. Also `verify_certificate` (`:179-203`) and `browser_system_ca_bundle_paths` (`browser_trust_store.spl:7`) are not wired to FFI telemetry.
  3. **Missing `401` / `WWW-Authenticate` Origin Isolation (`h1_client.spl:956`, `fetch.spl:353-372, 484-501`, `page_loader.spl:70-71`):** No `WWW-Authenticate` parsing or `(origin, realm)` auth cache exists. `fetch.spl:484-496` uses `Origin.from_url` rather than `origin_policy.origin_from_url_text` / `same_origin` (`origin_policy.spl:229, 283`) and strips only `authorization` + `cookie` (omitting `proxy-authorization`). `browser_session.spl:3293` (`_cookie_credentials_allow`) and `:4210, 4521` (`not browser_session_is_loopback_http(next_url)`) have permissive edge cases.
  4. **Missing `BrowserSecurityBadge` (`src/app/browser/`):** Chrome renders no distinction between `VerifiedHttps`, `LoopbackHttp`, `InsecureHttp`, and `BlockedInvalidCertificate`.

---

## 6. JS & SimpleScript Engines, Sandbox & Fuel Bounds

- **Production `BrowserSession` JS Pipeline:**
  - Extraction: `browser_document_resource_plan` (`browser_session_html.spl:411`), scheduling via `_advance_script_loading` (`browser_session_loading.spl:1092`).
  - Engine: `BrowserRuntimeState` (`browser_session.spl:784`) creates `JsRuntime.new_browser(logger)` (`src/lib/nogc_sync_mut/js/engine/runtime.spl:140-146`), which sets `interpreter.node_compat_enabled = false`.
- **Production SimpleScript Pipeline:**
  - `_execute_simple_script` (`browser_session_loading.spl:397-654`) interprets a closed, safe DSL (`title`, `body_text`, `body_html`, `style_html`, `callback`, `timeout`, `interval`, `animation_frame`, `cancel_timer`, `simple2d.*`, `simple3d.*`, constrained `dom_vm`). Zero `rt_file_*`, `rt_process_*`, or `rt_env_*` exposure.
- **Compatibility `script/` Runner (`src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl`):**
  - `run_script` / `run_script_file` (`:470-485`) fail closed (`SIMPLE_SCRIPT_HOST_DENIED` at `:51`).
  - **Gap:** `run_script_with_type` (`:148`) and `run_page_scripts*` (`:460, 467`) call `js_runtime_with_default_logger(...)` -> `JsRuntime.new`, leaving `node_compat_enabled = true`!
- **Three Concrete JS Sandbox & Infinite-Loop Vulnerabilities:**
  1. **Unchecked `NATIVE_NODE_OS_*` Dispatch (`src/lib/nogc_sync_mut/js/engine/interpreter_native.spl:521-534`):** Unlike `NATIVE_NODE_PROCESS_*` (`:507-520`, guarded by `if not self.node_compat_enabled`), `NATIVE_NODE_OS_{PLATFORM,ARCH,TYPE,RELEASE,HOMEDIR,TMPDIR,ENDIANNESS}` (`:521-534`) dispatch unconditionally (`os_homedir` at `src/lib/nogc_sync_mut/js/node/os_module.spl:14` calls `env_get("HOME")`). All `NATIVE_NODE_*` handlers (OS, FS, ChildProcess, Net, HTTP) MUST fail closed when `not self.node_compat_enabled`.
  2. **`_eval_browser_host_fast_path` Leakage Risk (`runtime.spl:156-160, 303+`):** When `node_compat_enabled == false`, `JsRuntime.eval` still enters `_eval_browser_host_fast_path` whenever `source` avoids `"require"`, `"process"`, `"Buffer"` substrings. Fast-path must be gated cleanly so capability emulation never runs in browser mode.
  3. **Silent Infinite-Loop Truncation (`interpreter_eval.spl:23-30`, `interpreter_exec.spl:177-305`, `interpreter_types.spl:13`, `interpreter_async.spl:86,93`):**
     - `MAX_SCRIPT_EXECUTION_STEPS = 100000` (`interpreter_types.spl:13`).
     - When `execution_steps_remaining <= 0` (`interpreter_eval.spl:24-29`), it logs a warning and returns `Ok(JsValue.Undefined)` with `control_return = true` rather than returning `Err(...)`!
     - `exec_do_while` (`interpreter_exec.spl:177-207`), `exec_while` (`:235-266`), and `exec_for` (`:270-305`) hit `max_iterations = 100000`, log a warning, and return `Ok(result)`!
     - Furthermore, `execute` (`interpreter_exec.spl:38`) and timer callbacks (`interpreter_async.spl:86, 93`) reset `execution_steps_remaining = MAX_SCRIPT_EXECUTION_STEPS` without any cumulative wall-clock budget.
     - Both JS (`while(true){}`) and SimpleScript (`_execute_simple_script` statement/timer caps) MUST fail closed with explicit `Err` (`execution_limit_hit` / `ScriptTimeoutError`) and preserve `browser_session_runtime.spl:1592-1676` atomic rollback.
- **Benchmarking Gap:** `console_api.spl:82-120` uses dummy `0` timestamps (`performance.now()` absent). Host benchmarks must wrap `JsRuntime.new_browser()` and `BrowserSession._execute_simple_script()` with real `std.io_runtime.time_now_unix_micros()`, >=15 warm iterations after warmup, emitting `.sdn` + optional `--json`.
