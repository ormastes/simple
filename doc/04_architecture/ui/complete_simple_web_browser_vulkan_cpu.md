<!-- codex-design -->
# Architecture: Complete Simple Web Browser (Pure-Simple Web + GUI + Vulkan/CPU + Security + Scripts)

**Status:** Phase 1 Architecture Baseline (`2026-11-30`)
**Authoritative Guide:** [simple_web_browser_fable_guide.md](../../07_guide/app/simple_web_browser_fable_guide.md)
**Local Research:** [complete_simple_web_browser_vulkan_cpu.md](../../01_research/local/complete_simple_web_browser_vulkan_cpu.md)

---

## 1. Architectural Overview & Non-Electron Stack

The Complete Simple Web Browser is a 100% Pure-Simple hosted desktop application (`bin/simple browser` / native `simple_browser`) built over four in-tree layers with **zero** Electron, Node.js, `npm`/`npx`, or embedded Chromium engine dependencies:

```
+------------------------------------------------------------------------------+
| Layer 4: Browser App Shell & Event Loop (src/app/browser/)                   |
|   main.spl -> interactive_shell.spl -> navigation_controller.spl             |
|            -> bookmark_store.spl    -> https_credential_guard.spl            |
|            -> render_adapter.spl    -> render_lane.spl / page_loader.spl     |
|   window bridge ONLY: gui_window.spl (ISOLATED from web & browser_engine)    |
+---------------------------+------------------------------+-------------------+
                            | [u32] ARGB frame +           | BrowserSession +
                            | nominal BrowserWindowEvent   | DOM/CSS/JS/Net
                            v                              v
+--------------------------------------+  +------------------------------------+
| Layer 3W: Native Window Facade       |  | Layer 3E: Pure-Simple Web Engine   |
|   src/lib/nogc_sync_mut/ui/          |  |   src/lib/gc_async_mut/web/        |
|   gui_renderer.spl                   |  |     BrowserSession (single truth)  |
|   -> dynload build/sffi/             |  |   src/lib/gc_async_mut/gpu/        |
|      libspl_winit.dylib              |  |     browser_engine/ (DOM/CSS/Net/  |
+--------------------------------------+  |     TLS/OriginPolicy/SimpleScript) |
                                          |   src/lib/nogc_sync_mut/js/engine/ |
                                          |     JsRuntime.new_browser()        |
                                          +-----------------+------------------+
                                                            |
                                                            v
                                          +------------------------------------+
                                          | Layer 2: Pure-Simple 2D & TLS SFFI |
                                          |   engine2d/VulkanBackend (MoltenVK)|
                                          |   engine2d/SoftwareBackend (CPU)   |
                                          |   io/tls_sffi.spl (rustls 0.23)    |
                                          +------------------------------------+
```

---

## 2. Load-Bearing `gui_window.spl` Engine-Isolation Boundary

As verified in `src/app/browser/gui_window.spl:58-63` and `doc/08_tracking/bug/gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`, `gui_window.spl` imports `GuiRenderer` (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`), which holds raw `DynLib` / `spl_winit` SFFI bindings. Any call to `browser_engine` or `BrowserSession` from inside `gui_window.spl` triggers silent JIT lowering fallback across the entire call tree (~10-50x slowdown).

**Architectural Invariant:**
1. `gui_window.spl` imports ONLY `nogc_sync_mut.ui.gui_renderer` and `nogc_sync_mut.src.time`.
2. `gui_window.spl` translates raw `GuiWindowEvent` records (`GUI_EVT_CLOSE`, `GUI_EVT_RESIZED`, `GUI_EVT_MOUSE_BUTTON`, `GUI_EVT_MOUSE_MOVED`, `GUI_EVT_MOUSE_WHEEL`, `GUI_EVT_KEYBOARD`, `GUI_EVT_TEXT_INPUT`) into nominal `BrowserWindowEvent` structs/enums (`BrowserWindowEventKind`, `BrowserModifiers`) and returns them to `main.spl` / `interactive_shell.spl`.
3. `gui_window.spl` never parses HTML, never calls `BrowserSession`, never hits `Engine2D`, and never touches disk/network; it solely polls events and blits caller-supplied `[u32]` ARGB pixel arrays via `GuiRenderer.present_argb_u32`.
4. Note on existing `src/app/browser/window_state.spl`: `window_state.spl` remains render-free and will either delegate state/navigation to `navigation_controller.spl` (`BrowserSession`) or serve as the focused viewport scroll/key helper in Phase 2 integration without touching `gui_window.spl`'s isolation rule.

---

## 3. Single Authoritative State Owner & Navigation/Bookmarks Architecture

1. **`BrowserSession` as Sole Tab Truth:**
   `navigation_controller.spl` holds a persistent `BrowserSession` (`src/lib/gc_async_mut/web/browser_session.spl:2969`), replacing per-frame throwaway sessions (`render_adapter.spl:272`) and standalone URL strings (`main.spl:109`).
   - `Go`, `Back`, `Forward`, `Refresh`/`Stop`, `AddressInput` draft edits (`address_draft`), and `Favorite` toggles execute against `BrowserSession` + `UiAccessSnapshot` IDs (`"address"`, `"go"`, `"back"`, `"forward"`, `"reload"`, `"stop"`, `"favorite"`, `"bookmark_*"`).
   - Top-level navigation and anchor/link activation enforce `simple://home`, `http://`, and `https://` strictly (`page_loader.spl:42-48` + `normalize_network_navigation_url` at `browser_session_url.spl:209`), preventing `normalize_browser_url`'s `file://` or silent search-rewrite escape.
2. **Unified Chrome Geometry & Hit-Testing:**
   `interactive_shell.spl` computes a single `BrowserChromeLayout` (`BrowserChromeRect` table) per `(viewport_width, viewport_height, bookmarks)` and passes it to both:
   - the chrome pixel painter (rendering Back, Forward, Refresh/Stop, SecurityBadge, editable AddressInput with caret/focus border, Go, Bookmark toggle, Bookmarks bar entries, and ContentViewport), and
   - pointer hit-testing (`ChromeHitTarget`).
   Painted coordinates and clickable regions can never diverge.
3. **Bookmarks Storage (`bookmarks.sdn` Default + Explicit JSON Option):**
   `bookmark_store.spl` reads/writes `<profile_dir>/bookmarks.sdn` via `std.common.sdn` (`sdn_encode_canonical` / `parse`), synced with `BrowserSession.bookmark_snapshot()` / `load_bookmark_snapshot()` (`browser_session.spl:4875, 4881`).
   - Atomic writes: write temporary sibling file, flush, rename.
   - Corrupt SDN files fail closed (`BookmarkStoreStatus.CorruptFile`) without truncating user data.
   - JSON is strictly opt-in (`--export-bookmarks-json`, `--import-bookmarks-json`) via `std.common.json`.

---

## 4. Network Security, TLS >= 1.2 & Origin Credential Architecture

1. **TLS >= 1.2 Verification Chain (`net/tls.spl` + `https_credential_guard.spl`):**
   - `TlsManager` (`net/tls.spl`) admits negotiated `TlsVersion.Tls12` and `TlsVersion.Tls13` (resolving the `min_version != TlsVersion.Tls13` false-rejection bug at `tls.spl:116`) while hard-rejecting TLS 1.0, TLS 1.1, SSLv3, or incomplete handshakes.
   - Post-connect verification queries `browser_tls_protocol(handle)` (`rt_tls_get_protocol_version`) after `SSL_connect == 1` + `X509_V_OK` + peer certificate check in `browser_tls_connect*`, failing closed on empty/TLS < 1.2 metadata before reading HTTP content.
   - `verify_peer` cannot be disabled in browser flows; certificate chain, SAN/CN hostname, and expiry failures abort before HTTP transmission and return typed `TlsFailureKind`.
2. **Browser Security Badge State Machine:**
   `https_credential_guard.spl` computes `BrowserSecurityBadge` (`VerifiedHttps`, `LoopbackHttp`, `InsecureHttp`, `BlockedInvalidCertificate`) for every navigation commit or failure:
   - `BlockedInvalidCertificate` displays a browser-owned error page/badge (zero origin HTML/JS evaluated) and clears pending credentials.
   - `InsecureHttp` denies `Secure`/`__Secure-`/`__Host-` cookies and secure-only contexts.
   - `LoopbackHttp` (`127.0.0.1`, `localhost`, `::1`, `[::1]`) stays visually distinct from `VerifiedHttps`.
3. **Origin-Keyed `401` / Redirect / Cookie Isolation:**
   - `401` / `WWW-Authenticate` credentials are keyed strictly by `(origin_tuple, realm)` using `origin_policy.origin_from_url_text` / `same_origin` (`origin_policy.spl:229, 283`), never shared across ports/schemes or subresources (`<img>`, `<link>`, `<script>`).
   - Cross-origin redirects strip `Authorization`, `Proxy-Authorization`, `Cookie`, and `Cookie2`; `https:// -> http://` downgrades fail closed when credentials or secure navigation are active (`fetch.spl:361, 495`).

---

## 5. JS & SimpleScript Sandbox, Fuel Bounds & Performance Architecture

1. **Zero Ambient Host Capabilities:**
   - All browser JS execution enters `JsRuntime.new_browser(logger)` (`runtime.spl:140`, `node_compat_enabled = false`), including `script/script_runner.spl` (`:148, 460, 467`).
   - `interpreter_native.spl` guards **every** `NATIVE_NODE_*` category (`OS_*` at `:521-534`, `FS_*`, `CHILD_PROCESS_*`, `NET_*`, `HTTP_*`, `PROCESS_*`, `REQUIRE`) on `if not self.node_compat_enabled`.
   - `JsRuntime.eval()` bypasses `_eval_browser_host_fast_path` (`runtime.spl:158-160`) whenever host/capability identifiers or browser isolation applies.
   - `_execute_simple_script` (`browser_session_loading.spl:397`) exposes only the constrained page DSL + sandboxed `dom_vm`; `script_runner.run_script` fails closed (`SIMPLE_SCRIPT_HOST_DENIED`).
2. **Bounded Step/Loop/Wall-Clock Execution:**
   - Exhausting `execution_steps_remaining` (`interpreter_eval.spl:24`) or loop `max_iterations` (`interpreter_exec.spl:177-305`) or exceeding wall-clock budget returns explicit `Err(...)` (`execution_limit_hit` / `ScriptTimeoutError`) rather than silently returning `Ok(Undefined)`.
   - `BrowserSession.eval_script` / `advance_time` (`browser_session_runtime.spl:1592-1676`) rolls back DOM/runtime/cookie/history mutations atomically on any script error, CSP violation, or fuel exhaustion.
3. **Benchmarking Boundary:**
   `script_security_perf.spl` wraps `JsRuntime.new_browser()` and `BrowserSession._execute_simple_script()` with real `time_now_unix_micros()`, runs warmup + >=15 measured iterations, and outputs `p50_us`, `p95_us`, step counts, and sandbox pass/fail assertions to `.sdn` (plus explicit `--json`).

---

## 6. Rendering Backends, Hot Paths & Chrome Comparison Architecture

1. **Backend Selection & Fail-Closed Provenance (`--backend=vulkan|cpu|auto`):**
   - **Vulkan Path:** Uses `Engine2D` / `VulkanBackend` (`backend_vulkan.spl`) via MoltenVK (`VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`) and staged `build/sffi/libsimple_gpu_vulkan.dylib`. Emits `"vulkan"` ONLY when `init` succeeds, `readback.source == "device_readback"`, `render_degraded == false`, and pixel length matches `width * height`.
   - **CPU Fast Path:** Uses `SoftwareBackend` (`backend_software.spl`), keeping `paint_tiled` (`simple_web_html_layout_renderer_paint_raster.spl:2440`), native SIMD/span fills, retained framebuffer reuse (avoiding per-op `_sw_snapshot_buffer` full copies where safe), single-pass layout+paint per navigation/resize (eliminating `main.spl:117-123`'s double layout and `window_state.spl:331`'s per-hover re-layout), and interactive window sizing (`1280x800` / `900x760` interactive default while supporting `3840x2160` 4K compare/audit).
2. **Startup & Invalidation:**
   - Parse/cascade/layout caches stay valid across cursor moves, address-bar typing, and vertical scrolling (`scroll_y`); only dirty chrome rects or scrolled viewport tiles repaint.
   - Page loads invalidate DOM/Style/`HitIndex` and recompute `BrowserSecurityBadge`.
3. **Vulkan + CPU vs Google Chrome Harness (`vulkan_cpu_chrome_bench.spl` + `run-simple-browser-vulkan-cpu-chrome-compare.shs`):**
   - Runs identical HTML/CSS fixtures at matched logical viewport (`1.0` scale) across CPU `SoftwareBackend`, `VulkanBackend` (`device_readback`), and `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome --headless=new`.
   - Separates process wall time from warm in-process frame `p50_ms` / `p95_ms`, decodes Chrome PNGs (`decode_png_to_argb`), computes exact pixel match %, tolerance match %, mean channel delta, RMSE, PSNR, non-blank coverage, and PNG SHA-256 digests into `doc/08_tracking/perf/simple_browser_vulkan_cpu_chrome_compare.sdn` (with `--json` export) and side-by-side comparison PNGs.

---

## 7. NFR & Verification Targets

- **Zero Electron/Node/Synthetic Leakage:** `source == "measured"` required for all emitted perf/compare `.sdn` reports.
- **Vulkan GPU Boundary Audit:** `check-web-vulkan-gpu-boundary-audit.shs` passes with `host_pixel_iterations == 0`, `readbacks <= 1`, `submits <= 1`, `frames >= 1`.
- **Script Fuel Bounds:** `while(true){}` in JS and runaway SimpleScript abort deterministically with explicit `Err` well under 500 ms.
- **Live macOS Interactive Window Proof (Phase 2):** Native `simple_browser` opens via temporary `.app`, accepts real mouse clicks + keyboard typing (`cliclick` + `osascript`), navigates, bookmarks to `bookmarks.sdn`, goes Back/Refreshes, and produces real `screencapture` PNGs (`simple_browser_vulkan_live_before.png`, `simple_browser_vulkan_live_after.png`, `simple_browser_cpu_live_after.png`).
- **Repository Guards:** 0 primitive API additions (`check-primitive-api-added.shs`), 0 direct env/process runtime leaks (`direct-env-runtime-guard.shs`), 0 `.spl` specs under `doc/06_spec`.
- **Requirement Traceability:** `REQ-001`..`REQ-010` (defined in [Detail Design §7](../../05_design/ui/complete_simple_web_browser_vulkan_cpu.md)) map directly to `test/03_system/app/browser/feature/complete_simple_web_browser_spec.spl` and `doc/06_spec/03_system/app/browser/feature/complete_simple_web_browser_spec.md`.
