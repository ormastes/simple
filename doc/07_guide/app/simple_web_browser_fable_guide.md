# Simple Web Browser — Fable Architecture, Security & Honesty Guide

Status: Authoritative Contract for `src/app/browser/` and Browser Engine / Web / Engine2D Lanes (`B1`, `B2`, `B3`)
Audience: Browser App, Security, Renderer, and Verification Engineers

This guide defines non-negotiable architectural, security, performance, honesty, and repository-gate rules for the Simple Web Browser (`bin/simple browser` -> `src/app/browser/`). Every lane (`B1: Shell/Nav/Bookmarks`, `B2: HTTPS/JS/SimpleScript Security & Perf`, `B3: Vulkan/CPU/Chrome Compare`) MUST satisfy all shared invariants and its lane-specific contract.

---

## 1. Pure-Simple Non-Electron Stack & Fail-Closed Honesty

### 1.1 Canonical Pure-Simple Stack (Zero External JS / Electron Runtimes)
The Simple Web Browser runs strictly on the in-tree Pure-Simple stack:
- **Browser App Shell (`src/app/browser/`):** `main.spl`, `gui_window.spl`, `window_state.spl`, `render_adapter.spl`, `render_lane.spl`, `page_loader.spl`, `subresource_pump.spl`, `sandbox_render.spl`, `sandbox_routing.spl`, `sandbox_status.spl`.
- **Browser Session & DOM/CSS/JS State (`src/lib/gc_async_mut/web/`):** `BrowserSession` (`browser_session.spl`, `browser_session_url.spl`, `browser_session_context.spl`, `browser_session_ui_access.spl`, `browser_session_runtime.spl`, `browser_session_loading.spl`).
- **Browser Engine & Network/Security (`src/lib/gc_async_mut/gpu/browser_engine/`):** `SimpleWebRenderer`, `simple_web_layout_engine2d_*`, `FetchEngine` (`net/fetch.spl`), `TlsManager` (`net/tls.spl`), `origin_policy.spl`, `cookie_policy.spl`, `cors.spl`, `permission_policy.spl`, `script/`.
- **2D Rendering (`src/lib/gc_async_mut/gpu/engine2d/`):** `Engine2D`, `VulkanBackend` (`backend_vulkan.spl`), `SoftwareBackend` (`backend_software.spl`).
- **Native Windowing (`src/lib/nogc_sync_mut/ui/gui_renderer.spl`):** `GuiRenderer` over `libspl_winit` (`present_argb_u32`).

**Strictly Forbidden:**
1. **ZERO Electron, Node.js, `npm`/`npx`, Chromium-as-engine embedding, or external script runners** in browser execution paths. (Real `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome` is permitted *only* as an external out-of-process reference oracle in offline parity/benchmark harnesses.)
2. **ZERO synthetic, placeholder, hardcoded, or jitter-fabricated timings, hashes, or parity ratios** (`test/05_perf/web_render_chrome/report_spec.spl` and `perf_chrome_runner.spl` carry explicit `source = "synthetic"` warnings and MUST NOT be reported as measured).
3. **ZERO Rust-seed-only execution defaults** for finished tooling (`bin/release/<triple>/simple` — e.g. `bin/release/aarch64-apple-darwin/simple` on Apple Silicon macOS — or AOT `native-build` binaries are the canonical self-hosted runtime).

### 1.2 Load-Bearing `src/app/browser/gui_window.spl` Isolation Rule
- `src/app/browser/gui_window.spl` imports `nogc_sync_mut.ui.gui_renderer` (`GuiRenderer`).
- As documented in `gui_window.spl:58-63,136-139`, `render_adapter.spl:292-295`, and `doc/08_tracking/bug/gui_window_caller_frame_silent_interp_fallback_2026-08-06.md`, calling `browser_engine` / `simple_web_*` / `BrowserSession` layout or paint functions **from inside `gui_window.spl`** triggers whole-module JIT lowering fallback and silently drops the browser render tree into the tree-walk interpreter (~10-50x slowdown).
- **Mandatory Rule:** `gui_window.spl` MUST NEVER import or invoke `std.gc_async_mut.gpu.browser_engine.*` or `std.gc_async_mut.web.*`. It owns ONLY window creation, resize debouncing, raw `GuiEvent` polling/translation into nominal window event structs/enums, and blitting caller-supplied `[u32]` ARGB buffers via `GuiRenderer`. All `BrowserSession`, `page_loader`, layout, paint, and navigation loops live in `main.spl` or a separate non-`GuiRenderer` controller module.

### 1.3 Fail-Closed Vulkan Provenance & Host Verification
- On macOS, Vulkan runs via MoltenVK using:
  `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json`
- **Provenance Rule (`render_lane.spl:98-128`, `simple_web_layout_engine2d_fast.spl:1323`):**
  - Report `"vulkan"` **ONLY IF AND ONLY WHEN**:
    1. `VulkanBackend.init(...)` succeeded, AND
    2. `read_pixels_with_source()` returned `source == "device_readback"`, AND
    3. `render_degraded == false` (`lane_demoted == false`), AND
    4. Returned pixel count equals `width * height` and is non-empty.
  - Otherwise, fall back / demote cleanly and report `"software"` or `"cpu"` honestly with an explicit `fallback_reason`. Never stamp `"vulkan"` on `cpu_fallback`, `software`, or truncated/empty buffers.
- **Chrome Reference Verification:** Real Chrome benchmark/comparison runs MUST invoke `/Applications/Google Chrome.app/Contents/MacOS/Google Chrome`, produce non-empty `.png` output whose IHDR width & height match the requested viewport, record real file SHA-256 digests and real wall-clock timestamps (`time_now_unix_micros()`), and fail closed to `BLOCKED`/`FAIL` if the PNG is absent or invalid.

---

## 2. Primitive Browser Feature Contract (Lane B1: Shell / Navigation / Bookmarks)

### 2.1 Single Authoritative State Owner
`BrowserSession` (`src/lib/gc_async_mut/web/browser_session.spl`, `browser_session_url.spl`, `browser_session_ui_access.spl`) is the sole owner of browser tab/navigation state. Do NOT duplicate URL/history/bookmark truth inside `gui_window.spl` or HTML-only strings.

Required controls and their exact bindings to `BrowserSession` + `UiAccessSnapshot`:

| Control | Canonical `UiAccessSnapshot` ID | `BrowserSession` Action / Field | Required State Transition |
|---|---|---|---|
| **Address Input** | `"address"` | `address_draft`, `browser_address_update()`, `browser_address_backspace()`, `activate_address()` | Editable text buffer; reflects `current_url` when unfocused/committed; edits ONLY modify `address_draft` until submit; `Escape` restores `current_url`. |
| **Go** | `"go"` | `activate_address()` -> `normalize_network_navigation_url()` -> `page_loader` | Validates scheme (`http://`, `https://`, `simple://home`), updates `current_url`, pushes history, starts network navigation (`Loading`), updates chrome & content. |
| **Back** | `"back"` | `go_back()` (`can_go_back`) | Enabled iff `history_index > 0`; moves `history_index - 1`, restores/loads target URL without wiping forward stack until a new forward navigation commits. No-op when disabled. |
| **Forward** | `"forward"` | `go_forward()` (`can_go_forward`) | Enabled iff `history_index + 1 < history_urls.len()`; moves `history_index + 1` and navigates. No-op when disabled. |
| **Refresh / Stop** | `"reload"` / `"stop"` | `reload()` / `stop_loading()` | While loading: acts as Stop (`stop_loading()`, aborts pending/inflight pump). When idle: reloads `current_url` cleanly (re-applying security & cache rules). |
| **Bookmark Toggle** | `"favorite"` | `try_add_favorite()` / `remove_favorite()` (`favorite_links`) | Toggles bookmark state for current valid URL+title, updates `"bookmark_{rev}_{idx}"` nodes, immediately flushes `bookmarks.sdn`. |

**Critical URL Normalization Rule:**
- Note that `normalize_browser_url()` in `browser_session_url.spl:165-182` turns arbitrary words into `https://search.example.com/...` and leading `/` into `file://...`, while `browser_resolve_relative_url()` in `window_state.spl:194-198` still allows `file://`.
- For `src/app/browser/`, top-level address-bar input and clicked links MUST pass through strict scheme validation (`normalize_network_navigation_url` + `page_loader.spl` scheme check): allow ONLY `simple://home`, `http://`, and `https://`. Bare `host[:port][/path]` defaults explicitly to `https://` or explicit error/search policy without silently executing `file://`, `javascript:`, `data:`, `blob:`, `ftp:`, `ws:`, or `wss:`.

### 2.2 Chrome Hit-Testing, Focus, Keyboard & Mouse Contract
`GuiRenderer` emits `GUI_EVT_CLOSE (3)`, `GUI_EVT_RESIZED (1)`, `GUI_EVT_KEYBOARD (10)`, `GUI_EVT_TEXT_INPUT (11)`, `GUI_EVT_MOUSE_BUTTON (20)`, `GUI_EVT_MOUSE_MOVED (21)`, `GUI_EVT_MOUSE_WHEEL (22)` (`src/lib/nogc_sync_mut/ui/gui_renderer.spl:68-79`). Today `gui_window.spl` drops `GUI_EVT_TEXT_INPUT` and key modifier bits (`ev.mods`), while `render_adapter.spl:430-448` emits non-interactive HTML chrome `<span>`s only for HTML mode and `main.spl` `--open` renders page content with zero chrome toolbar. B1 MUST close this gap cleanly while preserving `gui_window.spl` isolation:

1. **Nominal Window Event Bridge (inside `gui_window.spl`):**
   - Expose raw events from `gui_window.spl` via nominal types (`BrowserWindowEvent`, `BrowserWindowEventKind` enum, `BrowserModifiers`, `BrowserMouseButton`) carrying `text_ch`, `keycode`, `scancode`, pointer `(x, y)`, wheel `dy`, and modifiers — zero `browser_engine` or `web` imports in `gui_window.spl`.
2. **Chrome Geometry & Hit-Testing (outside `gui_window.spl`):**
   - Maintain an explicit nominal layout model `BrowserChromeLayout` (`toolbar_rect`, `back_rect`, `forward_rect`, `refresh_rect`, `security_badge_rect`, `address_rect`, `go_rect`, `bookmark_rect`, `bookmarks_bar_rect`, `bookmark_item_rects`, `content_rect`) shared between chrome painting and pointer hit-testing so painted bounds and clickable hit rects NEVER drift.
   - Define `ChromeHitTarget` enum: `BackButton`, `ForwardButton`, `RefreshStopButton`, `SecurityBadge`, `AddressInput`, `GoButton`, `BookmarkButton`, `BookmarkEntry(index: i32)`, `ContentViewport`, `None`.
3. **Focus & Input State Machine (`BrowserFocusTarget` enum: `AddressInput`, `ChromeControl`, `PageContent`):**
   - **Mouse Down/Click:**
     - Left-click inside `AddressInput` -> focus `AddressInput`, select/place caret in `address_draft`, mark chrome dirty.
     - Left-click on `BackButton` / `ForwardButton` / `RefreshStopButton` / `GoButton` / `BookmarkButton` / `BookmarkEntry` -> unfocus `AddressInput` (unless `GoButton`), invoke corresponding `BrowserSession` action / bookmark navigation. Left-clicking `SecurityBadge` toggles/displays exact certificate/TLS/origin summary.
     - Left-click inside `ContentViewport` -> unfocus `AddressInput`, restore `address_draft` if not submitted, map `(x - content_rect.x, y - content_rect.y + scroll_y)` to `BrowserSession` DOM link/control hit-test.
   - **Mouse Wheel:** Scroll `ContentViewport` vertically (clamped `[0, max_scroll_y]`), mark content dirty.
   - **Keyboard:**
     - When `AddressInput` is focused: printable characters (`GUI_EVT_TEXT_INPUT` / shifted keymap fallback) append/edit `address_draft`; `Backspace`/`Delete` edit via `browser_address_backspace()`; `Enter`/`Return` executes `Go`; `Escape` reverts `address_draft = current_url` and blurs focus (do NOT close window when `AddressInput` is focused!).
     - Global shortcuts (all focus states): `Cmd/Ctrl + L` focuses `AddressInput`; `Cmd/Ctrl + R` or `F5` reloads; `Alt + Left` or `Cmd + [` navigates `Back`; `Alt + Right` or `Cmd + ]` navigates `Forward`; `Cmd/Ctrl + D` toggles `Bookmark`; `Tab` cycles focus (`AddressInput` -> `GoButton` -> `BookmarkButton` -> `PageContent`).
   - Any action that changes URL, draft text, history enabled flags, bookmark list, or security badge MUST re-render chrome immediately on the next frame (stale chrome state is a bug).

### 2.3 Bookmarks Persistence Contract (`bookmarks.sdn` Default + Explicit JSON Option)
- **Do NOT reuse SQLite (`src/os/hosted/browser_profile_store.spl`)** as B1's default browser bookmark store.
- **Canonical State:** Reuse `BrowserBookmark` / `BrowserBookmarkSnapshot` via `BrowserSession.bookmark_snapshot()` (`browser_session.spl:4875`) and `load_bookmark_snapshot()` (`browser_session.spl:4881`).
- **Default Storage Format (SDN):**
  - Path: `<profile_dir>/bookmarks.sdn` (configurable cleanly via typed config struct or `--bookmarks-file`, never bypassing `app.io.*` env/fs facades).
  - Encoder/Parser: `std.common.sdn.encode.sdn_encode_canonical` (`encode.spl:28`) and `std.common.sdn.parser.parse` (`parser.spl:32`).
  - Schema fields per bookmark: `schema_version` (integer, `1`), entries carrying `url`, `title`, `created_at_unix_ms` (plus deterministic ordering).
  - Atomic save: write temporary file in same directory, flush, rename over `bookmarks.sdn` (never truncate-in-place before valid serialization).
  - Corrupt `bookmarks.sdn`: fail closed with explicit error diagnostic (`BookmarkStoreStatus.CorruptFile`) — do NOT silently overwrite corrupt user data with an empty file. Absent file initializes empty bookmark set cleanly.
- **Explicit JSON Export/Import Option:**
  - Provide explicit opt-in CLI/API functions `export_bookmarks_json` / `import_bookmarks_json` (e.g. `--export-bookmarks-json=<path>`, `--import-bookmarks-json=<path>`) using `std.common.json`. Never make JSON the silent default.

---

## 3. HTTPS Server Credential Check & Browser Security Contract (Lane B2)

### 3.1 Fail-Closed TLS Verification (`net/tls.spl`, `tls_sffi.spl`, `net_tls.rs`)
The underlying runtime (`src/compiler_rust/runtime/src/value/net_tls.rs:111-125`) builds `rustls::ClientConfig` (rustls 0.23 + `ring`) with:
- `.with_safe_default_protocol_versions()` (TLS 1.2 & TLS 1.3 only — SSL3, TLS 1.0, TLS 1.1 disabled), and
- `.with_platform_verifier()` (system root store including macOS Security.framework, full certificate chain validation, certificate expiry `notBefore`/`notAfter` check, and SAN/CN hostname validation against `ServerName`).

**Mandatory Fixes & Rules in Simple TLS Layer (`src/lib/gc_async_mut/gpu/browser_engine/net/tls.spl`, `tls_sffi.spl`, `browser_trust_store.spl`):**
1. **Accept TLS >= 1.2 (Fix Tls13-Only Bug):** `tls.spl:116,153-177` currently forces `min_version == TlsVersion.Tls13` and errors on TLS 1.2 even though `validated_negotiated_tls_version` (`tls.spl:170-177`) supports `TlsVersion.Tls12`. Update default config & `_handshake_target` to require **TLS >= 1.2** (`Tls12` or `Tls13`), while **hard-rejecting** TLS 1.0, TLS 1.1, SSLv3, or unknown versions.
2. **Real Handshake & Telemetry (No Dummy Pass):** Query `rt_tls_is_handshake_complete(conn)`, `rt_tls_get_protocol_version(conn)`, and `rt_tls_get_cipher_suite(conn)` via `tls_sffi.spl:58-65` after `rt_tls_client_connect_address_with_sni_timeout`; verify peer `verify_peer == true` ALWAYS (never bypass verification flags in browser navigation), and ensure `browser_trust_store.spl` recognizes macOS/BSD/Linux trust paths cleanly alongside platform verifier.
3. **Fail-Closed Rejection:** Untrusted root/self-signed cert, incomplete/broken chain, expired/not-yet-valid cert, SAN/CN hostname mismatch, or protocol `< TLS 1.2` MUST abort the connection *before* HTTP request transmission or response body delivery, and surface a typed `TlsFailureKind` (`UntrustedIssuer`, `HostnameMismatch`, `ExpiredOrNotYetValid`, `WeakProtocolVersion`, `ChainInvalid`, `HandshakeTimeout`, `ConnectError`).

### 3.2 Browser Security Badge State Machine
Every committed navigation and chrome render MUST compute and display the exact nominal enum `BrowserSecurityBadge`:

```simple
pub enum BrowserSecurityBadge:
    VerifiedHttps
    LoopbackHttp
    InsecureHttp
    BlockedInvalidCertificate
```

- `VerifiedHttps`: Scheme is `https`, TLS handshake completed, `rt_tls_is_handshake_complete == true`, protocol in `{TLSv1.2, TLSv1.3}`, platform certificate verification succeeded (chain + SAN/CN + expiry).
- `LoopbackHttp`: Scheme is `http` and `browser_session_is_loopback_http(url)` is true (`127.0.0.1`, `localhost`, `::1`, `[::1]`). Note: keep distinct from `VerifiedHttps` in UI text/icon.
- `InsecureHttp`: Non-loopback `http://` (unencrypted). Secure-only cookies (`Secure`, `__Secure-`, `__Host-`) and secure-only contexts MUST be denied (`browser_session_is_secure_context == false`).
- `BlockedInvalidCertificate`: Any `https://` target whose TLS/certificate verification failed. MUST keep last safe page or render a browser-owned error interstitial (zero attacker HTML/script executed), clear pending credentials, and show the exact typed `TlsFailureKind`.

### 3.3 Origin-Scoped `Authorization` / `401` Credential Isolation
Building on `origin_policy.spl` (`origin_from_url_text`, `same_origin`) and `FetchEngine` (`fetch.spl:361, 495`):
1. **Exact Origin Keying:** Credentials (`Authorization`, `401 Unauthorized` auth cache, `Cookie`) MUST be keyed by full origin `(scheme, host, port)` — never host-only (`https://example.com:443` != `http://example.com:80` != `https://example.com:8443`).
2. **Redirect Header Stripping & Downgrade Refusal:**
   - Cross-origin redirects MUST strip `Authorization`, `Proxy-Authorization`, and `Cookie` (`fetch.spl:495`).
   - `https://` -> `http://` redirects MUST remain blocked fail-closed when credentials are present or in secure navigation (`fetch.spl:361`), and MUST unconditionally strip `Authorization` / `Proxy-Authorization` / `Secure` cookies before any downgraded hop.
3. **`401` / `WWW-Authenticate` Scoped Handling:**
   - Parse `WWW-Authenticate` challenges cleanly into nominal challenge types.
   - Store and replay `401` credentials strictly per `(origin, realm)`; NEVER share across cross-origin subresources, `<img>`, CSS, or `<script>` subresource requests, and NEVER embed/auto-send `https://user:pass@host` credentials to third-party origins or subresources.
4. **Cookie Enforcement:** All `Set-Cookie` / outbound `Cookie` operations MUST pass `cookie_policy.spl` (`Secure`, `HttpOnly`, `SameSite`, `__Host-`, `__Secure-`, expiry, public-suffix check via `common.web.public_suffix`).

### 3.4 JS + SimpleScript Sandbox, SOP, CSP & Bounded Execution
1. **Top-Level Scheme Guard (Fail-Closed):**
   - Top-level navigation / links / redirects MUST reject `javascript:`, `file:`, `data:`, `blob:`, `ftp:`, `ws:`, `wss:`. Only `simple://home`, `http://`, `https://` are allowed in `app/browser` (`page_loader.spl:42-48`, `browser_session_url.spl:184-215`).
2. **Ambient Host Capability Block (Zero Host Access):**
   - **JavaScript (`JsRuntime.new_browser()`):** `node_compat_enabled` MUST be `false` (`runtime.spl:140-146`).
     - Reject global `require`, `process`, `Buffer` with `ReferenceError` (`interpreter_eval.spl:66-71`).
     - **Required Defense-in-Depth Fix (`interpreter_native.spl:521-534` & `os_module.spl`):** Today `NATIVE_NODE_OS_*` (including `NATIVE_NODE_OS_HOMEDIR` -> `env_get("HOME")`) is dispatched *without* checking `if not self.node_compat_enabled`! Guard ALL `NATIVE_NODE_OS_*`, `NATIVE_NODE_FS_*`, `NATIVE_NODE_CHILD_PROCESS_*`, `NATIVE_NODE_NET_*`, and `NATIVE_NODE_HTTP_*` handlers inside `_dispatch_native_node` with `if not self.node_compat_enabled` so no native-ID gadget can ever reach host `env_get`, filesystem, network sockets, or process spawn.
     - Keep `_eval_browser_host_fast_path` (`runtime.spl:158-160, 303+`) disabled/denied when `not node_compat_enabled` for any script touching host/node capability objects.
     - Update `script/script_runner.spl:148,460,467` to construct `JsRuntime.new_browser(...)` instead of `JsRuntime.new(...)` (`node_compat_enabled = true`).
   - **SimpleScript (`browser_session_loading.spl::_execute_simple_script` + `script/script_runner.spl`):**
     - Page SimpleScript may use ONLY the sandboxed page DSL (`title`, `body_text`, `body_html`, `style_html`, `callback`, `timeout`, `interval`, `animation_frame`, `cancel_timer`, `simple2d.*`, `simple3d.*`, and constrained `dom_vm`).
     - Any attempt to invoke ambient host APIs (`rt_file_*`, `rt_process_*`, `rt_env_*`, `fs`, `process`, `child_process`, module imports) MUST fail closed (`SIMPLE_SCRIPT_HOST_DENIED` / error diagnostic) without host I/O side effects.
3. **SOP, CSP & Atomic Rollback:**
   - Enforce `origin_policy.spl` (`same_origin`, `can_access_document`, `can_read_response`), `cors.spl` preflight (`authorization` excluded from wildcard `*` headers), partitioned storage (`localStorage`/`sessionStorage`), and `BrowserCspSandboxPolicy` (`allow_scripts`, `form-action`, `script-src`).
   - Preserve the `browser_session_runtime.spl:1592-1676` transaction invariant: any CSP violation, runtime error, or budget exhaustion rolls back runtime/DOM/pending-request/cookie/history side effects atomically.
4. **Bounded Execution (Step / Loop / Wall-Clock Ceiling Against `while(true)`):**
   - **Required Bug Fix (`interpreter_eval.spl:23-30`, `interpreter_exec.spl:177-305`):** Today `execution_steps_remaining <= 0` sets `self.execution_limit_hit = true` and `control_return = true`, returning `Ok(JsValue.Undefined)` silently, while `exec_do_while` (`:177`), `exec_while` (`:235`), and `exec_for` (`:270`) only call `self.logger.warn(...)` after `100000` iterations and return `Ok(result)`!
   - B2 MUST make step/fuel/time exhaustion **fail closed with an explicit `Err` (`execution_limit_hit` / `ScriptTimeoutError`)** in JS loops, recursive calls (call depth <= 256), `eval_script`, timer/microtask drains, AND SimpleScript line/callback execution (`max_statements` + `max_wall_ms`), guaranteeing `while(true){}` and runaway SimpleScript terminate cleanly inside a tight bound without hanging the UI thread.
5. **Honest JS vs SimpleScript p50 / p95 Benchmarking:**
   - Run identical workloads on `JsRuntime.new_browser()` vs `_execute_simple_script()` using real `time_now_unix_micros()`, >=15 warm iterations after warmup, record `p50_us` and `p95_us` + step count in `.sdn` (plus explicit `--json` option).

---

## 4. CPU Reasonable Speed & Vulkan / Chrome Quality Comparison Contract (Lane B3)

### 4.1 CPU `SoftwareBackend` Performance Design Rules
Root causes documented in `doc/08_tracking/bug/`:
- `gui_window_caller_frame_silent_interp_fallback_2026-08-06.md` (caller-frame interpreter fallback)
- `browser_engine_wikipedia_render_perf_2026-07-11.md` ($O(\text{nodes} \times \text{rules})$ style cascade)
- `engine2d_interpreted_mirror_dominates_render_2026-07-03.md` (per-op full-buffer mirror copies)
- `browser_engine_css_size_quadratic_pixel_render_2026-07-04.md`

To make CPU `SoftwareBackend` run at reasonable interactive speed:
1. **Native Execution Only for Perf / App:** Always run `bin/release/<triple>/simple` / AOT native binary for CPU timing & interactive GUI (`execution_mode = "native"` vs `"interpreter"` explicitly logged). Never execute layout/paint from inside `gui_window.spl`.
2. **Viewport-Appropriate Sizing + Buffer Reuse:** Default interactive window size (e.g. `1280x800` or `900x760`) rather than needlessly rasterizing 8.3M pixels (`3840x2160`) on every UI interaction unless 4K batch mode is explicitly requested (`SIMPLE_BROWSER_VIEWPORT`). Reuse retained ARGB framebuffers; do not allocate new multi-megabyte `[u32]` arrays every frame (note `_sw_snapshot_buffer` in `backend_software.spl:2442` and double layout+paint in `main.spl:117-123`).
3. **Dirty-Rect & 256px Tile Culling:** Enable and keep default-clean `paint_tiled` / `SIMPLE_WEB_TILE_PAINT` (`simple_web_html_layout_renderer_paint_raster.spl:2440`, `simple_web_html_layout_renderer_paint_tiles.spl:313`) and `contain: paint` subtree clipping: cull off-viewport tiles and occluded primitives, and redraw only damaged chrome or content rectangles on typing/cursor/scroll events.
4. **Native Span Blit/Blend (Zero Per-Pixel Simple Loops):** Use `rt_engine2d_*` / row-span native SFFI fills & `stage_blit_argb_u32` instead of per-pixel scalar Simple loops (`host_pixel_iterations == 0` under audit).
5. **Avoid Style/Layout Re-Evaluation on Pure Repaints:** Cache parsed DOM + computed `Style` + layout / `HitIndex` across hover/scroll/address-typing frames; do NOT re-run full HTML layout on every `MouseMoved` event (`window_state.spl:331`).

### 4.2 Vulkan Boundary & MoltenVK Verification
- Set `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json` on macOS when probing/running Vulkan.
- Enforce `scripts/check/check-web-vulkan-gpu-boundary-audit.shs` invariants:
  - `host_pixel_iterations == 0`
  - `readbacks <= 1`
  - `submits <= 1`
  - `frames >= 1`
- Check both normal (`900x760`) and tall/4K (`3840x2160`, guarding against the command-buffer demotion in `vulkan_web_fullpage_cpu_fallback_demotion_2026-08-10.md`); any demotion sets `backend = "software"`/`"cpu"` honestly.

### 4.3 Fair Apples-to-Apples Chrome + Vulkan + CPU Comparison
- **Canonical Chrome Invocation (macOS):**
  `"/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" --headless=new --disable-gpu-vsync --window-size=<W>,<H> --force-device-scale-factor=1 --run-all-compositor-stages-before-draw --virtual-time-budget=1000 --screenshot=<abs_png_path> file://<abs_html_path>`
  *(Note: use `--headless=new`; validate PNG signature + IHDR `W x H` + SHA-256 + byte size > 0.)*
- **Comparability Rules:**
  1. **Identical Inputs:** Same HTML/CSS corpus fixture (content-only HTML for pure engine comparisons, or explicitly annotated chrome+page pairs), identical logical viewport `W x H`, identical scale `1.0`.
  2. **Honest Scope Labels:** Explicitly separate **process wall time** (e.g., Chrome headless process launch + render) vs **in-process steady-state render latency** (`parse_ms`, `style_layout_ms`, `paint_readback_ms`, `total_frame_ms`, plus `p50_ms` / `p95_ms` across warm frames). Never compare Simple steady-state paint time directly against Chrome cold process-spawn time without clearly labeling both columns!
  3. **Real Pixel Quality Metrics (Diagnostic, Non-Fabricated):** Compare exported RGBA/ARGB PNGs from CPU `SoftwareBackend`, `VulkanBackend` (`device_readback`), and Chrome PNG across: exact match %, mean channel delta / RMSE, PSNR, non-blank ink coverage, and pixel dimensions — persisted alongside PNG paths & SHA-256 hashes in `.sdn` (plus explicit `--json` export option).

---

## 5. Repository Gate & API Compliance (All Lanes)

Every PR / lane submission MUST pass these exact repository gates before completion:

1. **Nominal API Enforcement (`scripts/check/check-primitive-api-added.shs`):**
   - Every **new** `pub fn`, `pub me`, or `pub static fn` signature in `src/**/*.spl` MUST take/return nominal `struct`, `class`, or `enum` types (or `text`).
   - Bare `i8|i16|i32|i64|u8|u16|u32|u64|f32|f64|bool|usize|isize` in new public signatures fails the diff ratchet unless all >=2 typed params+return are identical numeric primitives (never `bool`) or an explicit `# @allow(primitive_api)` / `# reason:` waiver is justified.
   - Keep internal helpers module-private (`fn` / `me`), or wrap coordinates/status/options cleanly (`ChromePoint`, `ChromeRect`, `TlsVerificationOutcome`, `BrowserSecurityBadge`, `BookmarkStoreResult`, `ChromeCompareReport`).
2. **Direct Env/Process Runtime Guard (`scripts/audit/direct-env-runtime-guard.shs`):**
   - Zero `extern fn rt_env_(get|cwd)` / `rt_process_*` declarations, calls, or raw symbol imports in `src/app/**` or `src/lib/gc_async_mut/**` outside the 5 allowlisted owner files.
   - Use approved facades (`app.io.env_ops`, `app.io.process_ops`, `app.io.process_env_ops`, or `std.io_runtime`).
   - Verify with both `sh scripts/audit/direct-env-runtime-guard.shs --working` and `sh scripts/audit/direct-env-runtime-guard.shs --staged`.
3. **Spec Tree Layout Guard:**
   - `find doc/06_spec -name '*_spec.spl' | wc -l` MUST output `0`. Executable `.spl` specs live exclusively under `test/`.
4. **SDN Default + Explicit JSON Option:**
   - All new configs, persistence files (`bookmarks.sdn`), and verification/benchmark/compare reports default to `.sdn` (`std.common.sdn`). Provide JSON ONLY via explicit option (`--json`, `--export-bookmarks-json`, `--import-bookmarks-json`) using `std.common.json`.
5. **Non-Tautological SSpec Tests:**
   - Use built-in matchers only (`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`).
   - Zero `pass_todo`, zero `expect(true).to_equal(true)`, zero empty test bodies, zero source-grep-only tests claiming runtime behavior. Every requirement MUST execute real behavior and assert real state transitions / negative security rejections.

---

## 6. Production Qualification, Carbon Process Isolation & Web Compatibility Contract (2026-12-08)

- **Authoritative Proposal & Carbon Review:** [simple_browser_production_and_web_compatibility_plan_2026-12-08.md](../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_plan_2026-12-08.md), [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md), [simple_browser_production_web_compatibility_carbon_v1.md](../../04_architecture/simple_browser_production_web_compatibility_carbon_v1.md), and [simple_browser_production_web_compatibility_carbon_design_2026-12-08.md](../../05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md).
- **Shipped Policy & Gate Evaluator (`BPWC-W0`):**
  - Canonical SDN policy manifest: [browser_production_compat_policy_v1.sdn](../../../config/ui/browser_production_compat_policy_v1.sdn) (`8` P0/P1 owner domains, `10` launch markets, `M0..M4` milestones, `8` run verdict classes, `16.7 ms` 4K `p95` budget, `>= 30` paired blocks, `>= 3` loop periods, `primary_content_mask_allowed = false`, `98%` overall / `95%` per-market frozen-denominator floors).
  - Pure-Simple fail-closed gate evaluator: [qual_policy_v1.spl](../../../src/app/browser/qual_policy_v1.spl) (`load_browser_prod_compat_policy_v1`, `evaluate_m0_baseline_harness_gate_v1`, `evaluate_motion_comparison_gate_v1`, `evaluate_release_cohort_gate_v1`, `evaluate_perf_joint_gate_v1`), gated by `qual_policy_v1_spec.spl` and `browser_production_compat_carbon_policy_spec.spl`.
- **Planned Waves (`BPWC-W1..W8`, NOT YET SHIPPED):** Multi-process `browser_renderer_worker` crash recovery (`RenderSurfaceLeaseV1`), `simple_browser` (#24) registration in `config/tools/compute_policy_tools.sdn`, out-of-repo SHA-256 CAS WARC replay in `src/app/browser_qual/` (outside `src/app/cli/main.spl` closure `<= 1669`), `CompositedTrackTableV1` layer/clock graph over `TileLanePlan`, and standalone Chrome CDP motion sweeps are scheduled for waves `BPWC-W1..W8` and must NOT be advertised as already live until their wave gates pass.

## 7. Unified GUI Theme & BPWC-W1..W4 CLI / Qualification Owners (2026-12-08)

- **Theme Selection & Reduced Motion:** `bin/simple browser` supports `--theme <id>` (`aetheric_dark` default, `fluid_dark`, `fluid_light`, `aqua_light`, or aliases) and `--reduced-motion`, resolved through `src/app/browser/gui_theme_v1.spl` (`apply_browser_gui_theme_to_engine_and_wm_v1`) into `interactive_shell.spl`, `render_adapter.spl` (`data-wm-theme*` + CSS variables), `wm_chrome_theme`, and `browser_engine` CSS Media Queries Level 5 (`@media (prefers-color-scheme)` & `(prefers-reduced-motion)`).
  All three harnesses live under `src/app/browser/` and `src/app/browser_qual/` — outside `src/app/cli/main.spl` closure — backed by `config/ui/browser_production_compat_policy_v1.sdn`, `config/ui/browser_m0_corpus_manifest_v1.sdn`, and `src/app/browser/qual_policy_v1.spl`. Live external 1,500-site WARC & multi-OS Chromium sweeps stay in `BPWC-W2-OPS..W8`.

## 8. Pure-Simple Studio UI Layers, Dec-14 Vulkan Qualification & Headless Agent `run-steps` CLI (2026-12-14)

- **Shared Pure-Simple Studio Layers:** `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl`, `studio_icon_renderer.spl`, and `studio_font_kit.spl` provide patent-clean geometric `─ □ ×` window capsules across Aqua (`r=7` satin border) and Liquid/Fluid/Aetheric (`r=10` glass) themes, 1px vector icons, pixel-elided pills, and `.ttc` / OpenType CFF Hangul font resolution shared between Simple Browser and `src/app/liquid_showcase/main.spl`.
- **History Scroll + Form Restoration:** `BrowserNavigationController` preserves per-history `(index, url)` scroll offsets and form input values across `go_back` / `go_forward` in sync with `BrowserShellSession`.
- **Headless LLM Agent CLI:** `simple browser run-steps <script.sdn> [--format=sdn|json] [--headless-render=none|cpu|vulkan] [--capture=<png>]` drives `BrowserShellSession` headlessly with SDN output by default, explicit `presentation_mode: "headless_offscreen"` (`counts_toward_window_release: false`), `[REDACTED]` password/token/cookie scrubbing, and immediate `EXTERNAL_BLOCK` halts on challenge DOMs (`cf-turnstile`, `g-recaptcha`, `h-captcha`, `altcha`), delegated from `src/app/cli/browser.spl` via `app.io.process_ops` to keep `src/app/cli/main.spl` closure within `CLI_MAIN_CLOSURE_CEILING = 1669`.
- **Dec-14 Vulkan Live-Site Qualification:** `config/ui/browser_vulkan_live_site_qual_policy.sdn`, `config/ui/browser_vulkan_pilot_corpus_manifest.sdn`, and `src/app/browser_qual/vulkan_live_qual_gate.spl` enforce 15 markets, 1,600 core slots, 25 SHA-256 CAS twin fixtures (`20 dev / 5 holdout`), hardware-only `gpu_paint_direct_present` release gates, and all 9 Section 6.5 negative controls (`test/03_system/app/browser/feature/simple_browser_vulkan_pure_ui_production_spec.spl`).
- **Parallel Browser Delivery Modules (Streams A, E, F, G/B6):**
  - `src/app/browser/browser_shell_panels.spl`: Address autocomplete, Hangul-safe SDN history ledger, SHA-256 download manager, 6-category origin-badged error classifier, and crash/session tab recovery SDN.
  - `src/app/browser/vulkan_delivery_telemetry.spl`: Paint/upload/readback/present telemetry, `64x64` dirty tile damage grid, UHD 60/120 Hz + pixel-monotonicity gate (TODO 1436), and epoch-safe swapchain/device-loss recovery.
  - `src/app/browser/resource_loading_and_storage.spl`: Subresource milestone graph (`nosniff`, SRI, classic/defer/module ordering), HTTP cache + epoch cancellation, and origin-partitioned `HttpOnly`/`Secure`/quota cookie & storage vault.
  - `src/app/browser_qual/paired_chrome_rank_and_render_credit.spl`: 1,600-slot rank importer (rejects DNS substitution/tail fabrication), alternating paired Chrome `(region, origin)` sharder, §6 evidence scrubber & earliest-divergence reducer, and DrawIR render-credit oracle (TODO 1340), qualified in `test/03_system/app/browser/feature/simple_browser_parallel_streams_qual_spec.spl`.
- **Wave 5 Runtime Coordinator, CSS/JS Conformance, Aqua Contact Sheets & Showcase Matrix:**
  - `src/app/browser/live_runtime_coordinator.spl`: Coordinates panel state, Vulkan damage/recovery, and HTTP cache/SRI/origin storage; hardens `browser_error_page_html` against XSS and exposes 8 runtime verbs in `agent_steps_runner.spl`.
  - `src/app/browser_qual/css_layout_invalidation_and_geometry.spl` & `js_event_loop_and_input_conformance.spl`: Style batching/flush, live pixel & negative `z-index` parity, `<= 1px` geometry, deterministic event loop, Shadow DOM/transformed hit routing, Hangul IME guards, live JS + 5 §5 family proofs.
  - `src/app/browser_qual/aqua_contact_sheet_and_a11y_audit.spl` & `src/app/liquid_showcase/theme_scale_matrix.spl`: Multi-scale DPI/WCAG/i18n/11-scene Engine2D contact sheet audit plus shared 7-theme showcase cycling and 46-app/17-action icon catalog audit (`test/03_system/app/browser/feature/simple_browser_runtime_engine_aqua_qual_spec.spl`).
- **Wave 6 Live Shell Wiring, Shared LRU Cache, PNG Visual Proofs & Phase 3 Screener:**
  - `src/app/browser/interactive_shell.spl` & `bounded_byte_lru_cache.spl`: Wires `LiveBrowserRuntimeCoordinator` into `BrowserShellSession` (`address_completions`, `record_current_visit`, crash recovery SDN, Vulkan frame telemetry binding) and shares `BoundedByteLruCache` BMH search across Browser and `liquid_showcase`.
  - `src/app/browser_qual/rendered_theme_and_icon_proof.spl` & `phase_three_backlog_screener.spl`: Emits visually inspected Pure-Simple PNG proofs (where Wave 7 subsequently resolved the `aqua_*` traffic-light bug in `studio_chrome_primitives.spl`) and enforces §9/§10 closure gates across the 41 browser bugs + 2 shared deps + 47 TODOs (`test/03_system/app/browser/feature/simple_browser_final_visual_and_backlog_qual_spec.spl`, [simple_browser_phase_three_backlog_and_vulkan_status.md](../../09_report/browser/simple_browser_phase_three_backlog_and_vulkan_status.md)).
- **Wave 7 Patent-Clean Aqua Capsules, Physical `NVIDIA GB10` Vulkan + Chrome 159 Parity & WPT/ECMA/15-Country Suite (`REQ-SBVP-021`..`024`):**
  - `src/lib/nogc_sync_mut/ui/studio_chrome_primitives.spl` & `src/lib/common/ui/compare_view.spl` (body-only Carbon-compatible edits, `version_bump_required: 0`): Replaces `aqua_*` traffic-light dots with geometric `─ □ ×` satin capsules and fixes `Length.value.to_i32()` narrowing so `scripts/check/browser_vulkan_evidence.spl` runs cleanly.
  - `src/app/browser/interactive_shell.spl`, `vulkan_cpu_chrome_bench.spl`, & `src/app/browser_qual/physical_vulkan_and_chrome_live_qual.spl`: Accounts `bytes_readback` honestly on `gpu_paint_diag_readback`, auto-discovers headless Chrome 159, proves physical `NVIDIA GB10` Vulkan `device_readback` + Chrome 159 parity (`browser_liquid_dark_vulkan_rendered.png`, `browser_vulkan_cpu_chrome_compare.png`).
  - `src/app/browser_qual/wpt_ecma_and_country_suite.spl`: Executes 8 pinned WPT cases (`Worker` honestly reported `unsupported`), 8 ECMA/event-loop/IME cases, the 15-market 25-fixture CAS corpus, 5 §5 repo families, and the Korean vertical search + `go_back()` milestone (`test/03_system/app/browser/feature/simple_browser_physical_vulkan_chrome_wpt_qual_spec.spl`).
- **Wave 8 Tier-4 Direct Present, Persistent Sessions/Jail, Chrome 159 CDP/Speedometer/M1 Ledger & Multi-DPI Proof (`REQ-SBVP-025`..`028`):**
  - `src/app/browser/vulkan_direct_present_lane.spl` & `config/ui/browser_vulkan_live_site_qual_policy.sdn` (`satin_capsules`): Proves zero-readback `gpu_paint_direct_present` (`no_readback=true`, `readback_bytes=0`, `present_mode="device-retained"`) on `NVIDIA GB10` at `scroll_y=0` and `scroll_y=64`, 60 Hz pacing + 135-tile `1,080` B FNV-1a out-of-band canary, and `G2` `browser_detect_execution_mode` (`vulkan_direct_present_lane_spec.spl`, `4/4` PASS).
  - `src/app/cli/browser.spl`, `src/app/browser/main.spl`, `src/app/browser/service/persistent_agent_session.spl`, `src/app/browser/origin_worker_jail_bridge.spl`, `src/lib/gc_async_mut/web/browser_session_storage.spl`, & `src/app/browser_qual/wpt_ecma_and_country_suite.spl`: Unifies `cli/browser.spl` + `browser/main.spl` (`0` new `use` imports; zero growth over base `1736`), adds `session start|act|status|close`, `attach-window`, CAPTCHA `EXTERNAL_BLOCK`, password/token redaction, cross-origin PID jail + `1500 ms` hang respawn preserving sibling tabs + form draft preservation across resize/200%-DPI/device-loss, body-only `Blob`/`URL.createObjectURL`/`Worker` (`version_bump_required: 0` vs base), and `<iframe>` `srcdoc` Vulkan parity (`9` pass, `1` `SharedWorker` unsupported, `0` fail).
  - `src/app/browser_qual/chrome_cdp_perf_and_pilot_ledger.spl`: Pairs standalone Chrome `159.0.8154.6` `--headless=new --virtual-time-budget=200 --dump-dom` (`569 ms`) with `BrowserSession` + `NVIDIA GB10` Vulkan (`64,000` px, `59,200` nonblank, `80/80` match), runs 30-block AB/BA (`15/15`) Speedometer TodoMVC (`whole_index_rebuilds=0`, `candidate_p95_us=187530`, `candidate_peak_rss_kib=2133648`, `PASS|joint_milli=1713` vs `DIAGNOSTIC_SEED_ONLY`), Section 3a 7-checkpoint + 4x Nyquist (`4` periods x `4` samples) Vulkan motion suite, and `M1` 85-slot (`10 GLOBAL + 5 x 15 World Bank countries`, `84` evaluable, `84` passed, `1` `EXTERNAL_BLOCK`, `100` journeys, `5` repo families, `85` CAS SHA-256 digests, `17` 135-tile `1,080` B FNV-1a signatures; `chrome_cdp_perf_and_pilot_ledger_spec.spl`, `4/4` PASS).
  - `src/app/browser_qual/carbon_multidpi_contact_sheet_proof.spl`: Renders `browser_carbon_multidpi_contact_sheet.png` (`800x520` `100%/125%/150%/200%` multi-DPI/international contact sheet), completes Carbon 30/30 visual audit, and pins Wave 8 SPipe spec `test/03_system/app/browser/feature/simple_browser_carbon_direct_present_cdp_and_session_qual_spec.spl`.


