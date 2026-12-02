<!-- codex-design -->
# Detail Design: Complete Simple Web Browser (Vulkan + CPU + Shell + HTTPS + Scripts)

**Status:** Phase 1 Detail Design (`2026-11-30`)
**Architecture:** [complete_simple_web_browser_vulkan_cpu.md](../../04_architecture/ui/complete_simple_web_browser_vulkan_cpu.md)
**Agent Tasks:** [complete_simple_web_browser_vulkan_cpu.md](../../03_plan/agent_tasks/complete_simple_web_browser_vulkan_cpu.md)

---

## 1. Nominal Data Structures & Enums (`check-primitive-api-added.shs` Compliant)

Every new `pub fn`, `pub me`, and `pub static fn` signature MUST use nominal `struct`, `class`, or `enum` parameters/returns (or `text` / `[u8]`), avoiding bare primitive parameters/returns (`i32`, `i64`, `u32`, `f64`, `bool`).

### 1.1 Isolated Window Event Bridge (`src/app/browser/gui_window.spl` & `src/app/browser/browser_types.spl`)
```simple
pub enum BrowserWindowEventKind:
    None
    Close
    Resized
    Moved
    Focused
    Unfocused
    ScaleChanged
    KeyDown
    KeyUp
    TextInput
    MouseDown
    MouseUp
    MouseMove
    MouseWheel

pub struct BrowserModifiers:
    shift: BrowserModifierFlag
    ctrl: BrowserModifierFlag
    alt: BrowserModifierFlag
    meta: BrowserModifierFlag

pub struct BrowserWindowEvent:
    kind: BrowserWindowEventKind
    x: BrowserCoord
    y: BrowserCoord
    width: BrowserPixelSize
    height: BrowserPixelSize
    wheel_x: BrowserWheelDelta
    wheel_y: BrowserWheelDelta
    button: BrowserMouseButton
    keycode: BrowserKeyCode
    scancode: BrowserScanCode
    text_ch: text
    modifiers: BrowserModifiers
```
- `browser_window_wait_event(g: GuiRenderer, current_size: BrowserWindowExtent) -> BrowserWindowEvent`:
  - Polls `g.poll_event()` (`src/lib/nogc_sync_mut/ui/gui_renderer.spl:430`).
  - Handles `GUI_EVT_TEXT_INPUT (11)` (`ev.text_ch`), `GUI_EVT_KEYBOARD (10)` (preserving `ev.mods` shift bit + modifier key tracking for Ctrl/Alt/Meta press/release), `GUI_EVT_MOUSE_BUTTON (20)`, `GUI_EVT_MOUSE_MOVED (21)`, `GUI_EVT_MOUSE_WHEEL (22)`, `GUI_EVT_RESIZED (1)` (150ms coalesced quiet window), and `GUI_EVT_CLOSE (3)`.
  - Preserves compatibility with existing `BrowserWindowAction` / `browser_window_wait_action` until Phase 2 cleans callers onto `BrowserWindowEvent`.
  - **Strict Isolation:** Zero `std.gc_async_mut.gpu.browser_engine.*` or `std.gc_async_mut.web.*` imports in `gui_window.spl`.

### 1.2 Browser Shell, Chrome Geometry & Bookmarks (`src/app/browser/browser_types.spl`)
```simple
pub enum BrowserBackendChoice:
    Auto
    Vulkan
    Cpu

pub enum BrowserFocusTarget:
    AddressInput
    ChromeControl
    PageContent

pub struct ChromePoint:
    x: i32
    y: i32

pub struct ChromeRect:
    x: i32
    y: i32
    w: i32
    h: i32

pub enum ChromeHitTarget:
    BackButton
    ForwardButton
    RefreshStopButton
    SecurityBadge
    AddressInput
    GoButton
    BookmarkButton
    BookmarkEntry(index: i32)
    ContentViewport
    None

pub struct BrowserChromeLayout:
    viewport_w: i32
    viewport_h: i32
    toolbar_rect: ChromeRect
    back_rect: ChromeRect
    forward_rect: ChromeRect
    refresh_rect: ChromeRect
    security_badge_rect: ChromeRect
    address_rect: ChromeRect
    go_rect: ChromeRect
    bookmark_rect: ChromeRect
    bookmarks_bar_rect: ChromeRect
    bookmark_item_rects: [ChromeRect]
    content_rect: ChromeRect
```

### 1.3 Bookmarks Persistence (`src/app/browser/bookmark_store.spl`)
```simple
pub enum BookmarkStoreStatus:
    Loaded
    InitializedEmpty
    Saved
    CorruptFile
    IoError

pub struct BrowserBookmarkRecord:
    url: text
    title: text
    created_at_unix_ms: i64

pub struct BrowserBookmarkFile:
    schema_version: i64
    entries: [BrowserBookmarkRecord]

pub struct BookmarkStoreResult:
    status: BookmarkStoreStatus
    path: text
    bookmarks: BrowserBookmarkFile
    diagnostic: text
```
- **Default `.sdn` Serialization:** Encodes `BrowserBookmarkFile` (`schema_version = 1`) via `std.common.sdn.encode.sdn_encode_canonical` and parses via `std.common.sdn.parser.parse`.
- **Atomic Save Algorithm:** Write `<dir>/.bookmarks.sdn.tmp.<pid>`, verify non-empty write success, atomically rename to `<dir>/bookmarks.sdn` (via `app.io.*` fs facade).
- **Fail-Closed Corrupt Handling:** If `bookmarks.sdn` exists and `parse(...)` returns `Err` or missing/invalid `schema_version`, return `BookmarkStoreStatus.CorruptFile` and **do not overwrite** the existing file. If absent, return `BookmarkStoreStatus.InitializedEmpty`.
- **Explicit JSON Option:** `export_bookmarks_json(path, snapshot)` and `import_bookmarks_json(path)` use `std.common.json`; triggered only via `--export-bookmarks-json=<path>` / `--import-bookmarks-json=<path>`.

### 1.4 Security Badge, TLS Verification & `401` Auth Scope (`src/app/browser/https_credential_guard.spl`)
```simple
pub enum BrowserSecurityBadge:
    VerifiedHttps
    LoopbackHttp
    InsecureHttp
    BlockedInvalidCertificate

pub enum TlsFailureKind:
    None
    UntrustedIssuer
    HostnameMismatch
    ExpiredOrNotYetValid
    WeakProtocolVersion
    ChainInvalid
    HandshakeTimeout
    ConnectError

pub struct TlsVerificationOutcome:
    verified: bool
    badge: BrowserSecurityBadge
    protocol: text
    cipher_suite: text
    handshake_complete: bool
    failure_kind: TlsFailureKind
    diagnostic: text

pub struct HttpAuthChallenge:
    scheme: text
    realm: text
    raw_header: text

pub struct OriginCredentialScope:
    scheme: text
    host: text
    port: i64
    realm: text

pub struct CredentialCheckResult:
    allowed: bool
    badge: BrowserSecurityBadge
    stripped_headers: [text]
    reason: text
```

### 1.5 Script Sandbox & Benchmark Types (`src/app/browser/script_security_perf.spl`)
```simple
pub enum ScriptKind:
    JavaScript
    SimpleScript

pub struct ScriptSandboxReport:
    kind: ScriptKind
    ambient_blocked: bool
    dangerous_schemes_blocked: bool
    cross_origin_blocked: bool
    csp_rollback_ok: bool
    infinite_loop_aborted: bool
    diagnostic: text

pub struct ScriptBenchSample:
    kind: ScriptKind
    warmup_runs: i64
    measured_runs: i64
    p50_us: i64
    p95_us: i64
    steps_consumed: i64
    source: text

pub struct ScriptBenchReport:
    samples: [ScriptBenchSample]
    sandbox_reports: [ScriptSandboxReport]
```

### 1.6 Vulkan / CPU / Chrome Compare Types (`src/app/browser/vulkan_cpu_chrome_bench.spl`)
```simple
pub enum RenderBackendKind:
    Vulkan
    Cpu
    Chrome

pub struct QualityMetrics:
    width: i32
    height: i32
    exact_match_pct: f64
    tolerance_match_pct: f64
    mean_channel_delta: f64
    rmse: f64
    psnr_db: f64
    ink_coverage_pct: f64

pub struct ChromeCompareEntry:
    fixture: text
    backend: RenderBackendKind
    provenance: text
    execution_mode: text
    cold_wall_ms: f64
    warm_p50_ms: f64
    warm_p95_ms: f64
    png_path: text
    png_sha256: text
    quality_vs_chrome: QualityMetrics
    quality_vs_cpu: QualityMetrics

pub struct ChromeCompareReport:
    viewport_w: i32
    viewport_h: i32
    entries: [ChromeCompareEntry]
    source: text
```

---

## 2. Chrome Layout, Focus & Event Routing Algorithm (`interactive_shell.spl` + `navigation_controller.spl`)

1. **Chrome Geometry (`compute_chrome_layout`):**
   - Toolbar (`y = 0`, `h = 44`):
     - `Back` `[8..40]`, `Forward` `[44..76]`, `Refresh/Stop` `[80..112]`
     - `SecurityBadge` `[118..236]` (renders icon/tag text: `[HTTPS]` / `[LOCAL]` / `[HTTP!]` / `[CERT ERR]`)
     - `AddressInput` `[242 .. W - 136]` (displays `address_draft` while `focus == AddressInput`, else `current_url`, plus caret bar when focused)
     - `Go` `[W - 130 .. W - 74]`
     - `BookmarkToggle` `[W - 68 .. W - 10]` (`*` filled when current URL is bookmarked, outline otherwise)
   - Bookmarks Bar (`y = 44`, `h = 30` when bookmarks non-empty, `0` otherwise):
     - Renders horizontal pill chips (`bookmark_item_rects`) for each `BrowserBookmarkRecord` fitting within `W`, recording exact `ChromeRect` bounds in `BrowserChromeLayout`.
   - Content Viewport (`y = toolbar_h + bookmarks_bar_h`, `h = viewport_h - y`).
2. **State & Focus Transitions:**
   - **Click Routing:** Hit-test `ChromePoint` against `BrowserChromeLayout` *before* DOM hit-testing:
     - `AddressInput`: set `focus = BrowserFocusTarget.AddressInput`, select/edit `address_draft`, repaint chrome only.
     - `GoButton`: normalize via `normalize_network_navigation_url` + `browser_url_scheme_allowed` (`simple://home`, `http://`, `https://`; bare host without scheme prefixes `https://`; reject `file://`/`javascript:`/`data:`/`blob:`/`ftp:`/`ws:`/`wss:`), commit navigation in `BrowserSession`, compute `BrowserSecurityBadge`, set `focus = PageContent`, render content+chrome.
     - `BackButton` / `ForwardButton`: invoke `session.go_back()` / `session.go_forward()`, reload target URL if changed, update `address_draft = current_url`, recompute security badge, render.
     - `RefreshStopButton`: if `is_loading`, invoke `session.stop_loading()`, else `session.reload()`, re-fetch & recompute security badge.
     - `BookmarkButton`: toggle via `session.try_add_favorite` / `session.remove_favorite` and atomically flush `bookmarks.sdn`.
     - `BookmarkEntry(idx)`: navigate to `entries[idx].url`.
     - `SecurityBadge`: toggle inline security status banner showing `TlsVerificationOutcome` (`protocol`, `cipher_suite`, `failure_kind`, `diagnostic`).
     - `ContentViewport`: map `(x - content_rect.x, y - content_rect.y + scroll_y)` through cached `HitIndex` / `simple_browser_anchor_href_at` (with strict `browser_url_scheme_allowed` check — removing `file://` acceptance from `window_state.spl:196`).
   - **Keyboard Routing:**
     - If `focus == AddressInput`:
       - Printable `TextInput` / shifted keymap appends to `address_draft` via `browser_address_update`.
       - `CANON_BACKSPACE` calls `browser_address_backspace`.
       - `CANON_ENTER` submits `Go`.
       - `CANON_ESCAPE` reverts `address_draft = current_url` and sets `focus = PageContent` (never closes the window!).
     - Global Shortcuts (`modifiers.meta` or `modifiers.ctrl`):
       - `L` -> focus `AddressInput`.
       - `R` or `F5` -> Refresh.
       - `D` -> Toggle bookmark & save `bookmarks.sdn`.
       - `Alt+Left` / `Cmd+[` -> Back; `Alt+Right` / `Cmd+]` -> Forward.
       - `Tab` -> Cycle `BrowserFocusTarget`.
       - `Escape` when unfocused -> stop loading if loading (or close only if configured shortcut).
3. **Dirty-Region & Cache Rules:**
   - Maintain cached `cached_url`, `cached_html`, `cached_draw_ir_result` (including `HitIndex` and `max_scroll_y`) inside `navigation_controller.spl`.
   - `MouseMoved` queries cached `HitIndex` ONLY (zero re-parse/re-layout).
   - `AddressInput` typing repaints ONLY the chrome toolbar strip into the retained `[u32]` ARGB buffer (`chrome_dirty = true, content_dirty = false`).
   - Scroll updates reuse cached layout / tiled raster (`paint_tiled`), avoiding `main.spl:117-123`'s double layout pass.

---

## 3. TLS >= 1.2, `BrowserSecurityBadge` & `401` State Machine (`net/tls.spl` + `https_credential_guard.spl`)

1. **`net/tls.spl` Surgical Fixes:**
   - Update `TlsManager._handshake_target` (`tls.spl`) and `fetch.spl:661` (`default_tls_config`) to admit `TlsVersion.Tls12` and `TlsVersion.Tls13` (`min_version == TlsVersion.Tls12` or `Tls13`), while hard-rejecting `TLSv1.0`, `TLSv1.1`, `SSLv3`, and unknown protocols in `validated_negotiated_tls_version` (`tls.spl`).
   - Query `browser_tls_protocol(handle)` (`rt_tls_get_protocol_version`) after `browser_tls_connect*` enforces `SSL_connect == 1`, `X509_V_OK`, and peer certificate presence; reject nil/empty or `< TLS 1.2` metadata, close socket handle before returning `Err`, and derive verified `cipher_suite` via `default_cipher(actual_version)` / `classify_tls_cipher_suite`.
   - Classify errors into `TlsFailureKind` (`UntrustedIssuer`, `HostnameMismatch`, `ExpiredOrNotYetValid`, `WeakProtocolVersion`, `ChainInvalid`, `HandshakeTimeout`, `ConnectError`) before returning to `https_credential_guard.spl`.
2. **Badge & Interstitial State Machine:**
   - `https://` + `verified == true` + `protocol in {"TLSv1.2", "TLSv1.3"}` -> `BrowserSecurityBadge.VerifiedHttps`.
   - `https://` + failure -> `BrowserSecurityBadge.BlockedInvalidCertificate` (browser renders self-owned warning card with `TlsFailureKind`, retains prior safe origin or clears DOM, suppresses origin scripts/cookies/credentials).
   - `http://` + `browser_session_is_loopback_http(url)` -> `BrowserSecurityBadge.LoopbackHttp`.
   - `http://` non-loopback -> `BrowserSecurityBadge.InsecureHttp`.
3. **`401` Origin-Tuple Scoping:**
   - Parse `WWW-Authenticate` (`Basic realm="..."`, `Bearer ...`) into `HttpAuthChallenge`.
   - Store credentials in `OriginCredentialScope(scheme, host, port, realm)` using `origin_policy.origin_from_url_text`; deny lookups for opaque origins or scheme/port mismatches.
   - Cross-origin redirect: strip `Authorization`, `Proxy-Authorization`, `Cookie`, `Cookie2`.
   - Downgrade redirect (`https:// -> http://`): block fail-closed (`fetch.spl:361`), never attach cached `401` credentials or `Secure` cookies.

---

## 4. JS & SimpleScript Sandbox Hardening, Loop Abort & Benchmark (`interpreter_*.spl` + `script_security_perf.spl`)

1. **JS Engine Security Fixes:**
   - `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl:521-534`: Add `if not self.node_compat_enabled: return JsValue.Undefined` guard to `NATIVE_NODE_OS_*`, and audit all `NATIVE_NODE_FS_*`, `NATIVE_NODE_CHILD_PROCESS_*`, `NATIVE_NODE_NET_*`, `NATIVE_NODE_HTTP_*` dispatches (`:455-535`).
   - `src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl:148, 460, 467`: Construct `JsRuntime.new_browser(...)` instead of `JsRuntime.new(...)` (`node_compat_enabled = false`).
   - `src/lib/nogc_sync_mut/js/engine/runtime.spl:158`: Gate `_eval_browser_host_fast_path` so capability scripts (`os`, `fs`, `child_process`, `net`, `http`, `process`, `require`, `Buffer`) never return emulated host data when `not self.interpreter.node_compat_enabled`.
2. **Fail-Closed Loop / Fuel / Timeout Bounds:**
   - `interpreter_eval.spl:24-29`: When `self.execution_steps_remaining <= 0`, set `self.execution_limit_hit = true` and return `Err(js_script_error("Script execution step limit exceeded"))` instead of `Ok(JsValue.Undefined)`.
   - `interpreter_exec.spl:205-207` (`exec_do_while`), `:264-266` (`exec_while`), `:303-305` (`exec_for`): When `iteration >= max_iterations`, return `Err(js_script_error("Loop iteration limit exceeded"))` instead of `Ok(result)`.
   - Add wall-clock deadline check (`time_now_unix_micros()`) alongside cumulative step tracking across `eval_script` and timer/rAF drains so infinite recursion or callback chains cannot reset the budget endlessly.
   - SimpleScript (`_execute_simple_script` in `browser_session_loading.spl:397`): bound maximum statement count, callback count, and timer drain wall-clock budget, returning explicit warning/error diagnostics on overflow while preserving atomic rollback (`browser_session_runtime.spl:1592-1676`).
3. **Benchmarks:**
   - Execute paired DOM mutation + arithmetic loop workloads on `JsRuntime.new_browser()` and `BrowserSession._execute_simple_script()` (`5` warmup runs, `20` measured runs using `time_now_unix_micros()`).
   - Output `p50_us`, `p95_us`, step counts, and 5 sandbox checks (`ambient_blocked`, `dangerous_schemes_blocked`, `cross_origin_blocked`, `csp_rollback_ok`, `infinite_loop_aborted`) to `.sdn` (plus `--json`).

---

## 5. CPU Fast Path, Vulkan/MoltenVK & Chrome Comparison (`backend_software.spl`, `vulkan_cpu_chrome_bench.spl`)

1. **SoftwareBackend Optimizations (`backend_software.spl`):**
   - Enable fast native span / SIMD paths safely when `SoftwareBackend.create_cpu_simd()` / `Engine2D` software mode runs, avoiding per-pixel scalar fallbacks on solid/alpha fills and blits.
   - Eliminate redundant full-framebuffer `_sw_snapshot_buffer` copies on unchanged surfaces / dirty-rect scoped reads where possible while keeping `read_pixels_with_source()` bit-exact.
   - Ensure `simple_web_html_layout_renderer_paint_raster.spl:2440` (`paint_tiled`) activates cleanly to cull offscreen tiles.
2. **MoltenVK + Vulkan Compare Runner (`vulkan_cpu_chrome_bench.spl` & `scripts/check/run-simple-browser-vulkan-cpu-chrome-compare.shs`):**
   - Stage `build/sffi/libsimple_gpu_vulkan.dylib` (`scripts/build/build_simple_runtime_sffi.shs`) and run with `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json` and `DYLD_LIBRARY_PATH=$WT/build/sffi:/opt/homebrew/lib`.
   - Measure 3 engines on matched fixtures (`static_page`, `layout_stress`, `paint_heavy`, `scroll_heavy`) at matched viewport (`900x760` interactive and `3840x2160` 4K):
     1. **CPU `SoftwareBackend`** (`simple_web_layout_render_html_engine2d_result(..., "software")` / `"cpu_simd"`)
     2. **GPU `VulkanBackend`** (`simple_web_layout_render_html_engine2d_result(..., "vulkan")`; verify `readback.source == "device_readback"`)
     3. **Google Chrome** (`/Applications/Google Chrome.app/Contents/MacOS/Google Chrome --headless=new --disable-gpu-vsync --window-size=<W>,<H> --force-device-scale-factor=1 --run-all-compositor-stages-before-draw --virtual-time-budget=1000 --screenshot=<abs_png> file://<abs_html>`)
   - Decode PNGs via `std.common.image.png_decode.decode_png_to_argb`, compute `QualityMetrics` (`exact_match_pct`, `tolerance_match_pct`, `mean_channel_delta`, `rmse`, `psnr_db`, `ink_coverage_pct`), record SHA-256 digests (`file_hash_sha256_or_empty`), emit `.sdn` (`doc/08_tracking/perf/simple_browser_vulkan_cpu_chrome_compare.sdn`, with `--json` option), and generate side-by-side comparison PNGs.

---

## 6. Phase 2 Live Window & Event Automation Plan

1. Check host concurrency gate: `ps -axo command | grep 'simple native-build' | grep -v 'shard=\|file-worker\|grep' | wc -l` `< 2`.
2. Compile native `simple_browser` binary via `simple native-build` with `--source src/app --source src/lib --entry src/app/browser/main.spl`.
3. Package temporary `.app` bundle (`Info.plist` + staged `build/sffi/*.dylib`), launch with `VK_ICD_FILENAMES=/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json` and `--backend=vulkan` (and separately `--backend=cpu`), confirm zero competing window tests via coordinator.
4. Obtain `AXWindowNumber` via `osascript`, capture `simple_browser_vulkan_live_before.png` (`screencapture -l <wid>`).
5. Drive live mouse & keyboard interactions via `/opt/homebrew/bin/cliclick` and `osascript` `keystroke`:
   - Click `AddressInput` -> type target local HTTPS/HTTP test URL -> press `Return` / click `Go` -> verify navigation & security badge -> click `BookmarkButton` -> verify `bookmarks.sdn` written -> click `BackButton` -> click `RefreshStopButton`.
6. Capture `simple_browser_vulkan_live_after.png` and `simple_browser_cpu_live_after.png`, verifying real pixel changes across chrome & viewport.

---

## 7. System Requirement Traceability (`REQ-001`..`REQ-010`)

| Req ID | Requirement Summary | Primary Owner Module(s) | System Spec Coverage |
|---|---|---|---|
| `REQ-001` | Primitive nominal window events (`MouseDown`/`KeyDown`/`TextInput`, `wheel_y`, `width`/`height`) and isolated `gui_window.spl` without `browser_engine`/`BrowserSession` imports | `browser_types.spl`, `gui_window.spl`, `interactive_shell.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-002` | Editable address input (`AddressInput` focus, typing, Backspace/Delete, Enter/Go, Escape revert, Cmd/Ctrl+L) | `navigation_controller.spl`, `interactive_shell.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-003` | Single-truth `BrowserSession` navigation (`Go`, `Back`, `Forward`, `Refresh`/`Stop`, top-level `simple://home`/`http`/`https` scheme gate) | `navigation_controller.spl`, `page_loader.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-004` | Atomic `bookmarks.sdn` default persistence & explicit `--export-bookmarks-json` / `--import-bookmarks-json` | `bookmark_store.spl`, `main.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-005` | TLS >= 1.2 credential/cert verification before content delivery & `BrowserSecurityBadge` state machine | `net/tls.spl`, `https_credential_guard.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-006` | Origin-scoped HTTP `401` / `WWW-Authenticate` credential isolation & cross-origin / `https->http` redirect header sanitization | `https_credential_guard.spl`, `page_loader.spl`, `subresource_pump.spl`, `navigation_controller.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-007` | Fail-closed JS (`JsRuntime.new_browser`) & SimpleScript (`_execute_simple_script`) sandbox blocking ambient host capabilities | `interpreter_native.spl`, `interpreter_eval.spl`, `script_runner.spl`, `script_security_perf.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-008` | Bounded JS/SimpleScript execution fuel/loops returning explicit `Err` & `p50_us`/`p95_us` telemetry (`.sdn` + `--json`) | `interpreter_eval.spl`, `script_security_perf.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-009` | Dual `VulkanBackend` (`device_readback`) and `SoftwareBackend` (CPU) rendering parity | `render_lane.spl`, `vulkan_cpu_chrome_bench.spl` | `complete_simple_web_browser_spec.spl` |
| `REQ-010` | Measured Google Chrome `--headless=new` visual quality & frame comparison (`simple_browser_vulkan_cpu_chrome_compare.sdn`) | `vulkan_cpu_chrome_bench.spl`, `run-simple-browser-vulkan-cpu-chrome-compare.shs` | `complete_simple_web_browser_spec.spl` |
