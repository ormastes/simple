<!-- codex-design -->
# Agent Tasks: Complete Simple Web Browser (Pure-Simple Web + GUI + Vulkan/CPU + Security + Scripts)

**Status:** Phase 1 Docs Committed / Parallel Lanes B1, B2, B3 Active (`2026-11-30`)
**Authoritative Guide:** [simple_web_browser_fable_guide.md](../../07_guide/app/simple_web_browser_fable_guide.md)
**Research:** [complete_simple_web_browser_vulkan_cpu.md](../../01_research/local/complete_simple_web_browser_vulkan_cpu.md)
**Architecture:** [complete_simple_web_browser_vulkan_cpu.md](../../04_architecture/ui/complete_simple_web_browser_vulkan_cpu.md)
**Detail Design:** [complete_simple_web_browser_vulkan_cpu.md](../../05_design/ui/complete_simple_web_browser_vulkan_cpu.md)

---

## 1. Coordination Rules

- **Isolated Worktrees:** All lanes work in isolated worktrees branched from `origin/release/1.0.0`. Never touch `/Users/ormastes/simple` working files or `/Users/ormastes/work/mac_rc`. Never push directly to `main` or `release/1.0.0`.
- **Zero Forbidden Tooling:** ZERO Electron, Node.js, `npm`/`npx`, `curl`, `wget`, `lldb`, `debugserver`, or `--mode one-binary` in browser code or tests. (`/Applications/Google Chrome.app/Contents/MacOS/Google Chrome` is invoked *only* out-of-process as the reference oracle in B3 / Phase 2 compare.)
- **Host Native-Build Concurrency Gate (`< 2`):** Before running any `simple native-build` command, check:
  `ps -axo command | grep 'simple native-build' | grep -v 'shard=\|file-worker\|grep' | wc -l`
  Wait until `< 2`. Phase 1 performs **0** `simple` builds; Lane B2 performs **0** `native-build`s; Lane B1 uses interpreter tests and builds only if slot `< 2`; Phase 2 Integrator builds `simple_browser` natively after lane merges.
- **Load-Bearing `gui_window.spl` Isolation:** `src/app/browser/gui_window.spl` MUST NEVER import `std.gc_async_mut.gpu.browser_engine.*` or `std.gc_async_mut.web.*`.
- **Mandatory Repo Gates:**
  1. Nominal APIs only (`sh scripts/check/check-primitive-api-added.shs` — zero unwaived bare numeric/bool primitives in new `pub fn`/`pub me`/`pub static fn`).
  2. Direct env/process runtime guard (`sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged`).
  3. Spec tree hygiene (`find doc/06_spec -name '*_spec.spl' | wc -l == 0`).
  4. SDN by default (`bookmarks.sdn`, benchmark/compare `.sdn`), JSON only via explicit `--json` / `--export-bookmarks-json` / `--import-bookmarks-json`.
- **Lower-Model Sidecar Policy:** **N/A** for Planner/Docs, B1 event/shell contracts, B2 TLS/sandbox security fixes, B3 Vulkan/CPU/Chrome measurement harness, and Phase 2 integration. Final review requires an independent **Pro** (`TypeName: "research", Model: "pro"`) Fable/Carbon reviewer confirming `P0=0, P1=0`.
- **Stop Guard:** Verify each acceptance criterion at most once per phase after final edit; max 6 verify/fix cycles total.

---

## 2. Frozen Shared Interfaces & System SSpec Contract

### 2.1 Shared Nominal Contracts Across Lanes
1. **Window Event Bridge (`src/app/browser/gui_window.spl` & `src/app/browser/browser_types.spl`):**
   - `BrowserWindowEventKind` (`None`, `Close`, `Resized`, `Moved`, `Focused`, `Unfocused`, `ScaleChanged`, `KeyDown`, `KeyUp`, `TextInput`, `MouseDown`, `MouseUp`, `MouseMove`, `MouseWheel`)
   - `BrowserModifiers` (`shift`, `ctrl`, `alt`, `meta` as `BrowserModifierFlag`)
   - `BrowserWindowEvent` (`kind`, `x`, `y`, `width`, `height`, `wheel_x`, `wheel_y`, `button`, `keycode`, `scancode`, `text_ch`, `modifiers`)
2. **Shell, Chrome & Bookmarks (`src/app/browser/browser_types.spl`, `navigation_controller.spl`, `bookmark_store.spl`, `interactive_shell.spl`):**
   - `BrowserBackendChoice` (`Auto`, `Vulkan`, `Cpu`)
   - `BrowserFocusTarget` (`AddressInput`, `ChromeControl`, `PageContent`)
   - `ChromeHitTarget` (`BackButton`, `ForwardButton`, `RefreshStopButton`, `SecurityBadge`, `AddressInput`, `GoButton`, `BookmarkButton`, `BookmarkEntry(index: i32)`, `ContentViewport`, `None`)
   - `ChromeRect`, `ChromePoint`, `BrowserChromeLayout`
   - `BookmarkStoreStatus` (`Loaded`, `InitializedEmpty`, `Saved`, `CorruptFile`, `IoError`)
   - `BrowserBookmarkRecord`, `BrowserBookmarkFile`, `BookmarkStoreResult`
3. **Security & Script Sandbox/Perf (`src/app/browser/https_credential_guard.spl`, `script_security_perf.spl`, `net/tls.spl`):**
   - `BrowserSecurityBadge` (`VerifiedHttps`, `LoopbackHttp`, `InsecureHttp`, `BlockedInvalidCertificate`)
   - `TlsFailureKind` (`None`, `UntrustedIssuer`, `HostnameMismatch`, `ExpiredOrNotYetValid`, `WeakProtocolVersion`, `ChainInvalid`, `HandshakeTimeout`, `ConnectError`)
   - `TlsVerificationOutcome`, `HttpAuthChallenge`, `OriginCredentialScope`, `CredentialCheckResult`
   - `ScriptKind` (`JavaScript`, `SimpleScript`), `ScriptSandboxReport`, `ScriptBenchSample`, `ScriptBenchReport`
4. **Vulkan / CPU / Chrome Compare (`src/app/browser/vulkan_cpu_chrome_bench.spl`):**
   - `RenderBackendKind` (`Vulkan`, `Cpu`, `Chrome`)
   - `QualityMetrics`, `ChromeCompareEntry`, `ChromeCompareReport`

### 2.2 Frozen System SSpec `step("...")` & Checker Names (Phase 2)
System spec: `test/03_system/app/browser/feature/complete_simple_web_browser_spec.spl`
Generated manual: `doc/06_spec/03_system/app/browser/feature/complete_simple_web_browser_spec.md`

- Frozen `step("...")` titles:
  1. `"launch pure-simple browser with primitive nav and bookmarks persistence"`
  2. `"verify address editing, go, back, forward, refresh, and live window automation"`
  3. `"verify tls>=1.2 cert checks, security badges, and 401 origin credential isolation"`
  4. `"verify js and simple script execution, sandbox fail-closed, loop bounds, and p50/p95 perf"`
  5. `"verify vulkan device_readback and cpu speed/quality compare against google chrome"`
- Frozen checker helpers (fail-fast `fail("... oracle not wired")` if incomplete):
  - `check_browser_nav_and_bookmarks_sdn`
  - `check_browser_https_tls_and_401_isolation`
  - `check_browser_script_sandbox_and_fuel`
  - `check_browser_vulkan_cpu_chrome_compare`

---

## 3. Parallel Lanes & Strict Disjoint File Ownership

| Lane ID | Worktree & Branch | Exclusive Owned Files | Merge Role | Gate Criteria |
|---|---|---|---|---|
| **Phase 1** (Docs) | `/Users/ormastes/work/simple_web_browser_complete` (`work/complete-simple-web-browser-vulkan-cpu-20261130`) | `doc/07_guide/app/simple_web_browser_fable_guide.md`, `doc/01_research/local/complete_simple_web_browser_vulkan_cpu.md`, `doc/03_plan/agent_tasks/complete_simple_web_browser_vulkan_cpu.md`, `doc/04_architecture/ui/complete_simple_web_browser_vulkan_cpu.md`, `doc/05_design/ui/complete_simple_web_browser_vulkan_cpu.md` | Baseline docs commit before integration | All 5 docs committed cleanly; 0 `simple` builds in Phase 1 |
| **Lane B1** (`Shell / Nav / Bookmarks`) | `/Users/ormastes/work/browser_lane_shell` (`work/browser-shell-nav-bookmarks-20261130`) | `src/app/browser/browser_types.spl`, `src/app/browser/navigation_controller.spl`, `src/app/browser/bookmark_store.spl`, `src/app/browser/interactive_shell.spl`, `src/app/browser/gui_window.spl`, `src/app/browser/render_adapter.spl`, `src/app/browser/render_lane.spl`, `src/app/browser/main.spl`, `test/01_unit/app/browser/browser_navigation_bookmark_spec.spl` | Shell & UX owner | `gui_window.spl` stays isolated; `Go/Back/Forward/Refresh/Address/Bookmarks` work; `bookmarks.sdn` + JSON export/import; unit specs pass |
| **Lane B2** (`HTTPS / JS / SimpleScript Security & Perf`) | `/Users/ormastes/work/browser_lane_sec_script` (`work/browser-https-script-security-perf-20261130`) | `src/app/browser/https_credential_guard.spl`, `src/app/browser/script_security_perf.spl`, `src/lib/gc_async_mut/gpu/browser_engine/net/tls.spl`, `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl`, `src/lib/nogc_sync_mut/js/engine/interpreter_eval.spl`, `src/lib/nogc_sync_mut/js/engine/interpreter_exec.spl`, `src/lib/gc_async_mut/gpu/browser_engine/script/script_runner.spl`, `test/01_unit/app/browser/browser_https_credential_and_script_security_spec.spl` | Security & script owner | TLS >= 1.2 + real SFFI telemetry + typed failure; `401`/redirect origin isolation; `NATIVE_NODE_*` guarded; `while(true){}` abort `Err`; JS/SimpleScript p50/p95 `.sdn` |
| **Lane B3** (`Vulkan / CPU / Chrome Compare`) | `/Users/ormastes/work/browser_lane_vk_chrome_perf` (`work/browser-vulkan-cpu-chrome-perf-20261130`) | `src/app/browser/vulkan_cpu_chrome_bench.spl`, `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`, `scripts/check/run-simple-browser-vulkan-cpu-chrome-compare.shs`, `test/01_unit/app/browser/browser_vulkan_cpu_quality_perf_spec.spl`, `doc/08_tracking/perf/simple_browser_vulkan_cpu_chrome_compare.sdn`, `doc/01_research/local/simple_browser_vulkan_cpu_chrome_compare_2026-11-30.md` | Perf & visual quality owner | MoltenVK `libsimple_gpu_vulkan.dylib` staged; honest `device_readback` Vulkan + CPU fast path + real Chrome `--headless=new` compare; PNGs + SHA-256 + PSNR/delta in `.sdn` |
| **Phase 2** (`Integration & Live Window Verify`) | `/Users/ormastes/work/simple_web_browser_complete` (`work/complete-simple-web-browser-vulkan-cpu-20261130`) | Merge B1 + B2 + B3; wire `SecurityBadge` / `https_credential_guard` / `window_state.spl` compatibility cleanly; add `test/03_system/app/browser/feature/complete_simple_web_browser_spec.spl`, `doc/06_spec/03_system/app/browser/feature/complete_simple_web_browser_spec.md` | Merge owner & verifier | Native `simple_browser` build (`< 2` gate); live `.app` macOS window + `cliclick`/`osascript` + `screencapture` PNGs; all guards + Pro reviewer (`P0=0, P1=0`) + `--admin --merge` |

---

## 4. Merge Order & Phase 2 Integration Protocol

1. **Commit Phase 1 Docs** in `/Users/ormastes/work/simple_web_browser_complete` (`0` builds).
2. **Wait for Coordinator Signal** confirming B1, B2, and B3 commit SHAs are ready.
3. **Integrate Disjoint Lanes:**
   - Cherry-pick/merge **Lane B2** (security/TLS/JS engine foundation) and **Lane B3** (Engine2D software optimization + compare harness) first.
   - Cherry-pick/merge **Lane B1** (browser shell/nav/bookmarks) and wire B1's chrome security badge directly to B2's `BrowserSecurityBadge` / `https_credential_guard` and ensure `window_state.spl` has no conflicting dead code or broken tests.
   - Rebase onto `origin/release/1.0.0`.
4. **Native Build & Live macOS Window + Input Automation:**
   - Verify host-wide `simple native-build` count `< 2` before building `simple_browser`.
   - Stage MoltenVK `libsimple_gpu_vulkan.dylib` alongside `build/sffi/libspl_winit.dylib` + `build/sffi/libspl_metal.dylib`.
   - Open the native `simple_browser` via temporary `.app` bundle, obtain `AXWindowNumber`, capture `simple_browser_vulkan_live_before.png`, drive real mouse & keyboard via `/opt/homebrew/bin/cliclick` + `osascript` (`keystroke`: click Address Input -> type URL -> Go -> Bookmark -> Back -> Refresh), and capture `simple_browser_vulkan_live_after.png` and `simple_browser_cpu_live_after.png`.
   - Confirm exclusively with coordinator before taking desktop focus so no other `.app` window test runs concurrently.
5. **Run Full Verification & Guards:**
   - `sh scripts/check/run-simple-browser-vulkan-cpu-chrome-compare.shs`
   - Unit + system SSpec suites (including HTTPS credential + JS/SimpleScript sandbox/perf + generated `doc/06_spec/.../*.md`).
   - `sh scripts/check/check-primitive-api-added.shs`
   - `sh scripts/audit/direct-env-runtime-guard.shs --working` & `--staged`
   - `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`
6. **Independent Review & Merge:**
   - Spawn independent Fable/Carbon Pro (`TypeName: "research", Model: "pro"`) reviewer on exact PR diff; resolve until `P0=0, P1=0`.
   - Push `work/complete-simple-web-browser-vulkan-cpu-20261130`, open PR targeting `release/1.0.0`, post review comment, and land via `env -u GITHUB_TOKEN -u GH_TOKEN gh pr merge <n> --admin --merge`.
