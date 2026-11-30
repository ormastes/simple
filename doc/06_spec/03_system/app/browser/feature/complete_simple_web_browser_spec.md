# Complete Pure-Simple Web Browser

> End-to-end executable specification for the Pure-Simple web browser built on `browser_engine`, `BrowserSession`, `GuiRenderer`, `VulkanBackend` (MoltenVK), and CPU `SoftwareBackend`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Complete Pure-Simple Web Browser

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/browser/feature/complete_simple_web_browser_spec.spl` |
| Updated | 2026-11-30 |
| Guide | `doc/07_guide/app/simple_web_browser_fable_guide.md` |
| Plan | `doc/03_plan/agent_tasks/complete_simple_web_browser_vulkan_cpu.md` |

## Scenarios

### Complete Pure-Simple Web Browser

#### should REQ-001 REQ-002 REQ-003 REQ-004 drive primitive nav, editable address input, bookmarks.sdn, and gui_window isolation

- launch pure-simple browser with primitive nav and bookmarks persistence
  - Expected: `BrowserShellSession.create_headless` starts on `simple://home` with `Simple` badge and `gui_window.spl` contains zero `browser_engine` or `BrowserSession` imports.
- verify address editing, go, back, forward, refresh, and live window automation
  - Expected: Clicking `AddressInput`, typing, backspace editing, `Enter`/`Go`, bookmark toggle, `bookmarks.sdn` reload, explicit JSON export/import, and `SoftwareBackend` frame rendering all pass.

#### should REQ-005 REQ-006 enforce TLS>=1.2 certs, security badges, and 401 origin isolation before HTTP delivery

- verify tls>=1.2 cert checks, security badges, and 401 origin credential isolation
  - Expected: TLS 1.2 and TLS 1.3 pass with `verified-https`; TLS 1.1 downgrade blocks before HTTP content (`BlockBeforeContent`); loopback/plaintext classify as `loopback-http`/`insecure-http`; hybrid PQC enforces TLS 1.3 minimum; `BrowserNavigationController` exposes `HTTPS`/`Cert Blocked`; `401` credentials remain scoped to `(scheme, host, port)` and cross-origin / `https->http` redirects strip sensitive headers.

#### should REQ-007 REQ-008 execute JS and SimpleScript safely with bounded fuel and benchmark telemetry

- verify js and simple script execution, sandbox fail-closed, loop bounds, and p50/p95 perf
  - Expected: Both JS (`JsRuntime.new_browser()`) and SimpleScript functional checks pass, sandbox suite blocks escape/infinite-loop vectors (`passed_count == total_count`), and `p50_us`/`p95_us` reports serialize cleanly as SDN by default and JSON explicitly.

#### should REQ-009 REQ-010 compare Vulkan device_readback and CPU rendering honestly against Google Chrome

- verify vulkan device_readback and cpu speed/quality compare against google chrome
  - Expected: Compare receipt `doc/08_tracking/perf/simple_browser_vulkan_cpu_chrome_compare.sdn` records genuine Vulkan `device_readback`, CPU, and headless Google Chrome metrics (`check_browser_vulkan_cpu_chrome_compare` fails fast if Lane B3 compare evidence is not yet present).

</details>
