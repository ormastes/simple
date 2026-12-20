# Architecture — Simple Browser Production & Web Compatibility (Carbon v1)

**Date:** 2026-12-08 (KST)
**Status:** Active (v1)
**Branch / Base:** `release/1.0.0` at `64b7d8c82b8` (continuing from `4c18dc23bdb`)
**Review & Replan:** [simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md](../../03_plan/ui/web_browser/simple_browser_production_and_web_compatibility_carbon_review_replan_2026-12-08.md)
**Detail Design:** [simple_browser_production_web_compatibility_carbon_design_2026-12-08.md](../../05_design/ui/web/simple_browser_production_web_compatibility_carbon_design_2026-12-08.md)
**GUI Theme & Wave W1-W4 Design:** [simple_browser_gui_theme_carbon_design_2026-12-08.md](../../05_design/ui/web/simple_browser_gui_theme_carbon_design_2026-12-08.md)

---

## 1. Multi-Process Broker, Renderer & Qualification Topology

Separates privileged OS/profile/window ownership from untrusted web content and keeps qualification harnesses outside `src/app/cli/main.spl` closure (`<= 1669`).

```mermaid
flowchart TD
    User["User / Native OS Events (gui_window.spl)"] --> Shell["Trusted Browser Shell (src/app/browser/main.spl)"]
    Agent["Caret / MCP / CLI (src/app/browser/service/cli_access.spl)"] --> Broker["BrowserServiceBroker (broker.spl + ipc_auth.spl)"]
    Shell --> Broker
    Broker -->|"Origin-scoped Fetch + TLS >= 1.2"| Net["Sandboxed Network Owner (net/fetch.spl + net/tls.spl)"]
    Broker -->|"RenderSurfaceLeaseV1 + UiAccessSnapshot IPC"| Worker["browser_renderer_worker (Sandboxed per-Origin/Site)"]
    Worker -->|"Shared DOM & Scheduling (D01-D14)"| Script["JS (vm_object_store/JIR) + Page SimpleScript + WASM"]
    Worker -->|"Incremental DomIdentityIndex + Style + Layout"| Tracks["CompositedTrackTableV1 -> TileLanePlan"]
    Tracks -->|"DrawIrCommand + Readback Provenance"| E2D["Engine2D (Software / SIMD / Vulkan / CUDA)"]
    E2D -->|"Shared ARGB Surface Lease"| Shell
    Qual["Qualification Runner (src/app/browser_qual/, Outside CLI Closure)"] -->|"OS/WebDriver Input + Heartbeat"| Broker
    Qual -->|"Pinned CDP (Animation + LayerTree + Capture)"| Chrome["External Chrome Reference (159.0.8154.6+)"]
    Qual -->|"SHA-256 Verified Loopback WARC"| CAS["Out-of-Repo CAS Corpus & Failure Artifacts"]
    Qual -->|"SDN Receipts + perf_joint_compare_v1"| Policy["qual_policy_v1.spl + browser_production_compat_policy_v1.sdn"]
```

---

## 2. Carbon 16-Pack & Binary Ownership Boundaries

| Component | Repository Path | Carbon Pack / Binary | ABI & Closure Rule |
|---|---|---|---|
| **Browser Qual Policy & Gate Evaluator** | `config/ui/browser_production_compat_policy_v1.sdn`, `src/app/browser/qual_policy_v1.spl` | App (`simple_browser` / `browser_qual`) | Uses `std.nogc_sync_mut.io.file_ops` only; zero `simple_common`/`simple_gc_async_mut` ABI churn; zero `cli/main.spl` closure imports. |
| **Trusted Browser Shell & Service Broker** | `src/app/browser/`, `src/app/browser/service/` | App binary | `gui_window.spl` imports zero `browser_engine`/`web` modules; `BrowserServiceBroker` owns profile partitions, grants, `bookmarks.sdn`, and control leases. |
| **Semantic Access & Execution Contracts** | `src/lib/common/ui/access_browser.spl`, `src/lib/common/exec_contract/` | `simple_common` (`1.9.0`) | `exec_contract/` stays `<= 10` files; `D01-D14` invariants preserved; `AbiValueKind` codes `1..5` immutable. |
| **JS Engine & Object Store** | `src/lib/nogc_sync_mut/js/engine/` | `simple_nogc_sync_mut` (`1.7.0`) | `JsRuntime.new_browser()` (`node_compat_enabled = false`); no `_eval_browser_host_fast_path` shortcut on benchmarked/corpus runs; shape-guarded JIR lowering via shared IR (`TODO 584`). |
| **Session, DOM, TLS, Layout, Tile & Compositor** | `src/lib/gc_async_mut/web/`, `src/lib/gc_async_mut/gpu/browser_engine/`, `src/lib/gc_async_mut/gpu/engine2d/` | `simple_gc_async_mut` (`1.3.0`) | `BrowserSession` owns document/nav state; `simple_web_configure_media_preferences` drives CSS Media Queries Level 5 `prefers-color-scheme`/`prefers-reduced-motion`; `CompositedTrackTableV1` emits per-track `TileLanePlan` work; Engine2D enforces honest `device_readback` provenance. |
| **Unified Browser GUI Theme Authority** | `src/app/browser/gui_theme_v1.spl`, `src/app/browser/interactive_shell.spl`, `src/app/browser/render_adapter.spl` | App binary (`simple_browser`) | Consumes `ThemeRenderSnapshot` (`fluid_light`, `fluid_dark`, `aetheric_dark`) and `WmChromeColors` (`aqua_light`), emits `data-wm-theme-*` + `hosted-theme-init-v1` wire, keeps `gui_window.spl` & `browser_types.spl` free of `browser_engine`/`web` imports. |
| **Qualification Runner & WARC Replay** | `src/app/browser_qual/` (`corpus_cas_v1.spl`, `composited_motion_oracle_v1.spl`, `perf_paired_runner_v1.spl`) | Standalone `browser_qual` binary | Excluded from `src/app/cli/main.spl` closure (`<= 1669`); drives self-hosted `bin/release/<triple>/simple` (seed flagged diagnostic-only). |

---

## 3. Composited Motion & Render Pipeline (`CompositedTrackTableV1` -> `TileLanePlan`)

```mermaid
flowchart LR
    Input["Native Input / CDP VirtualTime / Scroll"] --> Script["JS / SimpleScript / Event Dispatch"]
    Script --> Dom["DomIdentityIndex (Incremental Topology/Attr Revisions)"]
    Dom --> Style["Style Cascade & Trigger Extraction (transform/opacity/position/overflow)"]
    Style --> Layout["Retained Fragment Layout"]
    Layout --> Comp["CompositedTrackTableV1 (SoA Track IDs, Clock Domains, Bounds)"]
    Comp -->|"Per-Track Dirty Damage"| Plan["TileLanePlan (256px CSR TileBins + Backward Occluder)"]
    Plan --> Present["Engine2D Present / Out-of-Band Readback Oracle"]
```

- **Timing Separation:** The smoothness timing cohort measures `Input -> Present` (including compositor queue wait) with zero per-frame D2H readback. Out-of-band verification snapshots and FNV-1a tile checksums run on the verification cohort so readback never contaminates 60 Hz (`p95 <= 16.7 ms` at 4K) measurements.

---

## 4. Two-Tier CAS Corpus Storage & OS Sandbox Matrix

1. **In-Repo Git Footprint (Bounded):** Only `config/ui/browser_production_compat_policy_v1.sdn`, sealed corpus index manifests (`simple.browser-corpus-manifest/v1`), and `<= 25` deterministic M0 HTML/CSS/JS micro-fixtures live in git (`check-tree-size-push.shs` compliant).
2. **External CAS Shards:** All 1,500-site WARC files, regional font packs, and failure screenshots/video diffs reside in CAS keyed by `SHA-256`. Missing or mismatched digests fail closed (`ENV_BLOCKED` / `CAS_INTEGRITY_ERROR`).
3. **Per-OS Sandbox Enforcement:**
   - **Linux:** User/mount/net namespaces + `seccomp-bpf` syscall filter on `browser_renderer_worker`.
   - **macOS:** Seatbelt sandbox profile reusing `src/app/macos_sandbox_worker/` patterns + MoltenVK ICD isolation.
   - **Windows:** Restricted token + `JobObject` memory/process caps + `AppContainer` boundary.
