# Carbon Architecture — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)  
**Baseline:** `origin/release/1.0.0 @ 49fb9e2bc99f680eb2231195b555e13b3e9c6abe`

---

## 1. MDSOC Layered Separation (Zero-Pack-Churn Pure-App Design)

```mermaid
flowchart TD
  subgraph L0["Pure Leaf Domain & UI Models (std.common.* only, <180 closure)"]
    MR["workbench/mouse_router.spl"]
    HP["workbench/host_picker.spl"]
    SL["workbench/session_launcher.spl"]
    HS["workbench/host_setup.spl"]
    RPW["workbench/remote_pane_writer_v1.spl"]
    RPV["workbench/remote_pane_view_v1.spl (V6 fallback)"]
  end

  subgraph L1["SoSix Orchestrator Services (src/app/orchestrator/*.spl)"]
    CFG["server_config_load_v1.spl"]
    WD["caret_worker_dispatch_v1.spl"]
    PM["caret_pane_mux_v1.spl"]
    SVC["caret_session_service_v1.spl"]
    GW["controller_gateway_v1.spl + server_ssh_transport_v1.spl"]
  end

  subgraph L2["Thin Caret Shell (src/app/llm_caret/)"]
    CSO["cs_orchestrator_v1.spl"]
    CSD["cs_dashboard.spl"]
    CSM["cs_main.spl"]
  end

  L2 --> L1
  L2 --> L0
  SVC --> WD
  SVC --> PM
  SVC --> CFG
  SVC --> GW
```

## 2. Authority & Role Separation

1. **Client (`CS` on A or B):** Owns local UI state, layout hit-boxes, mouse decoding, per-session composer drafts, `Local` session creation, and read-only/writer client cursors. Cannot self-promote to `Writer` or fabricate a worker receipt.
2. **Controller (`caret-serve` on A):** Owns host inventory (`ListHosts`/`Probe`), `request_uid -> CaretLaunchPlanV1` persistence, capacity reservations, worker dispatch + receipt validation, and `CaretWriterLeaseV1` epoch allocation. In `--disable-direct-local` mode, refuses any local `/launch` fallback.
3. **Worker (`sim-a` on A, `worker-b` on B):** Owns workspace/worktree materialization, container lifecycle (`podman-rootless` / host engine), `smux` PTY bridge, per-client bounded output rings (`64` frames / `256 KiB`), input sequence deduplication, and writer-fenced resize.
4. **SSH Provisioning Boundary:** Used interactively for `Verify -> Connect -> Check -> Review -> Provision -> Enroll -> Client -> Test` without retaining passwords, then relies on separately provisioned keys/tokens for noninteractive transport.
