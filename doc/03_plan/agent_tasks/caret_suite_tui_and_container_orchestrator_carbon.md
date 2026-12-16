# Agent Task Breakdown — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Target Branch:** `release/1.0.0` (synchronized `49fb9e2bc99f680eb2231195b555e13b3e9c6abe`)
**Sidecar Lanes:** 4 disjoint parallel implementation lanes (`Mouse TUI Engineer`, `SSH Setup Wizard Engineer`, `Worker Dispatch Engineer`, `Remote Pane Writer Engineer`) executing simultaneously inside `C:\dev\wt\caret-orchestrator-carbon-20261214` with strict file ownership and zero `git` mutations, followed by Coordinator outer-shell wiring, review, and PR landing.
**Merge Owner:** Primary `/goal` execution session (`work/cso-w<0..4>-*-20261214`)
**Final Reviewer:** Exact-head `gh pr diff` review + Carbon 16-pack check + SoSix/env/seal audits + zero-credential scan (`P0=0`, `P1=0`) prior to `gh pr merge --admin --merge`

---

## 1. Frozen Shared Interfaces

- `ServerConfigLoadHooksV1`, `server_config_load_with_hooks_v1` (`src/app/orchestrator/server_config_load_v1.spl`)
- `cs_orchestrator_child_env_for_v1` (`src/app/llm_caret/cs_orchestrator_v1.spl`)
- `CaretMouseEventV1`, `CaretLayoutSnapshotV1`, `CaretUiActionV1`, `decode_sgr_mouse_bytes_v1`, `route_mouse_event_v1` (`src/app/llm_caret/workbench/mouse_router.spl`)
- `CaretHostEntryV1`, `CaretHostPickerStateV1` (`src/app/llm_caret/workbench/host_picker.spl`)
- `CaretSessionLauncherStateV1` (`src/app/llm_caret/workbench/session_launcher.spl`)
- `CaretHostSetupWizardV1`, `host_setup_assert_no_secret_v1` (`src/app/llm_caret/workbench/host_setup.spl`)
- `CaretWorkerInventoryRecordV1`, `CaretLaunchPlanV1`, `CaretWorkerReceiptV1`, `CaretControllerDispatchRegistryV1` (`src/app/orchestrator/caret_worker_dispatch_v1.spl`)
- `CaretWriterLeaseV1`, `CaretPaneOutputFrameV1`, `CaretPaneMuxRegistryV1` (`src/app/orchestrator/caret_pane_mux_v1.spl`)
- `CaretRemoteClientSessionV1` (`src/app/llm_caret/workbench/remote_pane_writer_v1.spl`)

---

## 2. Wave Assignment (`CSO-W0` – `CSO-W4`)

| Wave | Branch | Primary Scope | Acceptance Gate | Status |
|---|---|---|---|---|
| **CSO-W0** | `work/cso-w0-carbon-plan-config-parity-20261214` | Plan, Carbon Replan, Pipeline Docs, Inventory SDN, P0 Config Parity & `CSO-01` | `CSO-01` + `cs_orchestrator_windows_v1_spec` PASS, Repo Gates PASS, PR merged | IN_PROGRESS |
| **CSO-W1** | `work/cso-w1-mouse-tui-host-setup-20261214` | `mouse_router`, `host_picker`, `session_launcher`, `host_setup`, `cs_dashboard`/`cs_main` wiring, `CSO-02..04` | `CSO-02`, `CSO-03`, `CSO-04` PASS, Repo Gates PASS, PR merged | PENDING |
| **CSO-W2** | `work/cso-w2-worker-dispatch-pane-writer-20261214` | `caret_worker_dispatch_v1`, `caret_pane_mux_v1`, `remote_pane_writer_v1`, `caret_session_service_v1`, `cs_orchestrator_v1`, `cs_main` writer wiring, `CSO-05..07,10` | `CSO-05`, `CSO-06`, `CSO-07`, `CSO-10` PASS, Repo Gates PASS, PR merged | PENDING |
| **CSO-W3** | `work/cso-w3-stage-a-local-verification-20261214` | `CSO-08` Stage A live multi-endpoint loopback & CLI verification | `CSO-08` PASS + live Windows loopback verified, PR merged | PENDING |
| **CSO-W4** | `work/cso-w4-stage-b-lan-remote-orchestrator-20261214` | Live LAN SSH host setup (ephemeral in-memory auth, 0 saved creds), `CSO-09`, docs, evidence bundle & report | `CSO-09` PASS, live remote LAN session verified from CS, secret-zero PASS, PR merged | PENDING |
