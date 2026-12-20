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
| **CSO-W0** | `work/cso-w0-carbon-plan-config-parity-20261214` | Plan, Carbon Replan, Pipeline Docs, Inventory SDN, P0 Config Parity & `CSO-01` | `CSO-01` + `cs_orchestrator_windows_v1_spec` PASS, Repo Gates PASS, PR merged | MERGED #17274 (2026-12-14); specs `cso_01_config_parity_spec`, `cs_orchestrator_windows_v1_spec` exist; run result not re-verified 2026-12-16 |
| **CSO-W1** | `work/cso-w1-mouse-tui-host-setup-20261214` | `mouse_router`, `host_picker`, `session_launcher`, `host_setup`, `cs_dashboard`/`cs_main` wiring, `CSO-02..04` | `CSO-02`, `CSO-03`, `CSO-04` PASS, Repo Gates PASS, PR merged | MERGED with W2 in #17288 (2026-12-14); specs `cso_02/03/04` in `test/01_unit/app/llm_caret/`. Mouse arms `OpenNewSession`/`OpenHostPicker` are still unreachable (`cs_main.spl:1735` TODO); keyboard openers and dialog/picker landed #17805. SSH setup wizard (`host_setup.spl`) is not wired to real ssh: P1c BLOCKED second host |
| **CSO-W2** | `work/cso-w2-worker-dispatch-pane-writer-20261214` | `caret_worker_dispatch_v1`, `caret_pane_mux_v1`, `remote_pane_writer_v1`, `caret_session_service_v1`, `cs_orchestrator_v1`, `cs_main` writer wiring, `CSO-05..07,10` | `CSO-05`, `CSO-06`, `CSO-07`, `CSO-10` PASS, Repo Gates PASS, PR merged | MERGED with W1 in #17288; specs `cso_05/06/07/10` in `test/02_integration/`. Live on the Rust seed 2026-12-16: native launch-plan #17792, container launch-plan #17816 (`cs_orchestrator_live_spec`), second worker process #17845 (`cs_orchestrator_second_worker_live_spec`, loopback only). Spec pass counts not re-run in this doc lane |
| **CSO-W3** | `work/cso-w3-stage-a-local-verification-20261214` | `CSO-08` Stage A live multi-endpoint loopback & CLI verification | `CSO-08` PASS + live Windows loopback verified, PR merged | Stage A spec `cso_08_stage_a_simulated_worker_spec` landed in #17288. Live evidence is loopback-only second worker process (#17845), NOT a remote host. Native-server run BLOCKED (no admitted aarch64 Stage 4, todo 1445 / AC-12) |
| **CSO-W4** | `work/cso-w4-stage-b-lan-remote-orchestrator-20261214` | Live LAN SSH host setup (ephemeral in-memory auth, 0 saved creds), `CSO-09`, docs, evidence bundle & report | `CSO-09` PASS, live remote LAN session verified from CS, secret-zero PASS, PR merged | MERGED #17455 (2026-12-15) as spec `cso_09_stage_b_ssh_worker_spec`. Live LAN session BLOCKED (second host). OWNER-DECISION: non-loopback bind, native TLS, token rotation. `register-worker` refuses non-loopback (`caret_worker_dispatch_v1.spl:450-455`) |

---

## 3. Status 2026-12-16 (lane R6, doc-only)

Evidence is landed PRs and source/spec paths; spec results were not re-run for this update. Live results below were recorded by the landing lanes on the Rust seed.

- **BLOCKED:** second host (real remote worker, P1c disposable-host setup, P3/P4, todo 457); admitted aarch64 Stage 4 (todo 1445 / AC-12: any self-hosted evidence, `caret_native_loopback_spec` on a native server); host privilege (docker, bare runc, bwrap/unshare, shared-API podman).
- **OWNER-DECISION:** native TLS for the gateway and for caret-serve; non-loopback bind; token rotation; live GitHub read/publish; `simple orchestrate` verbs and reconcile (no `orchestrate` verb found, not verified).
- Landed today: #17772 dead cs modules removed; #17773 `std.ui_test.tui_pty_driver`; #17777 nav order; #17779 `/launch --container` (`cs_container_launch_live_spec`); #17781 and #17818 Kimi trust and clean 3-CLI live run; #17792 / #17816 orchestrator native and container launch-plan, zombie reap, LOG wrap; #17805 new-session dialog and host picker (`cs_launch_modal_spec`, `cs_launch_dialogs_pty_spec`); #17845 second worker process.
- Related, not this plan: scv draft gateway #17778, #17841, #17846; http_server spawn-handle-0 fix #17842 (see the scv bug record and the plan for the DB program).
