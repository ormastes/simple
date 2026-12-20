# Carbon Detail Design — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Architecture:** [caret_suite_tui_and_container_orchestrator_carbon.md](../04_architecture/caret_suite_tui_and_container_orchestrator_carbon.md)

---

## 1. Configuration & Child Env Parity (`P0`)

- `ServerConfigLoadHooksV1(env_fn, home_fn, exists_fn, read_fn)` in `src/app/orchestrator/server_config_load_v1.spl` enables pure resolution tests across POSIX, macOS, Windows, and container profiles (`SIMPLE_SERVERS_SDN` without `HOME`).
- `cs_orchestrator_child_env_for_v1(repo_root_fallback, platform, use_source_entry, env_fn)` in `src/app/llm_caret/cs_orchestrator_v1.spl` explicitly forwards `SIMPLE_HOST_SERVER_CONFIG` (validating absolute path for `platform` and rejecting NUL/CR/LF) alongside `SIMPLE_HOST_CONFIG`, `SIMPLE_SERVERS_CONFIG`, and `SIMPLE_SERVERS_SDN`.

## 2. Pure Workbench State Machines (`P1a`, `P1c`)

- **`workbench/mouse_router.spl`**:
  - `decode_sgr_mouse_bytes_v1` parses `\x1b[<Cb;Cx;CyM` / `m` into `CaretMouseEventV1` (`Press`, `Release`, `Drag`, `WheelUp`, `WheelDown`).
  - `route_mouse_event_v1` enforces topmost dialog priority, press/release matching over the same enabled `control_id` and `layout.revision`, 400 ms double-click maximize, composer unfocus, and gated pane-relative mouse forwarding (`child_wants_mouse && viewer_holds_control`).
- **`workbench/host_picker.spl`**:
  - `CaretHostPickerStateV1` separates `creation_target_id` (default `"local"`) from `selected_session_id`. Shares capacity groups (`shared_capacity_of`), formats `"Local · <hostname>"` vs `"<worker> · managed"`, marks stale/incompatible hosts, and renders `-1` metrics as `"unavailable"`.
- **`workbench/session_launcher.spl`**:
  - `CaretSessionLauncherStateV1` maintains saved `(host_id, image_digest, provider)` profiles, per-(session, generation) composer drafts, broadcast opt-in (`broadcast_enabled = false`) with explicit recipient preview modal, and layout generation for `80×24` / `120×40` / `160×48`.
- **`workbench/host_setup.spl`**:
  - 8-step state machine (`Verify -> Connect -> Check -> Review -> Provision -> Enroll -> Client -> Test`) plus `Detach`, `RemoveFromList`, `RevokeWorker`, `Uninstall`. Zero password field anywhere in state/SDN/logs.

## 3. Worker Dispatch & Remote Pane Mux (`P1b`, `P2`)

- **`orchestrator/caret_worker_dispatch_v1.spl`** (SoSix-only):
  - `CaretWorkerInventoryRecordV1`, `CaretLaunchPlanV1`, `CaretWorkerReceiptV1`, `CaretControllerDispatchRegistryV1`.
  - Validates worker freshness, placement expiry, capacity, architecture compatibility, UID->`plan_digest` idempotency, worker-ID receipt match, per-writer worktree vs read-only reviewer mount, multi-row sibling preservation, and restart reconciliation (`RecoveryRequired` + incremented `generation`).
- **`orchestrator/caret_pane_mux_v1.spl`** (SoSix-only) & **`workbench/remote_pane_writer_v1.spl`**:
  - `CaretWriterLeaseV1`: `<= 1` writer per `(session_id, generation)`, monotonic `epoch`, `TakeControl` requires release/transfer/expiry.
  - `CaretPaneClientRingV1`: `64` frames / `256 KiB` cap; sequence gaps trigger `Snapshot` resync.
  - `pane_apply_input_v1`: rejects viewers/stale epochs/expired leases and deduplicates `input_seq`.
  - `CaretRemoteClientSessionV1`: immediate `DegradedReadOnly` on link loss, drops raw input without replay, bounded backoff (`250..8000ms`), snapshot resync before fresh writer lease.
