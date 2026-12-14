# System Test Plan — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Date:** 2026-12-14 (KST)
**Source Decision Plan:** [caret_suite_tui_and_container_orchestrator_2026-12-14.md](../release/1.0.0/caret_suite_tui_and_container_orchestrator_2026-12-14.md)
**Carbon Replan:** [caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md](../release/1.0.0/caret_suite_tui_and_container_orchestrator_carbon_review_replan_2026-12-14.md)

---

## Verification Matrix (`CSO-01` – `CSO-10`)

| SSpec ID | Layer | Spec Path | Manual Path (`doc/06_spec/...`) | Key Assertions |
|---|---|---|---|---|
| **CSO-01** | Unit | `test/01_unit/app/llm_caret/cso_01_config_parity_spec.spl` | `doc/06_spec/01_unit/app/llm_caret/cso_01_config_parity_spec.md` | Explicit config, env precedence, `SIMPLE_SERVERS_SDN` without HOME, `SIMPLE_HOST_SERVER_CONFIG` override & child parity, Local survival on invalid remote config |
| **CSO-02** | Unit | `test/01_unit/app/llm_caret/cso_02_target_mouse_keyboard_parity_spec.spl` | `doc/06_spec/01_unit/app/llm_caret/cso_02_target_mouse_keyboard_parity_spec.md` | Creation target independent of session click, stale/offline placement guard, `Local · B` vs `worker-b · managed`, keyboard/mouse `CaretUiActionV1` parity |
| **CSO-03** | TUI | `test/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.spl` | `doc/06_spec/01_unit/app/llm_caret/cso_03_tui_geometry_dialogs_mouse_spec.md` | `80×24`, `120×40`, `160×48` geometry, CJK/Korean cell width, topmost dialog clipping, SGR mouse press/release/wheel/drag, layout revision check, zero click leakage |
| **CSO-04** | Setup | `test/01_unit/app/llm_caret/cso_04_ssh_host_setup_wizard_spec.spl` | `doc/06_spec/01_unit/app/llm_caret/cso_04_ssh_host_setup_wizard_spec.md` | New/changed host key, capture suspension, cancel, wrong password (no auto-retry), MFA, no-TTY fallback, missing runtime, arch mismatch, atomic rollback, 4 lifecycle verbs, zero secret canary in logs/SDN |
| **CSO-05** | Integration | `test/02_integration/app/orchestrator/cso_05_worker_routing_receipts_quota_spec.spl` | `doc/06_spec/02_integration/app/orchestrator/cso_05_worker_routing_receipts_quota_spec.md` | Forced `sim-a` routing (`--disable-direct-local`), mismatched worker receipt rejection, UID idempotency vs changed-content error, quota exhaustion, stale/expired placement |
| **CSO-06** | Integration | `test/02_integration/app/orchestrator/cso_06_isolation_arch_group_retry_spec.spl` | `doc/06_spec/02_integration/app/orchestrator/cso_06_isolation_arch_group_retry_spec.md` | Per-writer writable worktree, read-only reviewer, arch mismatch without host fallback, provider unavailable vs started, 2-row concurrent failure + single-row retry |
| **CSO-07** | Stateful | `test/02_integration/app/llm_caret/cso_07_stateful_seeded_1000_ops_spec.spl` | `doc/06_spec/02_integration/app/llm_caret/cso_07_stateful_seeded_1000_ops_spec.md` | 1,000 deterministic seeded ops across 5 logical hosts: zero wrong deliveries, zero simultaneous writers, cached switch p95 `<= 100 ms` at 50 sessions |
| **CSO-08** | System | `test/03_system/app/orchestrator/feature/cso_08_stage_a_simulated_worker_spec.spl` | `doc/06_spec/03_system/app/orchestrator/feature/cso_08_stage_a_simulated_worker_spec.md` | Stage A isolated controller A + `sim-a` + `CS-A1`/`CS-A2` loopback PTY/Korean/paste/resize/handoff/dedup/restart + gated Linux rootless Podman lane |
| **CSO-09** | System | `test/03_system/app/orchestrator/feature/cso_09_stage_b_ssh_worker_spec.spl` | `doc/06_spec/03_system/app/orchestrator/feature/cso_09_stage_b_ssh_worker_spec.md` | Stage B two-way remote CS + `worker-b` orchestration, diff export, viewer denial, link vs worker vs provider failure differentiation + live LAN/SSH verification |
| **CSO-10** | Resilience | `test/02_integration/app/orchestrator/cso_10_resilience_partition_no_replay_spec.spl` | `doc/06_spec/02_integration/app/orchestrator/cso_10_resilience_partition_no_replay_spec.md` | Uncertain launch reconciliation, service restart generation bump, gap snapshot resync, immediate read-only + age label, expired writer handoff, zero input replay |
