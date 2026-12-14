# NFRs — Caret Suite TUI & Container Orchestrator (`release/1.0.0`)

**Source Decision Plan:** [caret_suite_tui_and_container_orchestrator_2026-12-14.md](../../03_plan/release/1.0.0/caret_suite_tui_and_container_orchestrator_2026-12-14.md)  
**Companion NFRs (Preserved):** [caret_distributed_orchestrator.md](caret_distributed_orchestrator.md)

---

| ID | Category | Target & Verification Gate |
|---|---|---|
| **NFR-CSO-01** | Cached Selection Latency | At 50 sessions across 5 logical hosts, p95 selection-to-cached-frame latency `<= 100 ms` (measured in `CSO-07` / Stage bundle). |
| **NFR-CSO-02** | PTY Input-to-Echo Latency | Measured independently of LLM latency via PTY fixture: target p95 `<= 100 ms` on loopback and `<= RTT + 100 ms` on LAN. |
| **NFR-CSO-03** | Bounded Queues & Memory | Per-client output queue capped at `64` frames / `256 KiB`; slow viewers trigger `Snapshot` resync rather than stalling PTY or unbounded RSS growth. |
| **NFR-CSO-04** | Zero Credential Leakage | SSH user IDs, passwords, tokens, and raw keys are forbidden in SDN, argv, env vars exposed to untrusted children, session logs, test fixtures, and committed docs/reports. |
| **NFR-CSO-05** | SoSix & Carbon Pack Isolation | All `src/app/orchestrator/*.spl` files obey `check-orchestrator-controller-sosix-only.shs`; `src/lib/**` and `src/compiler/**` remain untouched (`0` Carbon pack version bumps). |
| **NFR-CSO-06** | Small Pure-Leaf Closures | Pure TUI, wizard, dispatch, and mux leaf modules depend only on `std.common.*` / `fs.host_path` (`< 180` module closure in unit specs). |
