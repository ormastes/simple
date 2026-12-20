# Non-Functional Requirements – Simple 1.0 Production Readiness

**Date:** 2026-12-06  
**Status:** Active  
**Feature Requirements:** [simple_1_0_production_readiness.md](../feature/simple_1_0_production_readiness.md)

---

| ID | Category | Target | Verification Mechanism |
|---|---|---|---|
| NFR-PROD-001 | Provenance & Trust | 100% of release qualification receipts and whole-test lane receipts are stored in SDN and carry SHA-256 artifact/CLI digests and explicit producer phase >= 3. | `scripts/check/run-whole-test-lanes.shs --selftest`, `test/03_system/app/release/feature/whole_test_cli_handoff_spec.spl`, receipt v2 unit/system specs. |
| NFR-PROD-002 | SPipe Quality | Zero stub passes (`pass_todo`, tautological assertions), zero executable `.spl` files under `doc/06_spec`, and `0 stubs` from `spipe-docgen` for every added/updated spec. | `spipe-docgen --output doc/06_spec --no-index`, `find doc/06_spec -name '*_spec.spl' | wc -l` == 0, `scripts/audit/direct-env-runtime-guard.shs`. |
| NFR-PROD-003 | Reliability (Concurrency) | Bounded channel overload returns unsent value ownership in O(1) without losing messages, misreporting closure, or dropping real zero (`0`) payloads. | `test/03_system/lib/concurrent/channel_overload_spec.spl` + unit tests. |
| NFR-PROD-004 | Developer UX Latency & Safety | Interactive REPL evaluates each submission exactly once without spawning full-history replays; LSP/DAP advertise only implemented capabilities. | `test/03_system/app/repl/feature/repl_effect_isolation_spec.spl`, `test/03_system/app/tools/feature/developer_tools_contract_spec.spl`. |
| NFR-PROD-005 | Portability & Containment | Pure-Simple native builds execute on clean paths without requiring compiler source checkout; env/process facade guard passes cleanly. | `bin/simple native-build` clean-directory execution test + `scripts/audit/direct-env-runtime-guard.shs`. |
