# Non-Functional Requirements: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`

---

- **`NFR-TRK2-001` (Latency):**
  Warm load, candidate classification resolution, v2 side-table validation, and `TrackingEstimateRollup` aggregation over a 500-row multi-database fixture must complete in `< 500 ms` in a single `O(N)` pass without repeated file re-reads or per-item subprocess spawns.
- **`NFR-TRK2-002` (Memory):**
  Peak RSS overhead during v2 side-table validation and `tracking stats` / `tracking list` execution must remain under `128 MiB`.
- **`NFR-TRK2-003` (Integrity, Concurrency & Journal Safety):**
  Fail closed on corrupt `.csm` seals, policy-listed missing `.csm` seals, non-empty pending `.wal` files, or unknown item IDs; serialize unsharded side-table mutations with `FileLock` (`5000 ms` timeout) and atomic write+seal ordering; isolate bug writes to per-bug shards (`doc/08_tracking/bug/db/<bug_id>.sdn`) leaving frozen `bug_db.sdn` byte-identical.
- **`NFR-TRK2-004` (Backward Compatibility):**
  Preserve exact primary-table column widths (`10`, `11`, `27`, `7`) and legacy `bug_difficulty` / `bug_scope` / `bug_fix_claims` / `todo_work_claims` / `feature_intake` tables so existing check scripts (`check-bug-db-table-shape.shs`, `check-tracking-db-unique-ids.shs`, `check-bug-difficulty-coverage.shs`), report generators (`bug-gen`, `todo-gen`, `feature-gen`), and Rust bootstrap seed readers continue passing without modification.
- **`NFR-TRK2-005` (Data Format Policy — SDN Default):**
  Use SDN as the canonical persistence format and default structured CLI output (`--format=sdn`), offering `--format=json` and `--format=markdown` only as explicit interoperability or human-readable output formats.
- **`NFR-TRK2-006` (MDSOC+ Layering & Pure Simple Hygiene):**
  Keep `src/lib/common/database/` (`tracking_taxonomy.spl`, `tracking_policy_v2.spl`) 100% pure with zero I/O, zero `nogc_*` imports, and zero domain->GUI/LLM dependencies; prohibit `rt_env_get` and `rt_process_run*` in app leaf modules; satisfy `scripts/check/check-lib-unit-graph.shs` and `scripts/check/gen-lib-unit-manifests.shs --check`.
- **`NFR-TRK2-007` (Honest Uncertainty & Auditability):**
  Never fabricate numeric minute estimates for `unknown`/`not_applicable` items, never auto-promote unreviewed paths to `reviewed` `common`, and require explicit `source_sha` + `evidence_ref` provenance on every passing closure receipt.
- **`NFR-TRK2-008` (Release Qualification Independence):**
  Common one-lane closure (`allowed_common_global`) applies strictly to the work-item closure decision and MUST preserve `release_qualification_independent = true` so per-OS release qualification suites cannot be silently waived.
