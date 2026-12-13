# System Test Plan: Simple Tracking Database v2

**Date:** 2026-12-13
**Feature ID:** `tracking_database_v2`
**System Spec:** `test/03_system/app/tracking/feature/tracking_database_v2_spec.spl`
**Generated Manual:** `doc/06_spec/03_system/app/tracking/feature/tracking_database_v2_spec.md`
**Canonical Spec:** [tracking_db_v2.md](../../05_design/infra/tracking/tracking_db_v2.md)

---

## Requirement Traceability Matrix

| Requirement / NFR | Verification Level | Test Spec & Coverage Target |
|---|---|---|
| `REQ-TRK2-001` (Frozen Base Rows: 10, 11, 27, 7) | Unit + System | `tracking_classification_spec.spl`, `bug_db_shards_spec.spl`; `check-bug-db-table-shape.shs` |
| `REQ-TRK2-002` (7 Applicabilities + 3 Confidences + Common Review Gate) | Unit + System | `tracking_taxonomy_spec.spl`, `tracking_policy_v2_spec.spl`; `tracking_database_v2_spec.spl` |
| `REQ-TRK2-003` (14 Selector Dims + OS/Arch Aliases + Rejection of `unknown`/`*`) | Unit + System | `tracking_taxonomy_spec.spl`, `tracking_policy_v2_spec.spl` |
| `REQ-TRK2-004` (18 Component Families + Affected Components) | Unit + System | `tracking_taxonomy_spec.spl`, `tracking_classification_spec.spl` |
| `REQ-TRK2-005` (16 Work Kinds + 6 Claim States) | Unit + System | `tracking_taxonomy_spec.spl` |
| `REQ-TRK2-006` (Minute Estimates + Empty-Numeric & Zero-Basis Rules) | Unit + System | `tracking_taxonomy_spec.spl`, `tracking_classification_spec.spl` |
| `REQ-TRK2-007` (8 Uniform Side Tables per Tracker) | Unit + System | `tracking_classification_spec.spl` |
| `REQ-TRK2-008` (19 Bug Shard Tables + Frozen `bug_db.sdn` Byte Identity) | Unit + System | `tracking_classification_spec.spl`, `bug_db_shards_spec.spl` |
| `REQ-TRK2-009` (Locked Byte-Preserving Upsert + `.wal` + `.csm` Seals) | Unit + System | `tracking_classification_spec.spl`, `tracking_database_v2_spec.spl` |
| `REQ-TRK2-010` (Lossless Non-Reviewed Legacy Candidate Projection) | Unit + System | `tracking_classification_spec.spl` (`common` never auto-reviewed; `platform-only` preserved) |
| `REQ-TRK2-011` (§9 Closure Policy Matrix & One-Lane Common Rule) | Unit + System | `tracking_policy_v2_spec.spl`, `tracking_database_v2_spec.spl` (all 11 `TrackingClosureVerdictV2` branches) |
| `REQ-TRK2-012` (`TrackingEstimateRollup` Known vs Unknown Separation) | Unit | `tracking_policy_v2_spec.spl` |
| `REQ-TRK2-013` (Fail-Closed Validation across All 4 DBs) | Unit + System | `tracking_classification_spec.spl` |
| `REQ-TRK2-014` (Canonical v2 CLI & SDN Default Output) | Integration + System | `tracking_database_v2_spec.spl` (`list`, `show`, `classify`, `estimate`, `acceptance`, `verify`, `close`, `stats`, `migration`) |
| `NFR-TRK2-001..008` (Latency, RSS, Integrity, Compatibility, SDN, MDSOC+, Uncertainty, Release Independence) | System + Audits | `tracking_database_v2_spec.spl`; `direct-env-runtime-guard.shs`, `check-lib-unit-graph.shs`, `gen-lib-unit-manifests.shs --check` |
