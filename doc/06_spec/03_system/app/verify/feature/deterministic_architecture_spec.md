# Deterministic Architecture for AI Development — System Specification Manual

**Executable Spec:** `test/03_system/app/verify/feature/deterministic_architecture_spec.spl`  
**Architecture:** `doc/04_architecture/infra/deterministic_architecture_for_ai_development.md`  
**Bug DB Research:** `doc/01_research/local/deterministic_architecture_bug_db_prevention.md`

## Overview

This system specification exercises the end-to-end Deterministic Architecture pipeline:

1. **Domain-Free Fast Compilation & Slim Seam (`FE-01..05`, `BE-01..03`, `PROF-01..02`):**
   - `BlockRegistry` projects into an immutable `SessionBlockCatalog` whose `has_active_domains()` is `false` when no domain regions are imported, keeping normal/fast compilation free of provider loading and C2–C4 overhead.
   - Importing `compute.tile` binds `stile` locally and catches unimplemented semantic ops early at V2 preflight with `E-DOM-021`.
2. **Common Verification DSL -> TLA+ Export -> Scoped Receipt -> Lean Audit (`TLA-01..08`, `LEAN-01..04`, `TRUST-01..04`):**
   - `parse_verify_region` lowers `verify{ ... }` into `TransitionModelIr` + `TheoremIr`.
   - `export_transition_model_to_tla` emits deterministic `.tla`/`.cfg` with `Next == Work \/ (Terminal /\ UNCHANGED vars)` and `CHECK_DEADLOCK TRUE`.
   - `classify_tlc_run` + `qualify_scoped_receipt` validate `-tool` protocol completion frames and enforce non-promotion from bounded `PassedWithinScope` to `ModelProven` or `ArtifactVerified`.
   - `verify_dsl_bridge` binds exact proposition digests and rejects `sorry` holes or unapproved native axioms.
3. **Native TLA+ Models, Strict MDSOC+, Diagnostic-Only Runtime Scans, STile & Unified CLI (`ARCH-01..04`, `INV-01..08`, `TILE-01..03`, `BOOT-01..02`):**
   - Verifies `spec/tla/{BuildRunner,BuildRunnerProd,ProviderLoader,FileLockProtocol}.tla`.
   - Enforces `ARCH-OS-001` and strict managed endpoint coverage.
   - Proves `InvariantRuntimeProfile.Fast` refuses full scans while atomic `O(k)` delta updates succeed.
   - Verifies `stile{}` + `nv{}` provider separation and unified `verify` CLI grammar.
4. **2026-11-30 Follow-Up Bug-DB Prevention & Carbon DOD Integration (Lanes C1–C3):**
   - Verifies `run_deterministic_ai_rules_batch` (C1 single-pass `DetSourceIndex` + `DET011`/`DET012` + `DET005`/`DET008`/`DET009` extensions) detects bugs under `DefaultLint` while `NormalBuild` (`lint_apply_fast_profile`) records `0` rule invocations.
   - Verifies C2 `BuildRunnerProd.tla` (`MonotonicBatchPass`, `NoEvictActiveSessionEntries`), `FileLockProtocol.tla` (`ReclaimGuardSafety`), `cache_equivalence` (`E-CACHE-002`, `E-CACHE-003`, path canonicalization), and `calibrate_worker_memory_budget` (`E-MEM-001`).
   - Verifies C3 `preflight_preclosed_source_inventory` (`E-INV-001`), `preflight_capacity_probe_fail_closed` (`E-CAP-001`), and `check_baseline_ratchet` (`ARCH-RATCHET-001`).
