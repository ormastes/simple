# SCV snapshot reuse truncated-provenance test drift after atomic bundle fail-closed hardening

Date: 2026-12-19
Status: CLOSED (P2)

## Root Cause & Contract Proof

- `e09408cce40` (PR #7087, 2026-11-06) added a 10-line test-only case in
  `test/01_unit/lib/scv/compile_snapshot_revision_reuse_acquire_spec.spl:166-174`
  that overwrote `first.provenance_path` inside an already-published final snapshot
  directory (`snapshots/<revision_id>/SCV_COMPILE_SNAPSHOT`). Even on 2026-11-06,
  `SCV_COMPILE_SNAPSHOT` was written inside PID-private `.tmp.<pid>.*` staging before
  `file_rename(staging, destination)` (`compile_snapshot.spl:1098-1110`); that case
  only passed because `compile_snapshot.spl` still called `dir_remove(planned_destination, true)`
  when `reused.valid` was false.
- One day later, `d6777d029ca` (PR #7763, 2026-11-07, Astra-reviewed,
  `fix(scv): publish complete versioned snapshot bundles atomically`) deliberately
  removed `dir_remove(planned_destination, true)` (`src/compiler/80.driver/scv/compile_snapshot.spl:1004-1006`)
  because deleting an invalid `planned_destination` could delete a concurrent in-flight
  v1 publisher or mask post-publication metadata corruption ("A competing publisher
  validates the immutable winner and removes only its own staging area; invalid final
  destinations fail closed without recursive deletion"). PR #7763 pinned that fail-closed
  contract in `test/01_unit/lib/scv/compile_snapshot_publication_gap_spec.spl` and
  `test/01_unit/lib/scv/compile_snapshot_atomic_bundle_spec.spl`, but landed source-first
  (`UNRUN`) without updating the 1-day-old `e09408cce40` case.
- A build genuinely killed mid-write before atomic rename leaves truncated provenance only
  inside its PID-private staging directory (`snapshots/.tmp.<dead_pid>.*`), which
  `scv_compile_snapshot_recover_v1` (`compile_snapshot_retention_v1.spl:60-73`, invoked at
  `compile_snapshot.spl:1012`) reaps cleanly so subsequent acquisition recovers.

## Fix

- `test/01_unit/lib/scv/compile_snapshot_revision_reuse_acquire_spec.spl`: aligned the
  truncated final-destination `SCV_COMPILE_SNAPSHOT` case with the PR #7763 fail-closed
  contract (`valid == false`, `reason == "snapshot-existing-invalid:snapshot-open-provenance-invalid"`,
  preserving the published destination without deletion).
- `test/01_unit/lib/scv/compile_snapshot_truncated_provenance_fail_closed_prevention_spec.spl`:
  added a distinct 3-scenario prevention spec verifying (1) v1 final-destination truncated
  provenance fails closed without deleting destination files/witness, (2) v2 bundle
  final-destination truncated provenance fails closed without deleting destination
  files/receipt/witness, and (3) dead-PID `.tmp.<dead_pid>.*` staging directories with
  truncated `SCV_COMPILE_SNAPSHOT` are reaped during `acquire_v1` and `acquire_v2`.

## Verification (`bin/local/simple --mode=interpreter --sequential`)

- `test/01_unit/lib/scv/compile_snapshot_revision_reuse_acquire_spec.spl`: 7/7 PASS (`outcome=OK`)
- `test/01_unit/lib/scv/compile_snapshot_truncated_provenance_fail_closed_prevention_spec.spl`: 3/3 PASS (`outcome=OK`)
- `test/01_unit/lib/scv/compile_snapshot_publication_gap_spec.spl`: 4/4 PASS (`outcome=OK`)
- `test/01_unit/lib/scv/compile_snapshot_atomic_bundle_spec.spl`: 8/8 PASS (`outcome=OK`)
