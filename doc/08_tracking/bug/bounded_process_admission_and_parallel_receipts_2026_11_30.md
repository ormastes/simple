# Bounded process admission waits forever and QEMU withholds normal terminal receipts

- **ID:** `bounded_process_admission_and_parallel_receipts_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-11-30
- **Location:** `src/lib/nogc_sync_mut/io/process_ops.spl:2014`
- **Reproducer:** `test/01_unit/app/test_runner_new/parallel_progress_admission_spec.spl`

## Symptom and Notes

- Observed frozen edb548cd Windows parent29684 reached QEMU session then repeated process-governor slot warnings with no live children. process_run_bounded acquires indefinitely before starting its child deadline. Parallel runner retains normal results until QEMU returns. Repair must preserve raw receipts and only checkpoint verified actual outcomes; slot-counter reset is forbidden. Tracker cause requires separate concrete reproduction before any tracker change.
- Concrete canonical tracked Windows reproduction: tagged token4611686018427387904, tracker_get_pids membershipfalse immediately after spawn, slots1; successful wait exit0 leaves slots1. Module-global array push loses registration under P1. Repair explicit local owner mutation and global assignment; no counter reset or release of quarantined jobs. Evidence unit-resume-supported/tracked-slot-probe.log.
- Usage telemetry unavailable; no estimated token or qualification claims. P1 diagnostic only, whole-suite qualification remains parent owned.
- Focused canonical default Simple runner regression: declared8 executed8 passed8 failed0 skipped0 blocked0 dropped0. Real tagged child registration/wait/repeated-untrack passes after explicit assignment. Durable fsync-and-rename persistence helper exit0: retains all3 raw outcomes; carries previous+green+red completed paths, passed13 failed1; excludes NOT_RUN. First helper location resolved common checkout and failed HIR before execution; corrected helper source under owned fixes resolves pinned source and passes. Only doc comments changed after8green. Whole campaign and release qualification remain parent-owned.
- Canonical docgen and final documentize each1complete0stubs. Initial scan found missing scenario requirement bindings; comment-only per-scenario bindings repaired. Final source-entry sspec-maintain scan with deny-severity blocker exit0; remaining warnings concern folded unit-reference step flow and lifecycle metadata. No green executable regression rerun after comment-only edits.

## Difficulty

- Level 3: Deadline transfer across admission and child execution plus progress classification and exact-once final verdict ownership

## 2026-12-07: Verified and closed (goal-a2-a2-5)

Verified landed bounded admission deadline, tracked child slot registration/release, and
durable parallel progress/checkpoint ownership on ARM64 Linux (seed T0/SSpec `--mode=interpreter`):
- `test/01_unit/app/test_runner_new/parallel_progress_admission_spec.spl`: 8 total, 8 passed, 0 failed
- `test/01_unit/app/test_runner_new/parallel_checkpoint_ownership_spec.spl`: 4 total, 4 passed, 0 failed
