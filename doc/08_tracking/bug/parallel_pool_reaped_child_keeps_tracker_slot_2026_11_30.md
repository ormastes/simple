# Collected native child remains tracked and holds admission after a parallel pool returns

- **ID:** `parallel_pool_reaped_child_keeps_tracker_slot_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-12-07
- **Location:** `src/lib/nogc_sync_mut/test_runner/runner_lifecycle.spl:104`
- **Reproducer:** `test/01_unit/lib/nogc_sync_mut/test_runner/parallel_pool_owner_release_spec.spl`

## Symptom and Notes

- New bounded boundary probe: before pool active0/max64; after one completed explicit negative child active1/max1 and tracker count1 containing4611686018427387904. Raw receipt observed_exit1 and owned tree_reapedtrue. Probe exit31 at9.62s. A preceding3control run passed first genuine development sweep then later pools hit finite process admission deadline, so no repeated-pool qualification claimed. No counter reset or original-parent termination.
- Static forwarding owners: std.test_runner lifecycle/tracker use nogc_async shims exporting explicit std.nogc_sync_mut owner functions; canonical lifecycle still imports tracker through forwarding alias. App tracker has stale push implementation but no actual import or duplicate-function diagnostic in this probe. Candidate minimal fix is canonical stateful internal owner imports, preserving public facades; alias cause not yet proven. Root approval required before production changes.
- Approved two-line canonical internal import experiment did not resolve issue: repeated-pool probe exit31 at11.57s, firstpool active1/tracked1 after real explicit failure1 and owned raw completion; stopped before secondpool/idempotent trial. Import changes are unproven, not a claimed fix. Root requested binding review because diagnostic lazy forwarding imports may disrupt global flat names; original3control harness has no lazy imports and separately exposed subsequent admission deadlines. Current cycles2; no reset or further speculative probe after failed experiment.
- Cycle3 diagnostic13.92s reached actual canonical poll and untrack bodies. Register assigned pid4611686018427387904 with len1 but containsfalse immediately; terminal poll kept samepid and observedexit1, calleduntrack; untrack sawlen1/containsfalse/active1, so originalguard skippedunregister/release. No unregistermarker. Membership/representation boundary is failing; exact element value/type not yet observed, no alias or global-sync cause claimed. Alltemporarytraces removed and failed2importexperiment reverted after exact-byte snapshot verification; newpolicyhunks preserved. Evidence development-policy/pool-owner-trace patch/log/receipt before-traced-restored hashes. No nextfix/probe until rootreview; cycles3of6.
- Cycle4 proves exact stored real token and scalar/typed loop equality while Array.contains falsely rejects it; literal and reparsed2^62/+1 remain distinct. Cycle5 explicit typed tracker identity workaround PASS15.33s: two actual pools each retain honest failed1 and tree_reapedtrue, active0/tracked0 between pools. Idempotent untrack preserves independently acquired slot1 then explicit release returns0. No reset, unconditional release, weakened tree proof or native qualification. Regression test/fixtures/test_runner/parallel_pool_owner_probe.spl is exact-byte retained accepted helper. Generic defect separately OPEN array_contains_highword_i64_identity_2026_11_30. State fixing pending combined verification.

## Difficulty

- Level 3: Localize canonical owner identity and terminal untrack ordering without resetting quota or releasing quarantined leases

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified explicit `_same_pid` tracker identity and idempotent `untrack_process` in `src/lib/nogc_sync_mut/test_runner/process_tracker.spl` and `src/lib/nogc_sync_mut/test_runner/runner_lifecycle.spl`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/lib/nogc_sync_mut/test_runner/parallel_pool_owner_release_spec.spl`: 2/2 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/runner_lifecycle_highword_slot_spec.spl`: 2/2 PASS
