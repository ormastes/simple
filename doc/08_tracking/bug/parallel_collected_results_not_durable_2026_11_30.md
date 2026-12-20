# Parallel child results remain only in parent memory until the complete pool returns

- **ID:** `parallel_collected_results_not_durable_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-12-07
- **Location:** `src/lib/nogc_sync_mut/test_runner/test_runner_async.spl:485`
- **Reproducer:** `test/01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl`

## Symptom and Notes

- Root review of bounded16417file campaign: normal-pool receipts persist only after entire pool returns, so globaldeadline can lose all collected work. collect_async_result deletes reaped captures before scheduler validation and before any durable result receipt. Need uniquePID+time invocation directory, selectedruntime/options/externalrequest reference manifest once, O(1) durable per-index receipt after final ownership validation and before cleanup/next admission. No cumulative rewrites, per-file hashes, fake checkpoint progress, or counter reset.
- Approved design: defer cleanup only for scheduled owner, retain default behavior for other collectors. Persist all actual outcomes including red, NOT_RUN, and timeout as classified raw receipts, never automatic passed progress. Persistence failure retains captures and blocks new admission. Validate three serialization cases and real success/red/timeout children once. P1 diagnostics only; telemetry unavailable, no estimated qualification claims.
- First serialization regression declared3 executed3 passed2 failed1. Timeout producer error TIMEOUT after30s has no class delimiter, so canonical classifier sees unknown token and reportsERROR despite timed_outtrue. Correct same-owner producer to canonical TIMEOUT colon format, preserve classifier policy. Actualsuccess and red serialization passed and are not rerun.
- Validation: initial serialization executed3 passed2 failed1; failed timeout criterion corrected through actual collector-to-serializer helper exit0 without replaying2greens. Real3child firstattempt35.9s durably retained3results with owned tree-reaped proof; self-selected assert-ran exposed P1 missingBDD sidecar for success/red, preserved unverified. Timeout actual0passed1failed TIMEOUT retained without rerun. Baseline-options remaining2child attempt11.1s passes harness: success1/0 OK and red0/1 ERROR, independently reconciled durable files and decoded runtime/request identity. No mandatory-evidence policy was weakened.
- Final additive metadata retention copies returned trace-case events, MC/DC/degradation and resource-status strings into each receipt. Existing parser can consume valid trace sidecars before outer cleanup, so preserving returned data prevents parent-only loss. New quoted/multiline codec oracle exit0 at1.6s; actual oldgreen criteria not replayed. Docgen and documentize each1complete0stubs, deny-blocker scan exit0. Source and standalone external requests are pinned per attempt; Phase1 diagnostic, no native/MC-DC/whole-suite qualification.
- Root recovery review: counts and generic errors are insufficient after deleting red/timeout raw captures; omission count alone also loses structured detail. Repair archives bounded raw stdout/stderr/BDD bytes durably inside invocation directory for non-OK results, records exact relative archive paths and honest availability/policy, retains originals, and serializes full omission records. Green cleanup remains after validated durable receipt. New real red+timeout survival checks only; no earlier green-control replay.
- Recovery repair validated: synthetic full-omission and bounded-copy codec exit0 at1.56s; missing stderr/BDD unavailablefalse. Real red+timeout probe only, exit0 at36.06s: both0passed1failed, owned tree-reaped evidence; invocation-local raw stdout/stderr copies survive parent exit, independent SHA256s match native completion digests on all4streams. Red assertion detail and timeout-body marker retained, original captures remain; BDD honestly unavailable under plain P1. One bounded extra read per non-OK stream is necessary for durable escrow outside disposable simple_test temp namespace. Updated documentize1complete0stubs; final deny-blocker scan exit0. No earlier green-control rerun or qualification fabrication.

## Difficulty

- Level 3: Bounded per-child durable journal must preserve ownership and quarantine ordering and authenticated outcomes without O(n squared) cumulative writes

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified `begin_collected_receipts` and `persist_collected_result` in `src/lib/nogc_sync_mut/test_runner/test_runner_async.spl` and `src/lib/nogc_sync_mut/test_runner/collected_receipts.spl`.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/test_runner_new/parallel_collected_receipts_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/collected_receipts_durability_spec.spl`: 3/3 PASS
