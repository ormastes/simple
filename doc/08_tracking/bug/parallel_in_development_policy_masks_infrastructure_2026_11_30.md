# Parallel runner bypasses in-development policy while sequential adjustment hides infrastructure failures

- **ID:** `parallel_in_development_policy_masks_infrastructure_2026_11_30`
- **Status:** FIXED (P2)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-12-07
- **Location:** `src/app/test_runner_new/test_runner_main.spl:1026`
- **Reproducer:** `test/01_unit/app/test_runner_new/in_development_policy_spec.spl`

## Symptom and Notes

- Actual callpath: run_tests_parallel_mode calls stdasync pool and aggregates normal_results directly; only run_single_test calls in_development_adjust. Existing adjustment folds raw timed_out or any nonempty error into ExpectedFailure, so tagged ABI/setup/resource/missingBDD failures can be neutralized. Share one canonical adjustment in std, preserve explicit-file honesty, admit only verified case-failure protocol and reject infrastructure.
- Approved ordering: native ownership validation and unchanged durable RAW receipt/capture first, canonical adjustment second, separate durable O(1) policy receipt linking raw index before cleanup/aggregation. Policy counts are verdict-only, never execution-pass proof. Cleanup uses raw outcome; policy-write failure preserves captures and blocks admission. New focused genuine unfinished control, explicit negative, infrastructure negative; no prior converged journal green replay.
- Bounded actual baseline: std parallel tagged unfinished1case returnedfailed1/in_development0 (exit12), proving bypass. Canonical isolated27case directory sweep correctly neutralized genuinefailguards to0passed/27in-development. Assert-ran directory baseline returnedexit0/in-development1, illustrating unsafe broad-error neutralization; raw missing-BDD evidence will be checked explicitly in fixed actual control. Strict guard permits only existing assertion-failure protocols, rejects timeout/blocked/unsupported/omission/degradation and non-Exited resource or abnormal owned completion. No new catchall skip policy.
- Shared strict-policy unit4/4PASS at83.68s; documentize1complete0stubs, scan88/100 with0blockers. Canonical exact-source27guard sweep after sharedhelper change:0passed/27in-development. Actual firstparallel sweep genuinefailure neutralized1 with raw failed1/proof/captures retained and separatepolicyreceipt; explicit negative separately completed honestly in boundaryprobe. Required-BDD-negative actual criterion pending: same-process control could not spawn after leaked tracked quota. Do not count admission failure as explicit-case or missingBDD proof. Feature not READY; root excludes main/async policy hunks from independently successful selector/journal commits.
- Acceptance converged with retained four unit PASS and genuine directory sweep neutral0passed/1in_development, explicit negative honestfailed1, plus new cycle5 actual required-BDD-negative PASS9.97s: failed1/in_development0, structured BDD unavailable error remains infrastructure. Raw native ownership completion/capture hashes and immutable rawlink validated. Two repeated actual pools independently prove tracker slots released without reset. No prior green replay; no native qualification. State fixing pending combined verification.

## Difficulty

- Level 3: Share existing policy across orchestration owners while preserving raw evidence and rejecting broad infrastructure neutralization

## Verification 2026-12-07 (ARM64 Linux, goal-a2-8)

- Verified `in_development_decision`, `development_case_failure`, and `persist_in_development_policy` in `src/lib/nogc_sync_mut/test_runner/in_development_policy.spl` and `test_runner_async.spl`.
- Repaired `test/01_unit/app/test_runner_new/in_development_policy_spec.spl` to use dedicated `@tag:in-development` fixture `test/fixtures/test_runner/in_development_case_fixture.spl` after `builder_api_spec.spl` graduated.
- Seed T0/SSpec interpreter (`bin/local/simple test --mode=interpreter --no-db --no-session-daemon`):
  - `test/01_unit/app/test_runner_new/in_development_policy_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/in_development_policy_persistence_spec.spl`: 3/3 PASS
