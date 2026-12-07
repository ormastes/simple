# Directory discovery runs deliberately failing fixture controls as suite tests

- **ID:** `implicit_fixture_discovery_runs_negative_controls_2026_11_30`
- **Status:** FIXED (P2) — verified implicit fixture exclusion in std/app discovery; `test_runner_fixture_discovery_spec.spl` (2/2 PASS) and `fixture_discovery_spec.spl` (9/9 PASS, seed interpreter)
- **Severity:** P2
- **Filed:** 2026-11-30
- **Updated:** 2026-12-07
- **Location:** `src/lib/nogc_sync_mut/test_runner/test_runner_files.spl:132`
- **Reproducer:** `test/02_integration/app/test_runner_fixture_discovery_spec.spl`

## Symptom and Notes

- Before repair at edb548cd: both std and app discovery accept _spec.spl and _test.spl under implicit fixtures directories. Whole test runs include calibration red controls intended to be selected only by their owning harness. Preserve explicit fixture directory and file selection; exclude implicit fixtures in cold and cached directory discovery with visible counts.
- Canonical Simple runner on P1 build156d68b: baseline integration declared2 executed2 passed0 failed2 dropped0; both cold and cached scopes returned4 paths where2 runnable suite specs were expected. After shared fixture-scope repair: unit declared9 executed9 passed9 failed0 dropped0; integration declared2 executed2 passed2 failed0 dropped0. Both source owners report2 implicit fixture exclusions and preserve explicit directory/file/nested fixture selection. Evidence: build/verify/windows-whole-tests-20261130/fixture-discovery in the common checkout.
- Usage accounting: provider_input_tokens=unavailable; provider_output_tokens=unavailable; provider_cache_read_tokens=unavailable; provider_cache_create_tokens=unavailable; comparable_cohort_average=unavailable because per-bug provider telemetry is not exposed in this session; ratio=unavailable. No zero or estimated usage values are asserted.
- Qualification: bounded Phase1 diagnostic using the default pure-Simple test runner with no Rust test-runner override. Seed reports MC/DC absent/degraded. Whole-suite and production-runtime qualification remain owned by the parent campaign; this shard does not claim release qualification or merged closure.
- Generated manuals: each1 complete0 stubs; canonical documentization records current source hashes. Final sspec-maintain source-entry scans with deny-severity blocker exit0: unit93/100 and integration96/100 with0 blockers. Remaining findings are lifecycle metadata advice, folded pure-reference step warnings, and capture warnings with complete returned-array oracle explained. Post-test source changes are documentation/comments only; passing assertions were not rerun.

## Difficulty

- Level 2: Localized shared scope predicate plus cold and warm discovery in two existing owners; needs real directory and manifest boundary regressions
