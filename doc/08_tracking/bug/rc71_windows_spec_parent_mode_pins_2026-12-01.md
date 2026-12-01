# RC71 Windows spec-parent mode pins differ from the calibrated child

Date: 2026-12-01. Status: source discrepancy identified; binary cause not isolated.

The official RC71 full CLI (SHA-256
`3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`)
reported `bdd-evidence-unavailable`, child exit 1 and zero executed examples for
all three canonical green/red/empty controls. The Git fixture included the
original RC71 `src/lib` and assurance capsule from
`8d226d6a95bdcd854be5c912e1ffa54781485a84`. These are infrastructure errors,
not passing negative controls. The three parent processes were concurrent;
each requested sequential internal execution. No causal concurrency claim is made.

A direct invocation of the same binary's existing `run <spec>
--test-result-file=<fresh-path>` interpreter child preserved the mode pins.
Green emitted `simple-bdd-v1`, 1 pass, 0 failures and a named successful body.
Red emitted 0 passes, 1 failure and the expected assertion message despite
process exit 0. Empty emitted no result receipt despite exit 0. Consumers must
validate the evidence and expected body count, rather than accept process exit 0.

Astra traced the RC71 source: `test_runner_execute.spl` calls
`_run_scoped_child` without `owned_test`; Windows resource-scope fallback enters
generic `process_run_bounded`. Its scrub removes `SIMPLE_EXECUTION_MODE`,
`SIMPLE_RUNTIME_MODE` and `SIMPLE_TEST_CHILD_ENV_SCRUB` before launch. The source
already exposes `process_run_bounded_spec_child` to preserve these pins for
actual spec children. The prior November 14 report covers a different fixed
caller. This resource-scope caller needs its own repair that retains supervision
and budgets. The binary's exact child environment and exit cause were not
captured, so the source discrepancy is not claimed as the sole root cause.

Retained local artifacts: `build/jit-loader-evidence/rc71-matched-complete-*`,
`rc71-matched-assurance-direct-*`, `rc71-complete-red-direct-*` and
`rc71-complete-zero-direct-*`. The nested Git fixture is diagnostic only.
Direct child evidence does not qualify the parent runner, native execution,
current full-source composition or any performance claim.
