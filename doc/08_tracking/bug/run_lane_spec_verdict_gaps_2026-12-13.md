# Pure-Simple `run` of a spec: remaining verdict gaps

- **Severity:** P2 (fails open / undercounts)
- **Status:** closed (2026-12-13, lane sub4-runlane)
- **Found:** 2026-12-13, Fable review of the
  `stage2_run_spec_failed_examples_exit_zero_2026-12-13` fix

The fix for that bug puts the verdict at the end of the outermost `describe`
in `src/lib/nogc_sync_mut/spec.spl`. Remaining gaps:

1. **Top-level `it`/`context`/`feature` outside any describe** gets no
   verdict: such a file still exits 0 with FAILED on Stage 2. About 23 spec
   files use that form.
2. **No run-lane consumer in the CLI.** The real fix mirrors the seed's
   `bdd_failure_exit_code` (`src/compiler_rust/driver/src/cli/basic.rs`) in
   `cli_report_interpret_result` (`src/app/io/_CliCommands/run_commands.spl`),
   reading the interpreter's BDD counters after the module returns. That
   covers gap 1, removes the stop-after-first-failing-describe limit, and lets
   the per-describe verdict be removed. Needs a Stage 2 rebuild to verify.
3. **Runner spawns that arm neither signal.** `test_runner_async.spl`
   (evidence path only under `assert_ran`) and the mcdc/coverage `run`
   fallback in `src/app/test_runner_new/test_runner_execute.spl` (~591) set
   neither `SIMPLE_TEST_CHILD_ENV_SCRUB=1` nor an evidence path, so with a
   pure-Simple child a red file stops after its first failing top-level
   describe (undercount; still red). Arm the marker there.

Also: bare `run` output of a multi-describe file carries one `Results:` line
per top-level describe; exactly-one-`Results:` parsers
(`scripts/bootstrap/run-linux-phase2-tests.shs`, `run-freebsd-phase2-tests.shs`,
`validate-native-aot-evidence.pl`, `phase1-whole-tests.py`) must take the last.

## Fix (2026-12-13, lane sub4-runlane)

One verdict mechanism, at the end of the file, in the CLI run lane:

- `src/app/io/_CliCommands/run_commands.spl`: `cli_report_interpret_result`
  calls `_cli_spec_run_verdict` on `Success` with status 0. It reads the
  interpreter's `rt_bdd_executed_total` / `rt_bdd_failed_total` through the
  exported `interpreter_run_abi` (no interpreter file edited). When at least
  one example ran, it prints one `Results: N total, P passed, F failed` line
  (skipped when a harness owns the summary: `SIMPLE_TEST_RESULT_FILE` or
  `SIMPLE_TEST_CHILD_ENV_SCRUB=1`), and returns 1 with
  `spec failure: F of N example(s) failed` when F > 0 (as the seed's
  `bdd_failure_exit_code`), except in a `SIMPLE_SPEC_PANIC_TARGET` child.
  Covers gap 1 (top-level `it`/`context`/`feature`) and gap 2.
- `src/lib/nogc_sync_mut/spec.spl`: in HIR atomic-cell mode the examples were
  counted only in cells private to `spec.spl`, so the interpreter counters
  stayed 0. `_bdd_record_result` now also calls `rt_bdd_record_result`, except
  in aggregate mode (the ledger owner reports; this keeps the old verdict's
  aggregate exemption). The per-describe `_unharnessed_suite_verdict`
  (print + panic) is removed.
- Gap 3: `src/app/test_runner/nogc_sync_mut/test_runner_async.spl` (the live
  async runner) passes `mark_spec_child` for a `run` child to
  `spawn_tracked_test_process` -> `sosix_test_spawn_plan`
  (`src/lib/nogc_sync_mut/sosix/test_process.spl`), whose capture shell
  exports `SIMPLE_TEST_CHILD_ENV_SCRUB=1` in the child only. The runner's own
  environment is not touched: a first version set the marker in the runner
  around the spawn, and on the unowned fallback (`process_spawn_async`, used
  under the bootstrap session guard or with no tree owner) the scrubbing
  facade then stripped `SIMPLE_EXECUTION_MODE`/`SIMPLE_RUNTIME_MODE` from the
  spec child as well (Fable review). The Windows owned capture has no shell
  and does not mark its child; such a child prints its one end-of-file
  `Results:` line, which the runner's parser takes as the file summary.
  The live mcdc/coverage fallback (`test_runner/nogc_sync_mut/
  test_runner_execute.spl` `run_test_file_mcdc_interpreter_fallback`) already
  passes an evidence path. The copy at `test_runner_new/test_runner_execute.spl:591`
  is imported by no runner (only `safe_mode_caps` by a unit spec) and is left
  as is. With the per-describe panic gone, a child of either path runs the
  whole file and exits 1 on a failure, as a seed child does.
  Spec `test/01_unit/lib/test_runner/async_child_marker_spec.spl` (seed
  `test`, runs the .spl runner in-process): the session spawn and the forced
  fallback spawn (`SIMPLE_BOOTSTRAP_SESSION_ID` set) must both give the child
  the marker AND `SIMPLE_EXECUTION_MODE=interpret`, and leave the runner's
  marker unset. Red before (fallback child exit 3, no marker), green after.

Upgrade trap: a pure-Simple binary built before this change reads the new
`spec.spl` (the stdlib is read as source) but has no CLI verdict, so it exits
0 on failed examples until it is rebuilt.

Output: a bare `run` prints exactly one `Results:` line, so the four
exactly-one parsers work unchanged (checked on a sample with their awk,
regex and perl expressions).

Verified with Stage 2 `stage2_648069e` (built from `648069e9d85`, sha256
`6942453c4c1aae7e...`), `run`, with no runner env:

| fixture | rc | `Results:` lines | verdict |
|---|---|---|---|
| top_level_it_failing | 1 | 1 | 2 total, 1 failed |
| top_level_it_passing | 0 | 1 | 2 total, 0 failed |
| early_failure (fail in describe 1 of 2) | 1 | 1 | 2 total, 1 failed (both describes ran) |
| late_failure | 1 | 1 | 3 total, 1 failed |
| failing / passing | 1 / 0 | 1 / 1 | |
| early_failure, `SIMPLE_TEST_CHILD_ENV_SCRUB=1` | 1 | 0 | stderr verdict only |

Red, before the fix (`stage2_d471afe`): top_level_it_failing rc 0; the
early_failure "1 of 2" assertion failed (the run stopped after describe 1).
The seed (`run`, Rust lane) is unchanged: rc 1/0, no `Results:` line.
The aggregate fixture (`test/fixtures/spec_aggregate_registry/main.spl`)
fails identically on `stage2_648069e` and `stage2_d471afe` (rc 1, unbound
extern `rt_array_bytes_basis_len`, unrelated), so the aggregate path could not
be exercised on Stage 2.
