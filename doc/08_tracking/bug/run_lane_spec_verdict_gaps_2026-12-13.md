# Pure-Simple `run` of a spec: remaining verdict gaps

- **Severity:** P2 (fails open / undercounts)
- **Status:** open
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
