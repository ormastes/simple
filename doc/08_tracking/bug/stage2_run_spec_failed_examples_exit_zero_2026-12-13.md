# Stage 2 `run` of a spec file exits 0 with FAILED examples

- **Severity:** P2 (fails open)
- **Status:** closed (2026-12-13, lane sub4-s2-rc0)
- **Found:** 2026-12-13, lane sub4-1214-close, Fable review of the copy-out close

## Symptom

The Stage 2 slim-core binary has no `test` command (`CORE-E-OPTIONAL-TOOL`), so
specs are run with `run`. A run whose example fails still exits 0:

| binary | command | rc | output |
|---|---|---|---|
| `stage2_d96a160` (sha256 `23f794da428d19c2...`) | `run <copy of interpreter_mut_param_copyout_direct_spec.spl>` with `k0=2` changed to `k0=7` | 0 | example 2 `FAILED: Expected ... k0=7, got ... k0=2` |

Log: `~/.claude/handover/sub4-20261213/direct_spec_s2_negative.log`.

The output also has no summary line, so a truncated or killed run can only be
caught by counting `... ok` lines against the declared examples.

## Impact

Any gate that judges a Stage 2 spec run by its exit status passes over failures.

## Related

- `native_sspec_four_failures_exit_zero_2026-09-29` (native-compiled spec executables)
- `phase2_native_sspec_failure_exit_status_2026-10-10` (native capsules)

The root cause may be shared; merge if so.

## Fix

The spec harness must exit non-zero when any example fails, and print a
`Results:` summary line, in the `run` lane as in `test`.

## Root cause

The example results were counted (`rt_bdd_record_result` -> the interpreter's
`interp_bdd_failed_total`, `src/compiler/70.backend/backend/interpreter_run_abi.spl`)
but nothing on the pure-Simple `run` lane read them. A spec file has no `main`,
so `cli_report_interpret_result` (`src/app/io/_CliCommands/run_commands.spl`)
returned the module status, 0. The seed has the missing consumer in its run lane
(`bdd_failure_exit_code`, `src/compiler_rust/driver/src/cli/basic.rs`). The
pure-Simple test runner does not rely on the child's exit status: it reads the
evidence file or parses the child's output (`test_runner_execute.spl`, which
deliberately avoids the `print_summary`/`get_exit_code` wrapper).

## Fix

`src/lib/nogc_sync_mut/spec.spl`: the outermost `describe` (decided before its
block runs) ends with `_unharnessed_suite_verdict`, which prints the cumulative
`Results: N total, P passed, F failed` line and, when F > 0, panics with
`spec failure: F of N example(s) failed`. `panic`, not `exit(1)`: the
interpreter leaves `rt_exit` unbound on purpose, so `exit` surfaced as an
unbound-extern error (measured). It does nothing when a harness consumes the
results: aggregate mode, a runner evidence path (`SIMPLE_TEST_RESULT_FILE` /
`set_test_evidence_path_v1`), `SIMPLE_TEST_CHILD_ENV_SCRUB=1` (set by
`test_runner_execute.spl:383` and both `test_runner_single.spl`, also when the
interpreter lane supplies no evidence path), a `spec_catch_panic` child, or a
native AOT spec executable.

Not every runner spawn arms either signal: `test_runner_async.spl` (evidence
path only under `assert_ran`) and the mcdc/coverage `run` fallback in
`src/app/test_runner_new/test_runner_execute.spl` (~line 591) set neither, so
with a pure-Simple child a red file there stops after its first failing
top-level describe (undercount; still red).

Output-format warning: a bare `run` of a multi-describe file now prints one
`Results:` line per top-level describe. Parsers that expect exactly one
`Results:` line (`scripts/bootstrap/run-linux-phase2-tests.shs`,
`run-freebsd-phase2-tests.shs`, `validate-native-aot-evidence.pl`,
`phase1-whole-tests.py`) must take the last one or will misread such output.

Limit: the verdict fires at the end of the top-level describe that saw the
first failure, so later top-level describes in that file do not run. That
fails closed; it is not a complete report. A run-lane consumer in
`cli_report_interpret_result` (as the seed does) would remove the limit but
needs a Stage 2 rebuild to verify; not done here.

Not covered: a top-level `it`/`context`/`feature` outside any describe still
exits 0 with FAILED on Stage 2 (~23 spec files use that form). These gaps,
the CLI-side consumer and arming the marker in the two lanes above are
tracked open in `run_lane_spec_verdict_gaps_2026-12-13.md`.

## Evidence (2026-12-13)

Stage 2 = `stage2_d96a160`, seed = `bin/local/simple`, worktree at
`origin/release/1.0.0` f808a33b5e5 + this change. The seed never executes
`spec.spl`'s `describe` (its describe/it are interpreter intrinsics), so the
identical seed rows show only that the seed lanes are untouched, not that
pure-Simple runner lanes are; those are covered by the gated rows.

| lane | input | before rc / summary | after rc / summary |
|---|---|---|---|
| Stage 2 `run` | failing copy (`k0=7`) | 0 / none | 1 / `Results: 2 total, 1 passed, 1 failed` + `panic: spec failure: 1 of 2 example(s) failed` |
| Stage 2 `run` | passing copy | 0 / none | 0 / `Results: 2 total, 2 passed, 0 failed` |
| Stage 2 `run`, `SIMPLE_TEST_RESULT_FILE` set | failing copy | - | 0 / none (evidence file `1` passed `1` failed: harness owns the verdict) |
| Stage 2 `run`, `SIMPLE_TEST_CHILD_ENV_SCRUB=1` | failing copy | - | 0 / none, `FAILED` line still printed (runner owns the verdict) |
| seed `test` | passing copy | 0 | 0, output identical |
| seed `test` | failing copy | 1 | 1, output identical |
| seed `run` | failing copy | 1 | 1, output identical |
| seed `test`, `SIMPLE_BIN`=Stage 2 | `test/01_unit/lib/spec/run_lane/run_spec_failure_exit_status_spec.spl` | 1 (1 of 2 failed) | 0 (2/2) |
| seed `test`, `SIMPLE_BIN`=Stage 2 | `.../run_spec_failure_last_describe_spec.spl` (late + early failure) | 1 (late-failure example failed) | 0 (2/2) |
| seed `test`, child = seed | both specs above | - | 0 |

The two specs discriminate only with `SIMPLE_BIN` set to a pure-Simple binary;
a seed child was already non-zero on the failing fixtures.

## Related bugs (not merged)

`native_sspec_four_failures_exit_zero_2026-09-29` and
`phase2_native_sspec_failure_exit_status_2026-10-10` are native-executable
lanes. Their `N examples, M failures` line is printed by the native runtime
(`src/runtime/runtime_native.c:15999`), not by `spec.spl`, and the current
native wrapper (`src/app/test_runner/common/native_framework_wrapper.spl`)
returns `get_exit_code()`. Why they still exited 0 is not investigated here.
This change gates itself off under `process_runtime_is_aot_native_v1()`, so it
neither fixes nor affects them. They stay open.
