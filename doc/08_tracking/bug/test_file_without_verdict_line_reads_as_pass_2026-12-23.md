# A test file that ends early after a passed example reads as passed

**Status:** closed. Both Step 1 (driver verdict line) and Step 2 (runner requires verdict line alongside clean evidence) are landed and verified.
**Date:** 2026-12-23

`test/fixtures/test_runner_single/passed_then_exit_spec.spl` has a passing example, then a top-level `exit(0)`, then a
failing example. `simple test <file> --no-session-daemon` answers "Results: 1 total, 1 passed, 0 failed" and exit code 0
(Rust seed 21c05364c248, linux aarch64).

## Cause

The runner takes the counts from the evidence file (`SIMPLE_TEST_RESULT_FILE`). That file is written after every example,
so it exists and is clean when the file ends early. The driver prints `SPEC FILE VERDICT:` at the end of a complete run,
and the runner does not ask for it when there is an evidence file (`has_evidence == 1` in `test_runner_single.spl` and
`single_spec_exec.spl`).

## Step 1, done: the driver prints the line

The self-hosted driver prints the verdict line after a spec file has run to its end, also when every example was skipped
or one failed (`_cli_spec_run_verdict`, `src/app/io/_CliCommands/run_commands.spl`). An ordinary program prints none, and
a file that stopped with an error prints none.

`test/01_unit/app/io/cli_run_spec_verdict_line_spec.spl` runs the driver source with the Rust seed (21c05364c248, linux
aarch64): 5 of 5, and 2 of 5 without the change. No self-hosted binary has shown the line yet.

## Step 2, held: the runner asks for the line

Commit 711caf09c5b, kept on `work/rel100-verdict-required-c21f`. Both copies of the rules (`test_runner_single.spl`,
`single_spec_exec.spl`) fail a file with a clean evidence file and no line. With rc.78, or any binary without step 1, that
fails every green file, so it must not land before such a binary is in use.

**Condition for landing:** the next Phase 3 binary prints exactly one line on a green, on a red and on an all-skipped
file. Until then a file that ends early stays a false pass.

## Why the line was not required before

The self-hosted interpreter prints no verdict line. rc.78 (sha256 737153014fed), `run` of the fixture above: the evidence
file says 1 passed, 0 failed, and the output has no `SPEC FILE VERDICT:`. The text is not in the binary either; only the
driver of the Rust seed prints it (`src/compiler_rust/driver/src/cli/basic.rs`). With the line required next to an
evidence file, every green file with such a child fails.

A consequence of the repair of `single_run_all_body_skips_reported_failed_2026-12-23`, which asks for the line before it
calls a file skipped: a file whose examples are all skipped is reported as failed when the child is self-hosted
(rc.78 prints `it <name> ... skipped`, evidence 0 passed and 0 failed, no verdict line). Before, it was skipped.

In rc.78 the fixture itself stops with "unbound extern function: rt_exit", so the early end with code 0 was not seen
there.

## 2026-12-25: closed for a self-hosted child, open for the Rust seed

The interpreter now binds `exit`, which would have made this false pass real for a self-hosted child. The run command
therefore ends a spec that calls `exit(0)` early with status 1 (`_cli_spec_run_verdict`), and the runner counts it as
failed without asking for the line. Step 2 is still needed for a child that is the Rust seed.

## 2026-12-26: Step 2 landed, closed

Phase-3 `rc85` (`simple-runtime`, sha256 `74cbc43406592f7a`) carries `_cli_spec_run_verdict`, so Step 2 is now landed
in both `src/app/test_runner_new/test_runner_single.spl` and `src/app/test_runner_new/single_spec_exec.spl`: inside
`elif has_evidence == 1:`, `if has_verdict == 0 and failed == 0 and not process_error:` marks the file failed with
`the spec ended without its verdict line` while preserving `process_error` (`, 1 error`) on nonzero child exits.
Verified with `test/01_unit/app/test_runner_new/test_file_without_verdict_line_repro_spec.spl` (2/2 PASS, including
live `passed_then_exit_spec.spl`) and `test/01_unit/app/test_runner_new/test_file_without_verdict_line_prevention_spec.spl`
(3/3 PASS).
