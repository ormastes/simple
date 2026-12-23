# A test file that ends early after a passed example reads as passed

**Status:** open. Needs a completion marker from the self-hosted driver first.
**Date:** 2026-12-23

`test/fixtures/test_runner_single/passed_then_exit_spec.spl` has a passing example, then a top-level `exit(0)`, then a
failing example. `simple test <file> --no-session-daemon` answers "Results: 1 total, 1 passed, 0 failed" and exit code 0
(Rust seed 21c05364c248, linux aarch64).

## Cause

The runner takes the counts from the evidence file (`SIMPLE_TEST_RESULT_FILE`). That file is written after every example,
so it exists and is clean when the file ends early. The driver prints `SPEC FILE VERDICT:` at the end of a complete run,
and the runner does not ask for it when there is an evidence file (`has_evidence == 1` in `test_runner_single.spl` and
`single_spec_exec.spl`).

## Why it is not repaired by asking for the line

The self-hosted interpreter prints no verdict line. rc.78 (sha256 737153014fed), `run` of the fixture above: the evidence
file says 1 passed, 0 failed, and the output has no `SPEC FILE VERDICT:`. The text is not in the binary either; only the
driver of the Rust seed prints it (`src/compiler_rust/driver/src/cli/basic.rs`). With the line required next to an
evidence file, every green file with a self-hosted child would fail.

A consequence of the repair of `single_run_all_body_skips_reported_failed_2026-12-23`, which asks for the line before it
calls a file skipped: a file whose examples are all skipped is reported as failed when the child is self-hosted
(rc.78 prints `it <name> ... skipped`, evidence 0 passed and 0 failed, no verdict line). Before, it was skipped.

In rc.78 the fixture itself stops with "unbound extern function: rt_exit", so the early end with code 0 was not seen
there.

## Done

Without an evidence file and without the line, a file is neither skipped nor passed, in both copies of the rules.
`body_skipped_daemon_result_spec.spl` holds the cases.

## Next

1. The self-hosted driver prints the verdict line after the file has run to its end.
2. Both copies ask for the line when they use the evidence file. The fixture is the reproducer.
