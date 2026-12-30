# The test runner fails every passing spec run by the self-hosted `simple`

- **Date:** 2026-12-24
- **Status:** fixed in source; native verification pending (a `simple_test_runner` built from the fix)
- **Severity:** release blocker: gate 5 of the SDK qualification fails on every platform
- **Area:** `src/app/test_runner/nogc_sync_mut/test_executor_parsing.spl`

## What happens

`simple_test_runner pass_spec.spl --mode=interpreter` with the compiler of `rc-1.0.0-rc.83` reports
`0 passed, 1 failed` and `no parseable pass/fail summary in test output; refusing synthetic pass`.
The child exits 0. A failing spec is reported correctly.

The child's output, captured with a wrapper as `SIMPLE_BINARY`, ends with:

```
sdk clean prefix
    it passes basic assertion ... ok
SPEC FILE VERDICT: /tmp/cap/w/pass_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 in_development=0 blocked=0 dropped=0
```

## Cause

- `simple run` now prints a `SPEC FILE VERDICT:` line for a spec (`run_commands.spl`, `_cli_spec_run_verdict`).
  Under the test runner (`SIMPLE_TEST_CHILD_ENV_SCRUB=1`) it prints no `Results:` line.
- `output_has_summary_line` counted the verdict line as a summary, so the `it ... ok` rows were not used.
  No code read the counts of the verdict line, so the result was 0 passed and 0 failed.
- The compiler of `sdk-1.0.0-rc.1` prints no verdict line, so rc.1 passed gate 5.

## Fix

The counts of the last verdict line are used when there is no other summary and at least one example row.
A verdict that is malformed, dropped examples or does not add up is refused. A `FAILED` row, a non-zero exit or a
crash line still fails the file.

Tests: `test/01_unit/app/test_runner_new/child_result_mapping_spec.spl`,
"make_result_from_output verdict without a Results line".
