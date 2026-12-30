# The Results line of a single-file run hides the child's error

**Status:** CLOSED (Fixed, P3), 2026-12-25
**Date:** 2026-12-25

`simple test <file>` on a file whose example passes and whose process then ends with a failure prints:

```
Files: 1
Passed: 1
Failed: 0
Results: 1 total, 1 passed, 0 failed
ERROR <file> (child process failed after reporting structured BDD counts)
```

The exit code is 1 and the ERROR line is right. Only the counts read as a clean pass. A directory run counts the same
file as failed (`Results: 3 total, 2 passed, 1 failed`).

**Reproduce:** a test file with one passing example followed by a top-level `exit(0)`; see
`test_file_without_verdict_line_reads_as_pass_2026-12-23.md`.

**Cause:** `print_test_file_summary` in `src/app/test_runner_new/test_runner_single.spl` gets `process_error`, but uses it
only for the last line. The counts come from the child's evidence file.

**Not decided:** count the error as a failed test (`total` is defined as passed + failed there), or add `, 1 error`.
