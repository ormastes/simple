# A spec file whose examples all call `skip()` in the body fails when it is run alone

**Status:** Fixed in source (P3); the close waits for the review of the classification
**Date:** 2026-12-23

`simple test <file>` ended with "Results: 1 total, 0 passed, 1 failed" and exit code 1. The file verdict in the same
output said `outcome=OK ... skipped=1`. A directory run counted the file as skipped and was green.

## Cause

- `count_real_skips` did not know the marker `(skip in body)`, so it found no skipped example.
- The check for an all-skipped file asked for `executed=0`. The verdict line counts an example that skips in its body as
  executed.

The test daemon has a copy of both rules (`single_spec_parse.spl`, `single_spec_exec.spl`) with the same defect.

`bdd_body_skip_verdict_not_parsed_2026_12_01` repaired the directory run only.

## Fix

The marker is counted. A file is skipped when nothing passed, failed or was dropped, and the number of executed examples
is 0 or equal to the number of skipped ones. A file with a skipped and a failed example now also shows "1 skipped".

The verdict line of the child must be there. Without it a file is never skipped: a skip followed by a top-level `exit(0)`
used to hide the examples behind it. A passed example followed by `exit(0)` still hides them, see
`test_file_without_verdict_line_reads_as_pass_2026-12-23`.

## Checked

Rust seed, linux aarch64. `body_skipped_single_run_spec.spl` 3/3 and `body_skipped_daemon_result_spec.spl` 3/3; on the
code before the fix 1/3 and 2/3. Both include a file with nothing executed and nothing skipped: it still fails.

With the cases for the missing verdict line: 5/5 and 7/7. With the first version of the fix, which accepted a missing
line, 4/5 and 4/7. Of 14 other specs of the runner 8 are green; the other 6 fail the
same cases with both versions.

## Seen next to it, not repaired

An example that does `return "skip: <reason>"` counts as passed with this seed, so
`single_structured_evidence_precedence_spec.spl` fails 1 of 9 with and without this change. 38 spec files use that form.
See the note in `spec_skip_reported_as_pass_2026-11-19.md`.
