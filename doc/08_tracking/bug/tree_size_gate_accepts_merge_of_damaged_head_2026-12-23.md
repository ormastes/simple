# Tree size check passed a merge that kept a damaged PR head

- **Status:** closed (2026-12-24, evidence in doc/08_tracking/evidence/vpclean_r2b_2026-12-24.md)
- **Severity:** P1
- **Area:** `scripts/check/check-tree-size-push.shs`, `.github/workflows/required-gates.yml`

## What happened

`77c51a411d1` merged the release line into a lane branch and dropped 3,157 files,
including all but 4 of 3,230 bug-record seals. The PR that carried it then merged,
and the size check in CI passed.

## Cause

The check compares a merge commit with whichever parent has the closest file
count. That rule exists so a stale branch can merge the release line. A PR head
that lost files produces a merge equal to that head, so the closest parent is the
damaged one and the difference is zero.

## Fix

- `--merge-result <base> <merge>` compares the merged tree with the base only. A
  new required CI step runs it on GitHub's merge commit, using the base's copy of
  the script.
- A large change that is intended states its new count in its last commit:
  `Expected-Tree-Files: <n>`. The push hook and CI both read it. The absolute
  limits and the structure checks still apply.

## Tests

- Reproducer: `test/01_unit/scripts/tree_size_merge_of_damaged_head_repro_spec.spl`
- Prevention: `test/01_unit/scripts/tree_size_merge_result_prevention_spec.spl`
- Both run the actual workflow step through
  `test/01_unit/scripts/merge_tree_size_base_test.shs`, which CI also runs.

Related: `seal_checker_skips_unsealed_glob_policy_files_2026-12-23`.
