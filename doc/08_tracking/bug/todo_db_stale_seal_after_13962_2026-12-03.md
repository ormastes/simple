# todo_db.sdn stale seal on release/1.0.0 after PR #13962 (2026-12-03)

**Status:** fixed by the PR that adds this record.

## Symptom

`sh scripts/check/check-sdn-crc32-sealed.shs --rev origin/release/1.0.0` reports
`FAIL — 1089 sealed .sdn file(s) checked ..., 1 stale: doc/08_tracking/todo/todo_db.sdn`.
There is exactly one sidecar (`todo_db.xxh3_f23a192c6aea1b02.csm`), but it does not
match the data, so the state is CORRUPT rather than MERGED_UNSEALED.

## Cause

PR #13962 (`work/phase3-phase4-todo-20261203`) landed with a head commit
(`aa5a189eba6`) whose own todo_db seal was already stale: the merge's first parent
`eb046187787` (after #13953) passes the seal check, and its second parent fails it.
The row edit after the reseal commit `a54a81e5610` was never resealed. Every
first-parent commit from `f6326e3e925` up to `26f79399576` fails.

## Fix

Delete every `todo_db.*.csm`, run `sh scripts/check/reseal-sdn-crc32.shs
doc/08_tracking/todo/todo_db.sdn`, and verify with the `--rev` check. `todo_db.sdn`
itself is unchanged.

## Prevention

Run `check-sdn-crc32-sealed.shs --rev <merge-sim>` on the PR head before an admin
merge; a red seal at the head means the PR must reseal first.
