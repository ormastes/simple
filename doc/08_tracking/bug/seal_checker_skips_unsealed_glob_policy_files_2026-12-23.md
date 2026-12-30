# The seal checker passed a merge that deleted 3226 seals

**Status:** closed (2026-12-24, evidence in doc/08_tracking/evidence/vpclean_r2b_2026-12-24.md)

## What happened

Merge `77c51a411d1` (head of PR #19770, landed 2026-12-23 08:06 KST) kept all
3227 bug shards in `doc/08_tracking/bug/db` and deleted 3226 of their `.csm`
seals. PR #19778 restored them about 65 minutes later. In between, the
pure-Simple bug tools could not load the bug database: the loader refuses a file
that the seal policy covers and that has no seal.

## Why no gate failed

- `check-sdn-crc32-sealed.shs` built its list from files that have a seal, plus
  policy rows without a wildcard. The shards are covered by
  `doc/08_tracking/bug/db/*.sdn`, so a shard without a seal was in no list. The
  run on that PR reported PASS for 17 files.
- At the push the checker is advisory, because hashing every shard is too slow.

## Fix

- A policy row with a wildcard now obliges every file it covers, matched the way
  the loader (`csm_policy_row_from`) matches it. Range mode fails for a file
  whose seal the range deleted.
- A new mode, `--presence <base>..<head>`, checks only that touched files still
  have a seal. It reads no file contents and blocks the push as
  `push-sdn-seal-presence`.
- Six test fixtures used a bare `*.sdn` row that also covered their own unsealed
  policy file. They now name the files they seal.

On the real history: `e2634b5891069..77c51a411d1` fails with 3226 files, and
`e2634b5891069` and `afb344b7d0d40` pass.

## Not covered

- A PR merged before its gate job starts is not checked in CI (#19770 was merged
  11 minutes before). The push row does not depend on that, but
  `git push --no-verify` still skips it.
- `check-tree-size-push.shs` compares a CI merge with its closest parent, so a
  damaged PR head hides its own loss. That is a separate change.
