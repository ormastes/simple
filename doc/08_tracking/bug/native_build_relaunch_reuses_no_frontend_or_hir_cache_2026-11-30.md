# A relaunched Stage 4 native-build reused neither the frontend nor the HIR cache

- **Date:** 2026-11-30
- **Status:** open (cause not identified)
- **Area:** compiler driver caches (`src/compiler/80.driver/driver_hir_cache.spl`, frontend artifact cache, `cache_dir_evict.spl`)
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Build:** Stage 4 release CLI, `--entry src/app/cli/main.spl --entry-closure --mode dynload`, 4225 HIR modules

## Observation

Run A (03:32) finished parse and HIR for all 4225 modules with
`SIMPLE_FRONTEND_CACHE=1 SIMPLE_HIR_CACHE=1` and left 531 MB of frontend
artifacts and 905 MB of HIR entries in its cache directory. Its MIR worker was
then killed by a host-wide OOM during `mir_setup`.

Run B (08:24) used the same cache directory, source tree, producer and command
line. It repeated everything:

- parse took about 30 minutes again (`phase=hir` started at
  `elapsed_ms=1786844`);
- every HIR progress line reports `cached=0`;
- at 133 HIR modules done, the HIR cache held 2656 entries dated from run A
  and 133 new ones;
- the frontend artifact directory held 0 files older than run B and 5562 new
  ones.

The cost is the whole front half, about 110 minutes, on every relaunch.

## What this does and does not show

Review of this record counted 4224 HIR entries stored by run A; 2656 files
dated from run A were present when run B was inspected, and no frontend
artifact older than run B was. Cache eviction (`cache_dir_evict.spl`) is
therefore a candidate, and "0 frontend files older than run B" does not
prove that run B computed new frontend keys.

The directory sizes point the other way for HIR, without settling it: the
HIR cache measured 905 MB right after run A and 943 MB with the 2656 old
plus 133 new entries, so the 2656 old files still account for about
905 MB. The frontend directory was 531 MB after run A and 540 MB (5562
files) in run B; its file count after run A was not recorded, so a
rewrite in place under the same names cannot be told from eviction.

For HIR the surviving entries were not hit and the new entries sit beside
them, so for at least those modules the key did change. The headers of old
and new `.hir` files are byte-identical.

## What was the same and what differed

| Input | Run A | Run B |
|---|---|---|
| SCV snapshot revision | `scv-revision-v2-407319c7fc6b…` | same |
| Producer binary | `480241e1…` | same |
| Source worktree | `be698e8279c` + lane patch | same, no edits |
| `--cache-dir`, `SIMPLE_CACHE_SCOPE=stage4`, cache env | same | same |
| `SIMPLE_MIR_FORK_WORKERS/BATCH/CHILD_KB` | `2` / `24` / `3000000` | unset |
| `cache/hir/mir-shard.*.peak_kib` | absent | written by run A, moved away before run B |
| Closure request digest | `581e61bc…` | `a3edc6db…` |

None of the three differences is an input of either key. The HIR key is
`hir_cache_key` (`driver_hir_cache.spl:461-480`; its environment switches are
at `:363-380`), and the frontend scope
(`driver_build/incremental.spl:978-999, 1064-1090`) has none of them either.

## Remaining candidates

- the HIR closure digest (`driver_hir_cache.spl:293-352`);
- the path digest part of the key;
- the target part of the key;
- eviction of run A's entries between the runs (`cache_dir_evict.spl`).

## Impact

A long build that dies after HIR cannot be resumed from its front half. The
status notes for this lane had assumed the caches would carry a relaunch.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `LANE_NOTES.txt`,
`p4-cli-release.run5.log` (run A), `p4-cli-release.run7.log` (run B).
