# A relaunched Stage 4 native-build reused neither the frontend nor the HIR cache

- **Date:** 2026-11-30
- **Status:** open (cause not identified)
- **Area:** compiler driver caches (`src/compiler/80.driver/driver_hir_cache.spl`, frontend artifact cache)
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Build:** Stage 4 release CLI, `--entry src/app/cli/main.spl --entry-closure --mode dynload`, 4225 HIR modules

## Observation

Run A (03:32) finished parse and HIR for all 4225 modules with
`SIMPLE_FRONTEND_CACHE=1 SIMPLE_HIR_CACHE=1` and left 531 MB of frontend
artifacts and 905 MB of HIR entries in its cache directory. Its MIR worker was
then killed by a host-wide OOM during `mir_setup`.

Run B (08:24) used the same cache directory, source tree, producer and command
line. It repeated everything:

- parse took about 30 minutes again (`phase=hir` started at `elapsed_ms=1810956`);
- every HIR progress line reports `cached=0`;
- at 133 HIR modules done, the HIR cache held 2656 entries written by run A and
  133 new ones, so run B writes each module under a key run A never wrote;
- the frontend artifact directory held 0 files older than run B and 5562 new
  ones.

The cost is the whole front half, about 110 minutes, on every relaunch.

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
| Process ids, cgroup `memory.max` | — | different |

The closure request digest differs on every launch, including two launches
with identical environment; the request file embeds a per-process path
(`closure-request-<pid>-<n>/selection.v1`).

Which of these enters the HIR cache key or the frontend artifact key has not
been established. The fork-worker variables are the only deliberate change to
the environment between the two runs.

## Impact

A long build that dies after HIR cannot be resumed from its front half. The
status notes for this lane had assumed the caches would carry a relaunch.

## Next step

Launch the same command twice with an identical environment against one cache
directory and stop each after the first 50 HIR modules. If the second launch
still reports `cached=0`, a per-launch value (the closure request digest is the
candidate) is in the key; if it hits, the fork-worker variables are.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `LANE_NOTES.txt`,
`p4-cli-release.run5.log` (run A), `build-p4/logs/p4-cli-release.log` (run B).
