# MIR shard ledger: a worker death seals every claim of its share as CRASH, including modules it had finished

- **Date:** 2026-11-30
- **Status:** open (recorded only; the code fix is owned by a separate change)
- **Area:** `src/compiler/80.driver/driver_build/native_mir_shard.spl`, `src/compiler/80.driver/driver_hir_recovery.spl`
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…`, built from `be698e8279c`
- **Build:** Stage 4 release CLI, `mir shards=8 parallel=1`, staged batches of 32

## Observation

P4 run 7 (2026-11-30 08:24). MIR shard worker `0/8` lowered and code-generated
ten staged batches: 320 modules done, 0 failed, 307 objects stored in the
native object cache. In batch 11 it was OOM-killed by its cgroup (see
`p4_single_mir_worker_over_60gb_2026-11-30.md`).

The coordinator then reported (reconstructed from `LANE_NOTES.txt` 10:44:34
and the ledger; not a log quote, since the run 7 build log is lost):

```
[mir-shard] owner=0/8@0 status=CRASH exit=-137 claimed=352 sealed=352 finished=false signal=SIGKILL(9)
```

The ledger `cache/hir/mir-queue-19094-0` holds 352 `.claim` files and 352
`.terminal` files. Every terminal reads `CRASH|0/8@0|<module>|<key>|UNCACHED|`.
None is `PASS`, although 320 of those modules had completed lowering and
codegen and their objects were on disk.

So a worker writes no PASS terminal while its share is in progress, and the
seal that follows its death marks every unterminated claim CRASH.

## Impact

- One death costs the whole share, not the batch in flight: 352 failed modules
  for one 32-module batch. That is far above any "few failures, finish by hand"
  threshold.
- A terminal is immutable, so the 320 finished modules cannot become PASS in
  that ledger; the link would be blocked on them.
- With the default share size (`ceil(scheduled / count)`), fewer shards make
  the loss larger. A single shard loses the entire MIR phase.
- The lane therefore could not use "let the batch seal and continue" and
  stepped over the suspect modules instead (`SIMPLE_ICE_SKIP_MODULES`).

## Expected

A module whose object is stored and whose per-module post-lowering chain has
finished gets its PASS terminal at the end of its staged batch. A death then
seals only the claims of the batch in flight.

## Related

The MIR fork path already has a narrower exception for memory kills: the fork
root releases a memory-killed child's unterminated rows for one solo retry
instead of sealing them (`driver_hir_recovery.spl`, "MIR fork MEMKILL"). The
ordinary shard worker has no equivalent.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: the ledger directory above,
`LANE_NOTES.txt` (10:44:34 entry), kernel log 2026-11-30 10:44:34
(`CONSTRAINT_MEMCG`, 82.2 GB anon). The run 7 build log itself was lost (see
`native_build_relaunch_reuses_no_frontend_or_hir_cache_2026-11-30.md`,
§ Evidence).
