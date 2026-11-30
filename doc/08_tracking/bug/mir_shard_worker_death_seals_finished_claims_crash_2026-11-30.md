# A dead MIR shard worker sealed its finished modules CRASH; fork workers ignored on the capsule route

Date: 2026-11-30
Status: fixed in source; not yet executed on a native build (see Verification)
Found in: Phase 3a -> Phase 4 native build, frozen source be698e8279c

## 1. Worker death seals every claim CRASH

Observed (P4 run7): MIR shard owner 0/8 was killed by its cgroup (82.2 GB anon,
cap 80G) in staged batch 11. It had claimed 352 modules, finished 320 over 10
batches and stored 307 objects. The ledger `cache/hir/mir-queue-19094-0` ended
with all 352 terminals `CRASH`.

Cause: `hir_shard_recovery_seal` is correct; it skips rows that already have a
terminal. The worker (`aot_compile_mir_shard_v1`,
`src/compiler/80.driver/driver_aot_pipeline.spl`) published its PASS terminals
only once, in the loop after its last batch. The staged batch flush stored the
objects and wrote no terminal, so a worker that died mid-run left every claim
bare.

Fix: the staged batch flush publishes the PASS terminals of a batch that
emitted cleanly (`native_mir_shard_publish_batch_v1`,
`src/compiler/80.driver/driver_build/native_mir_shard.spl`). Nothing is
published for a failed or withheld batch, a go-to-end-excluded module, a
module with a non-OK outcome, or a name the worker did not claim. Both-output
(native + SMF) keeps the end-of-run publication, because the SMF parts reach
the ledger only there. The end-of-run loop is unchanged and repeats the same
records (the terminal publish is idempotent).

Behaviour change on the error path: when a worker fails after earlier clean
batches, those batches now stay PASS, where they used to seal FAILED with the
rest. The build still fails: the failed rows are counted by
`native_mir_shard_outcome_v1` as before. One consequence: a resumed run
(`run_mir_shards_resume_v1`) now adopts the clean-batch PASS rows of a worker
that later exited 1, instead of lowering those modules again.

## 2. SIMPLE_MIR_FORK_WORKERS ignored on the Stage 4 capsule route

Observed (P4 attempt 4): with `SIMPLE_MIR_FORK_WORKERS=2` the coordinator
printed `[capsule-shard] mir shards=8 parallel=1` and never the
`fork_workers` line.

Cause: only `run_mir_shards` (classic route) applied the one-root rule
(`count = 1`, `parallel = 1`). The capsule branch in
`src/app/cli/native_build_main.spl` dispatched the ordinary 8-owner pool, so
the worker ran as owner `0/8` with a 1/8 claim cap.

Fix: both routes take their pool from `native_build_mir_fork_root_plan_v1`
(`src/app/cli/native_build_hir_warmup_outcome.spl`).

With the knob set, a root that declines to fork (fork primitive missing from
the producer runtime, or refused) claims nothing and exits normally; the
capsule route then falls back to in-process MIR, where it used to run the
8-owner pool. This matches the classic route.

Not shown by the lane evidence: whether the capsule-route worker reaches the
fork point. The attempt 4 worker died in `mir_setup`, before the claim loop.

## Verification

- `test/01_unit/compiler/driver/native_mir_shard_batch_publish_spec.spl`
  (Rust seed interpreter, diagnostic): 9 failures before the fix, 0 after.
- The flush wiring and the capsule dispatch were not executed on a native
  build. Confirm on the next Phase 4 run: a killed worker's ledger keeps PASS
  for flushed batches, and the log shows
  `[capsule-shard] fork_workers=N (experimental): one root worker`.

## Related, already fixed

The Phase 3a SCV self-reap (staging owner pid read as a tagged value, so
`kill(pid, 0)` saw the live owner as dead) is fixed by 39faf6bdd6a, which is
in release/1.0.0 and not in be698e8279c.
