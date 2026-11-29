# P4 full CLI built by P3a: one MIR shard worker needs more than 60 GB, and `SIMPLE_MIR_FORK_WORKERS` is ignored on the Stage 4 capsule route

- **Date:** 2026-11-30
- **Status:** open
- **Area:** compiler driver (`src/app/cli/native_build_main.spl`, `src/compiler/80.driver/driver_build/native_mir_shard.spl`, `native_mir_fork_v1.spl`)
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Build:** Stage 4 release CLI, `--entry src/app/cli/main.spl --entry-closure --mode dynload`, 4225 HIR modules

## Observation

The Stage 4 route spawns one MIR shard worker (`[capsule-shard] mir shards=8
parallel=1`). No HIR warm-up pool runs first, so that worker parses and lowers
HIR for the whole closure in-process and keeps it. Its footprint, measured
twice:

| Point | 2026-11-29 run | 2026-11-30 run |
|---|---|---|
| HIR end (4225 modules) | about 42 GB | 41.7 GB RSS |
| One minute into `mir_setup` | about 52 GB | 51.0 GB RSS |
| First MIR batch | killed at 60.8 GB anon (60G cgroup cap) | not reached |
| Coordinator `measured worker peak commit` | — | 60,378,272 kB |

The static estimate the admission uses is 20,000,000 kB
(`SIMPLE_MIR_SHARD_WORKER_KB`), a third of the measured value. Both runs ended
before any module had a MIR verdict. The 2026-11-30 worker was killed by a
host-wide OOM (two unrelated 29 GB processes shared the host), not by its
cgroup.

P3b (1648 modules, same producer) peaked at 40.9 GB, so the footprint grows
with the closure, as expected when nothing is freed.

## The three levers that should bound it do not apply

1. **`SIMPLE_MIR_FORK_WORKERS=2` is ignored.** The fork-worker count is read in
   `run_mir_shards` (`native_build_main.spl`, the `fork_workers=` line), but the
   Stage 4 capsule branch that prints `[capsule-shard] mir shards=` never
   consults it. The run with `SIMPLE_MIR_FORK_WORKERS=2
   SIMPLE_MIR_FORK_BATCH=24 SIMPLE_MIR_FORK_CHILD_KB=3000000` printed no
   `fork_workers` line and ran the ordinary single worker.
2. **`SIMPLE_MIR_SHARD_INTERFACE_HIR=1` aborts the build.** With
   `SIMPLE_HIR_SHARDING=1` and one HIR shard it selects the capsule HIR
   warm-up pool (`native_build_capsule_hir_warmup_selected_v1`). The pool's
   profile admission is refused with
   `closure request rejected: entry-closure-request-identity-mismatch`, and
   `SIMPLE_HIR_SHARDING=1` forbids the serial fallback, so the build exits 1
   after three minutes.
3. **The HIR shard pool cannot start for a dynlib producer** (RUNPATH pin
   refusal): `p3_dynlib_stage3_unpinnable_runpath_blocks_p3b_hir_shards_2026-11-29.md`.

## Impact

A P3a-built full CLI needs a host with about 80 GB free for one process, and
runs MIR on a single worker. A worker that dies before its first claim also
stops the pool: `owner=0/8@0 died before claiming any module ... not
dispatching` the other seven owners.

## Not yet known

- The peak over the whole MIR phase; no run has passed the first batch.
- Which of the four identity fields (source root, entry, roots, producer
  digest) mismatches in item 2. The published request lists roots `src/app,
  src/lib, src/compiler, src/os, src/plugins, src/app/cli/main.spl`; the
  command line also passes `src/compositions/cuda_disabled`.

## Fix options

1. Honour `SIMPLE_MIR_FORK_WORKERS` on the capsule route, or refuse it by name
   instead of ignoring it.
2. Fix the closure-request identity comparison for the HIR warm-up child so
   interface-only HIR can arm.
3. Feed the measured peak commit back into worker admission (the coordinator
   already prints it).

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `LANE_NOTES.txt`, `rss.log` (per-PID
RSS each minute), `p4-cli-release.run*.log`; kernel log 2026-11-29 08:19:06 and
2026-11-30 05:28:44.
