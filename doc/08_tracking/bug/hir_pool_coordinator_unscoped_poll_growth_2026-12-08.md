# HIR warm-up pool: the native-build coordinator grows ~0.9 MiB/s while it waits

Status: verification-pending. Fix commit `39cdce9cdb95` (tick a HIR pool owner
only when its worker changed) landed on release/1.0.0 via PR #15530 (merge
`b87484173d71`, branch `work/coord-rss-20261208`). Not re-measured on a full-CLI
run; see "Verification pending (2026-12-10)" at the end. Found from
`mir_shard_staged_batch_rss_growth_2026-12-07.md` "Follow-up 2", which
measured the full-CLI coordinator at 6,586 MiB and blamed it for "memory
budget cannot fit a MIR worker alongside the coordinator".

## Symptom

Full-CLI `native-build` (Stage 3 argv and environment, 1,896 closure modules,
12 GB cgroup and `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=12000000`). The
coordinator enters the HIR warm-up pool (`run_ledger_shards`, label
`hir-shard`) a few seconds in, at about 0.6 GB, and then grows linearly with
wall time, not with HIR progress, for the whole pool:

| run | binary | coordinator at pool start | slope over the pool | peak |
|---|---|---|---|---|
| CLIBASE (earlier, tree `099747a0c47`) | stage2 `45c4b5e7c0cc2de0` | 611 MiB | 0.913 MiB/s | 6,587 MiB at 6,835 s |

The MIR admission adds that peak to the 9.0 GB MIR floor: 6,770,524 kB +
9,000,000 kB > 12,000,000 kB, so no MIR worker starts.

## Owner

Not parse, HIR or inventory data. The parse closure is reclaimed before the
pool (`[parse-closure] ... scratch=reclaimed`); at pool start the live heap is
SCV/inventory rows and `sha256_text` buffers, about 0.6 GB in all. The HIR
pool's results go to the on-disk HIR cache; the coordinator keeps none of
them.

Heap profile of the coordinator (LD_PRELOAD shim, 16-frame stacks, 1 in 4
small blocks and every block of 64 KiB or more sampled; the shim unsets
`LD_PRELOAD` in its constructor so the pool is still admitted), live-byte
delta over 150 s of the pool, stage2 `45c4b5e7c0cc2de0`:

| owner | sampled bytes | share |
|---|---|---|
| live host probe (`shard_pool_live_probe_v1`: host config, /proc, cgroup parse) | 18.5 MiB | 77 % |
| HIR owner tick (`WorkerHirOwnerV1.tick` -> `ProcessObservationReservationV4.observe`, receipt decode/validate) | 5.5 MiB | 23 % |
| ledger probes (`hir_shard_recovery_blocked` path string) | 0.1 MiB | < 1 % |
| everything else | 0 | 0 |

Both owners are per-poll garbage allocated outside any transient scope, which
the no-GC coordinator never frees:

1. **The probe.** `run_ledger_shards` runs `shard_pool_live_probe_v1` once a
   second inside a transient scope for every pool except `hir-shard`. The
   exclusion (18c2b44cacb, a review follow-up) assumed the in-process HIR
   owners could be hurt by a process-global scope. They cannot: the owners
   are child processes observed synchronously from the coordinator's only
   thread (`/proc/<pid>/task`: the main thread plus the profiler's), and no
   tick runs between begin and end.
2. **The tick.** Every poll round (2-25 ms) the pool called `tick()` on each
   live owner. For a running worker the tick only re-observes it; the
   receipt arrays (`pov4_tuple4`), their decode and the BLOCKED path string
   stayed.

## Fix

- The probe and the peak-record write open their scope under `hir-shard`
  too; the "ran without a transient scope" note covers `hir-shard`, so a run
  log proves the scope engaged.
- `WorkerHirOwnerV1.tick_is_steady_v1` says whether a tick would change no
  field: owner live, no cancel, wall deadline or cleanup deadline armed, a
  reservation that is owned (not ready, not no-child), and an observation
  packet that is neither `Frozen` nor `CleanupFrozen`. The pool runs it, and
  the BLOCKED check, inside a transient scope; only the bool crosses the end.
  On false it calls `tick()` as before. `tick()` then observes a second time:
  a frozen receipt replays from runtime-owned buffers
  (`runtime_process_observation_reserved_v4_impl.h`), and a running child's
  stdout/stderr deltas already lived in the runtime's C buffers (the old tick
  dropped the non-terminal delta too). One difference: an observation that
  fails is now followed by the tick's own observation, which may succeed,
  instead of cancelling the worker on the first error.
- Spec `test/01_unit/app/cli/worker_hir_owner_v1_spec.spl`: the gate and the
  state/packet predicates, with every field-writing branch of
  `tick_observed_v1` (done, clock failure, cancel, wall deadline, armed or
  failed cleanup deadline, no reservation, ready/no-child, frozen,
  cleanup-frozen) as a negative case. Red on the base tree (8 of 11 fail: the
  helpers are absent), green on the branch.

## Measurements

All runs: tree `3bee356e703` (a pinned detached worktree), Stage 3 argv and
environment, fresh caches per run, 1 s RSS sampler on `/proc/<pid>/smaps_rollup`.
Binaries built by the seed from the same tree, differing only by this diff:
base stage2 `7f5d145a6e1aaf68`, fix `6a1d87ccab305047` (first fix commit pair)
and `e7c48df4651dede4` (final commits; comments and `@allow` only).

Pool slope, 900 s full-CLI runs, base first:

| run | binary | coordinator, 200-880 s slope | at 900 s |
|---|---|---|---|
| SB1 | base `7f5d145a6e1aaf68` | 0.884 MiB/s | 1,028 MiB |
| SF1 | fix `6a1d87ccab305047` | 0.000 MiB/s | 283 MiB |

HIR progress was the same in both (one HIR worker; HIR cache entries per
sampled second 0.30 base, 0.31 fix).

The scope engaged: no fix run (SF1, TF, FF) printed "ran without a transient
scope". A nested `begin` returns false and the caller runs unscoped, as
before (`transient_scope_state_tests.rs`, the seed runtime these stage2
binaries link). Relayed worker output is unchanged: FF and FB both carry
15,580 `[BOOTSTRAP-PHASE]` lines and the same 2 `failed module` rows, TF and
TB 24,955 and 0; the other log lines differ only in time-driven `[build]
phase=hir` progress lines. The single-thread observation (`/proc/<pid>/task`)
was made under the profiler shim only.

Full CLI to MIR scheduling, 12 GB cgroup and tree budget, fix first (the
short pair ran base first). The run is stopped once a MIR child exists. The
peak column is the 1 s sampler; the admission column is the coordinator's own
VmHWM as `[hir-shard] admission ... coordinator peak` prints it before MIR:

| run | binary | pool wall | coordinator peak (sampler) | VmHWM at MIR admission | MIR stage |
|---|---|---|---|---|---|
| FF | fix `e7c48df4651dede4` | 6,596 s | 524 MiB, at 7 s (startup); 271-334 MiB in the pool | 583,156 kB | `shards=8 parallel=1`, worker started |
| FB | base `7f5d145a6e1aaf68` | 6,555 s | 6,275 MiB at 6,555 s; 0.908 MiB/s | 6,450,652 kB | "memory budget cannot fit a MIR worker alongside the coordinator" |

Both runs: first HIR worker CRASH after 1,156 (fix) and 1,177 (base) claims,
second worker completes, 2 failed modules, as on CLIBASE. HIR worker peaks
4,678 and 5,007 MiB (fix), 4,799 and 4,553 MiB (base).

Headroom for MIR workers under the 12,000,000 kB tree budget and the
unchanged 9,000,000 kB MIR floor: base 12,000,000 - 6,450,652 = 5,549,348 kB,
no worker; fix 12,000,000 - 583,156 = 11,416,844 kB, one worker with
2,416,844 kB to spare. The coordinator gives back 5,867,496 kB (5.6 GiB) of
the budget.

test_runner_new (260 modules, 8 MIR shards), fix first: 277 objects and 265
SMF parts byte-identical as content-hash multisets (object file names carry
the producer identity), the 4 output files identical; capsule receipts differ
only by the absolute run-directory paths they record. Both runs fail the final
link on the known undefined `rt_font_load_bytes`. Coordinator peak 579 MiB fix
(`e7c48df4651dede4`), 610 MiB base, both at startup.

## Verification pending (2026-12-10)

Fix landed (#15530, merge `b87484173d71`); not verified natively on the full
CLI. Still needed: a Linux full-CLI `native-build` replay (1,896 closure
modules, 12 GB cgroup) that reads the coordinator RSS at MIR admission and its
growth slope against the 583,156 kB figure above, with `SIMPLE_MEM_SNAPSHOT_FILE`
set. The MIR-stage numbers come from the sibling file
`mir_shard_staged_batch_rss_growth_2026-12-07.md` ("Verification pending").

## Not done

- The whole tree is still far over 6 GB: one HIR worker peaks 4.5-5.0 GB and
  a MIR worker is admitted at the 9.0 GB floor; the MIR worker was not run
  to completion here.
- The coordinator's remaining peak is a 0.52-0.58 GB transient in its first
  seconds (SCV cold init, inventory, `sha256_text` buffers); it settles at
  ~280 MiB before the pool. Not attributed further.
- The steady (`true`) path of `tick_is_steady_v1` needs a live reservation,
  so the unit spec covers only its negative cases; the positive path is
  covered by the native runs (pool completion with a crashed and a finished
  worker on the full CLI, and the full test_runner_new build into MIR).
- The probe/tick split (77 / 23 %) is from the heap profile only; the two
  fixes were not measured one at a time natively.
- The heap profile ran on stage2 `45c4b5e7c0cc2de0` (tree `099747a0c47`);
  the slope A/B and full-CLI rows are same-tree.
- Byte identity was checked on test_runner_new only, not on the full CLI.
- The specs ran on the Rust seed: the stage2 binaries are slim-core and have
  no `test` command.
