# seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15 — seed `native-build --threads 2` of a 100-line fixture is OOM-killed at the 6 GB cap

**Severity:** P1 (owner rule 2026-12-07: > 6 GB build RSS is a bug; blocks the seed redeploy)
**Status:** verification_pending (fixed 2026-12-16 on `work/seed-native-build-p1s-20261216`; e2e green on seed d761b50, awaits the seed redeploy)
**Found by:** site-J lane (`work/audit-followups-20261215`), 2026-12-15

## Binary

`~/.claude/handover/sub4-20261213/seed_efa9a1bacafe`, Rust seed built from
release/1.0.0 `efa9a1bacafe`, sha256 `fec6b1562a5c8773…`, aarch64.

## Command

cwd `/home/yoon/dev/simple-sub4-audit` (release/1.0.0 `efa9a1bacaf` + site-J lane), 15:48:04:

```
systemd-run --user --scope -q -p MemoryMax=6G nice -n 19 \
  env SIMPLE_BIN=<seed> <seed> test test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl
# the spec runs: env SIMPLE_BOOTSTRAP=1 <seed> native-build --source <dir> --entry <dir>/repro.spl \
#   --entry-closure --threads 2 -o <dir>/repro.bin
```

The fixture is the 70-line site-J probe (`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/repro.spl`).

## Observed

The scope was OOM-killed at 15:50:44, ~2 min 40 s in (2 min 46 s CPU):
`run-r175a1bfe….scope: A process of this unit has been killed by the OOM killer`
(`/home/yoon/.claude/handover/sub4-20261213/sj_seed_findings/threads2_oom_journal.txt`). Peak RSS is the 6 GB cap (the scope also
holds the `test` harness process). Not recorded per process, because the kill
cut `/usr/bin/time` short.

For comparison, the same fixture on the same seed:
- `--threads 1` is refused up front (`per-file worker pool refused (hir_workers=1 mir_workers=0, need >= 2)`);
- no `--threads`: 324 s, 2,661,092 KiB max RSS (then fails at link, see
  `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`);
- the same build log reports `hir-shard admission worker estimate=2097152 kB
  (coordinator peak 2687812 kB reserved for the coordinator only)`, so a
  2-worker pool plus the coordinator is budgeted at ~6.9 GB for a one-module
  entry.

## Next steps

Profile the 2-worker pool on a trivial entry. A 1-module fixture should not
size workers from the coordinator's compiler-closure estimate. Do not raise
the cap.

## Root cause (2026-12-16)

Not the HIR worker budget. Under the seed the coordinator cannot inline the
compile in process (`native_build_inproc_inline_admitted_v1` needs the
compiled-bootstrap routing), so `run_file_worker_pool_v1` passes
`explicit_pool_force=true` for any dirty unit. `direct_fast_path_unified_decide_v1`
then falls through to `direct_fast_path_decide_v1`, which routes to the pool on
the RAW argv `--threads 2` ("explicit-threads-override") even though admission
had already clamped the pool to one worker (`[file-worker] workers=1`, scope of
1 module). Without `--threads` the same build takes `direct-in-process`.

The pool route keeps three seed-sized processes resident for one module:
the idle coordinator (interpreted `native_build_main.spl`, ~2.6 GB), the unit
worker (~2.6 GB) and the worker's own compile child (1.3 GB and growing). Tree
RSS 6,308,404 kB at the kill (fresh seed d761b50, `check-process-tree-rss.shs`).

## Fix

`direct_fast_path_admitted_threads_v1(requested, admitted_workers)`
(`direct_fast_path_v1.spl`) clamps the argv request to the admitted pool size;
`run_file_worker_pool_v1` passes the clamped count into the unified decision.
A one-worker pool for one dirty unit now takes the default in-process route;
a pool that admits >= 2 workers still honours `--threads`.
Spec: `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl`.

## Verification (seed d761b50 sha256 721b345807b9517d, built from release/1.0.0 d761b50e50d)

Spec: red on d761b50e50d (3/3 fail, helper absent) -> green with the fix (3/3).
End to end, the 70-line site-J fixture, `native-build --entry-closure`, one
`systemd-run --user --scope -p MemoryMax=6G` per run, private
`SIMPLE_CACHE_SCOPE` per run, before = pristine d761b50e50d worktree, after =
the fix; runs paired and order alternated:

| run | wall | cgroup memory.peak | tree RSS peak | largest process | result |
|---|---|---|---|---|---|
| before `--threads 2` | 194 s | 6,291,456 kB (cap) | 6,308,404 kB (earlier run) | - | OOM-killed, rc 143 |
| after `--threads 2` | 246 s | 5,355,292 kB | 5,215,132 kB | 2,682,096 kB | links, prints DONE |
| before default threads | 400 s | 6,045,880 kB | 5,207,408 kB | 2,800,196 kB | links, prints DONE |
| after default threads | 325 s | 5,139,932 kB | 5,139,132 kB | 2,660,112 kB | links, prints DONE |

Default-threads runs take the same route before and after (no regression; the
wall difference is shared-host noise). No storage change: same artifacts.

## Still open (finding, not fixed here)

The default route itself sits at 5.1-6.0 GB cgroup peak for a one-module
fixture, because the coordinator keeps its whole interpreted program
(~2.6 GB) resident while its `native_build_worker.spl` child compiles. That
margin is thin under a 6 GB cap plus a `test` harness. Shrinking it needs a
design choice (release coordinator state before spawning, run the compile in
the coordinator for <= 1 dirty unit, or exec the worker in place).

**Coupled to the MC/DC record.** The clamp covers the one-dirty-unit route
only. Under the test runner (`SIMPLE_MCDC_MODE=on`) the site-J build needs the
probe owner; once that resolves the closure is multi-module and the build takes
the per-file pool, which is the 3-process shape. Measured with
`--source src/lib` added: pool route over 9,507 scope units, OOM-killed at the
cap (390 s). So the redeploy stays blocked until the MC/DC owner admission is
decided and that route is measured under 6 GB. Tables above are n=1 per row;
compare on tree RSS (cgroup `memory.peak` includes reclaimable page cache).

## Verification Update (2026-12-19, Linux AArch64, HEAD `84a3d6579e0`)

- **Status:** `verification_pending`
- `test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl` (`SEED_TIP`): `9 total, 9 passed, 0 failed`.
- `test/01_unit/compiler/driver/native_build_mcdc_closure_spec.spl` (`SEED_TIP`): `4 total, 4 passed, 0 failed`.
- Direct `native-build --entry-closure --threads 2` of the 70-line site-J fixture on rebuilt HEAD seed (`84a3d6579e0acfd7b412b7993f60fc8873661731`, `sha256:6311bf7685c5698809194e3b99a9974a7f277f01b314d0bc2bb60f9cf92c7bc9`) under `systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0`: `BUILD_RC=0`, `RUN_RC=0`, prints `DONE`.
- `test/01_unit/compiler/50.mir/struct_param_mut_sibling_entry_copy_spec.spl` (`HEAD` seed `test` with `SIMPLE_MCDC_MODE=on`): **`0/1 FAIL`** (`exit 1`) — `E-DRV-STREAM-MCDC: explicit streaming requires MC/DC off` with `coordinator peak 5096224 kB` + `measured worker peak commit=5167740 kB` (`workers=14`, `>6 GB` combined). Kept `verification_pending`.
