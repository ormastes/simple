# Per-file worker pool segfaults on the full compiler closure (exit=139)

Date: 2026-12-10
Lane: p4rel (release/1.0.0 self-hosted P4 bootstrap)
Severity: release-blocking for the default per-file native-build route on
large closures; the P4b release bootstrap had to be rerouted to the
unit=modules (shard) route as a workaround.

## Symptom

`simple native-build --profile=prod --release --strip --entry-closure --entry
src/app/cli/main.spl ...` over the full ~1696-module compiler closure with the
default per-file worker pool (COMPILE_MODE=file → `SIMPLE_FILE_WORKERS=1`)
deterministically crashes every file worker:

```
[file-worker] owner=2/3@0 unit exit=139 crash=true hir_claimed=0 mir_claimed=0 closure_incomplete=false orphan_picks=67
[file-worker] owner=2/3@0 status=BLOCKED exit=1 claimed=0 sealed=0 finished=false
...
[file-worker] aggregate failure exit=1 failed_modules=1696 blocked=incomplete worker or ledger publication ...; link blocked
error: file-worker pool exit=1 failed_modules=1696 ...
```

- exit=139 = SIGSEGV in the worker process.
- The crash is early: `hir_claimed=0`, before the worker claims HIR rows.
- `orphan_picks=67` is identical across independent binaries → the crash is
  deterministic, not a memory-pressure race.
- No worker stderr, core, or ICE artifact is captured; `dmesg` is restricted
  on the reporting host, so no fault address is available yet.

## A/B evidence (ownership: upstream, not a lane artifact)

Same command, same env, same source rev (`9906f8a2ea2`-class), 2026-12-10:

| Producer binary | Provenance | Result |
|---|---|---|
| handlink-rel9-p4a/simple-debug-b5 (sha 1a7a90b4) | lane hand-link from accepted builder3 objects | exit=139, owner=2/3@0, orphan_picks=67 |
| handlink-rel12-p4a/simple-debug (sha 050a6a8fb5f8f2ae) | lane hand-link from rel9 build-rel12 objects | exit=139, owner=2/3@0, orphan_picks=67 |
| hello-sized closures (any binary, debug or `--profile=prod --release --strip`) | — | PASS (no file-worker lines; pool not engaged or too small to trigger) |

Two independently produced binaries from the same source revision crash at
the identical site, so the defect is in the source/route, not in either
binary's link. The full-closure per-file route has never completed in-lane
(prior bootstrap builds used the unit=modules route or failed earlier), so
the regression window is wide: any change between the last known-good full
closure per-file build and `fb146c97b24..9906f8a2ea2` (suspects include the
COW fork-worker work `715f59c461f`/`77dcaf5c2ee` and the admission hardening
`fb146c97b24`, but the crash predates neither's verification on this route).

## Environment

- Host: linux-aarch64, 20 cpus, 84 GiB cgroup scope, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=48234496`,
  `SIMPLE_MIR_SHARD_COUNT=2`, `SIMPLE_MIR_SHARD_WORKER_KB=13333333`,
  `SIMPLE_HIR_SHARD_WORKER_KB=9333333`, `SIMPLE_KERNEL_K1_POLICY=llvm-cranelift`.
- Closure: 1696 modules (full compiler + lib), `--entry-closure` published
  successfully before the fan-out (`[parse-closure] parent_walks=1
  selected=1696 request=0dbb...`) — the crash is NOT the admission gate.

## Related findings (same lane session)

1. The positional per-file route admission refusal fixed in PR #15943 was
   discovered on this same route; with `--entry-closure` the pool gets past
   admission and then segfaults — the two defects are independent layers.
2. `scripts/bootstrap/build-phase3-phase4.shs` `run_stage3_hello` hardcodes
   `--threads 1`; under `COMPILE_MODE=shard` (`SIMPLE_HIR_SHARDING=1`) the
   per-file pool refuses (`need >= 2`, no fallback) and the whole P4 phase
   aborts. Shard mode and the current smoke step are incompatible as shipped.
3. Lane workaround in use (reltip11 worktree only, NOT upstream): the
   cli-release step forces `SIMPLE_FILE_WORKERS=0` + `SIMPLE_HIR_SHARDING=1`
   + `SIMPLE_MIR_SHARDING=1` (unit=modules route), and the smoke step carries
   `--entry-closure --threads 2`. Both to be removed once this bug is fixed.

## Next steps for investigation

- Reproduce under a core-dumping wrapper (`ulimit -c`, or
  `SIMPLE_ICE_*`-class handlers if they cover worker segfaults) to capture the
  faulting stack; the crash site is early (pre-HIR-claim), so a debug build of
  the producer plus `catchsegv`-style logging should localize it quickly.
- Bisect the route between the last known-good per-file full-closure build
  and the current tip, starting with the COW fork-worker commits.
- Check whether `orphan_picks=67` replay (a worker picking up 67 orphaned
  claims from a dead sibling) dereferences a sealed/terminalized claim — the
  recovery path in `driver_hir_recovery.spl` is a natural crash candidate.
