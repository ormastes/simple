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

## Follow-up 2026-12-11: in-process SIGSEGV observation with fault address

1. **Second SIGSEGV observation (in-process, possible shared cause).** The
   worker runs above recorded exit=139 without stderr or a fault address.
   Separately, the builder2-built diagnostic P4b release compiler
   (`handlink-rel12-p4b/simple`, sha256 prefix `83cbc9d14b6e6f11`,
   1569/1569 objects compiled in 2h57m under a 100G scope with
   `SIMPLE_MIR_SHARD_COUNT=1` + 64G tree budget, hand-linked past builder2's
   stale Stage-4 provider list) crashes on a 190-module closure with no
   worker processes at all:
   `--threads 1 SIMPLE_MIR_SHARDING=0 SIMPLE_FILE_WORKERS=0` (24G scope) on
   `test/02_integration/lib/container/oci_scripted_churn_collector_spec.spl`
   (190 modules / 424 files) dies in `phase=parse`:
   `[simple-runtime][error] rejected invalid array handle before dereference;
   probable compiler/FFI ABI mismatch (value_bits=0x0000c2e92681cd81)` ->
   `SIGSEGV at 0x13888 (si_code=1: address not mapped)` (exit 139).
   A 1-file hello closure still compiles and runs (`P4B-HELLO-OK`). Whether
   this in-process crash shares the root cause of the worker exit=139 is not
   yet proven.
2. **Official diagnostic verify chain (`p4b-official-20261210-234832-`):**
   `--version`, hello, and `agent_cli_spec` pass; all native-compiling specs
   (`optional_interpolation_render`, `if_val_payload_interp_type`,
   `optional_for_and_generic_class_arg`, `agent_placement`,
   `agent_legacy_refusal`, `agent_run_plan_v1`,
   `controller_agent_pane_author_v4`, `container_execution_v2`,
   `caret_orchestrator_container_agy_acceptance`,
   `caret_orchestrator_container_agy_linux_acceptance`) fail with the same
   `invalid array handle` -> exit 139 child crash. `caretcli` pinned exits 1;
   SSH qualification fails rebuilding its peer (`file-worker pool recorded no
   MIR module verdict exit=1`). `container_exec_v3`, `container_exec_installed_v3`
   and `container_primary_attach_v1` return rc=5 on the verify harness's 8G
   scope cap (16G requested), not a product verdict.
3. **CI RC74 compiler tested (`rc-1.0.0-rc.74-linux-aarch64`, phase3b sha256
   `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857` @
   `da3618d33f3`):** predates both `fb146c97b24` and `27815d2b318`. Clears
   HIR admission on the 190-module churn closure, then fails phase 3 with
   `[hir-cache] store failed at write .../*.parser-v4.hir` (Dec-2 cache writer
   vs the reltip11 snapshot), so it cannot build the newer tree either.
4. **Stage-5 note:** 8/9 Stage-5 tools built cleanly with builder2. Only
   `simple_build_runner` failed, on an unrelated short-borrow diagnostic in
   `src/compiler/80.driver/cache/cas/verified_cas_store.spl:799` (tracked in
   `todo_db.sdn`).
