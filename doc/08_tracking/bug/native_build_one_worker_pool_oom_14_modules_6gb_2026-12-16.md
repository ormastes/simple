# native-build one-worker pool is OOM-killed at the 6 GB cap on a 14-module closure

**Severity:** P1 (owner rule 2026-12-07: a build above 6 GB is a bug)
**Status:** fix-implemented-verification-pending
**Found by:** seed MC/DC probe-closure lane, 2026-12-16
**Related:** `seed_efa9a1b_native_build_threads2_oom_6gb_2026-12-15`, `seed_efa9a1b_native_build_mcdc_probe_link_undefined_2026-12-15`, `native_build_main_jit_demotion_keeps_coordinator_interpreted_2026-12-16`

## Observed

Seed `1b350d83ff4babb4` (release/1.0.0 bd08580), the site-J fixture under
`SIMPLE_MCDC_MODE=on` (closure 11 files, scope 14 units), 6 GB scope, before
the dedicated serial window: admission leaves one worker
(`[file-worker] workers=1`), the build takes the per-file pool
(`unit-dispatch total=14`) and the scope is OOM-killed (264 s, rc 143). The
tree is the interpreted coordinator (~2.6 GB) + the unit worker (~2.6 GB) +
the worker's compile child.

## Mitigation (not the fix)

A dedicated serial window (`DIRECT_FAST_PATH_SERIAL_MAX_MODULES_V1` = 16,
`direct_fast_path_window_max_v1`) routes a one-worker build with <= 16 dirty
units in process. Above 16 dirty units the one-worker pool is still taken and
this shape still exceeds 6 GB.

## Fix implemented (Next step 1)

- `src/app/cli/one_worker_inline_pool.spl` and `src/app/cli/native_build_main.spl`
  (`run_one_worker_inline_pool_v1` in `run_file_worker_pool_v1`): when `parallel == 1`
  enters the pool path (unless `SIMPLE_FILE_WORKER_INLINE_POOL=0|off|false`), the
  coordinator runs `run_native_file_worker_v1` (`--file-worker=0/1`, owner `0/1@0`)
  in-process instead of spawning a middleman `--file-worker=0/1` OS process.
- Worker-scoped env vars (`SIMPLE_FILE_WORKER_QUEUE`, `SIMPLE_FILE_WORKER_OWNER`,
  `SIMPLE_FILE_WORKER_HIR_QUEUE`, `SIMPLE_GLOBAL_DATASET_MAX_BYTES`,
  `SIMPLE_FILE_WORKER_UNIT`, `SIMPLE_HIR_SHARD_*`, `SIMPLE_MIR_SHARD*`, etc.,
  including `NativeFileUnitProcessInvokerV1.run_unit`) are saved and restored
  unconditionally on both pass and fail, and ledger sealing/outcome/error
  synthesis matches `run_ledger_shards`.
- Verified via `test/01_unit/app/cli/one_worker_inline_pool_spec.spl` (8/8
  `--mode=interpreter` + 2 red/green mutations). Native Linux seed site-J 6 GB
  RSS qualification (`stage: seed`, `execution: native`) remains pending.

## Next steps

1. Make a one-worker pool cost no more than coordinator + one compile process:
   do not keep a separate unit-worker process resident beside its compile
   child, or release coordinator state before spawning.
2. Fix the coordinator JIT demotion (related record), which accounts for the
   ~2.6 GB the coordinator holds.


## 2026-12-17 Wave 3 L3 verification (`thor` `linux_aarch64`)

- **Status:** `verification_pending`
- `SEED test test/01_unit/app/cli/one_worker_inline_pool_spec.spl --mode=interpreter`: 8/8 PASS.
- `SEED test test/01_unit/compiler/driver/direct_fast_path_admitted_threads_spec.spl --mode=interpreter`: 9/9 PASS.
- `SEED native-build` with `SIMPLE_MCDC_MODE=on SIMPLE_NATIVE_FILE_WORKERS=1 SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=6291456` on `test/02_integration/compiler/allocation_owner_identity_native_probe.spl`: timed out at 180s (`rc=124`) because `SEED` still JIT-demotes `src/app/cli/native_build_main.spl` (`source_root_resolve_git_symlink_dir_v1` default argument -> whole module dropped to interpreter), reaching `[scv] decode progress=20000/53495` at 180s.
- Blocker: resolve `native_build_main.spl` JIT demotion and complete `SEED native-build` 6 GB site-J RSS qualification under `SIMPLE_MCDC_MODE=on`.
