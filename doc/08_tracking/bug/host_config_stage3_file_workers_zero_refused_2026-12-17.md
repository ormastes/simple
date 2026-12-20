# DESKTOP-VMF96U6 host config pins stage3_file_workers: 0, which release now refuses

- **ID:** `host_config_stage3_file_workers_zero_refused_2026-12-17`
- **Severity:** P2. The native Windows bootstrap on this host would abort at
  Stage 3 lane selection.
- **Status:** fix-implemented-verification-pending. The config value is changed;
  no Windows bootstrap has been run on it.
- **Where:** `config/host/DESKTOP-VMF96U6.sdn` (`stage3_file_workers`).

## Symptom

The host file set `stage3_file_workers: 0` with the comment "The per-file worker
pool refuses on the ballooned host (#8931)". Since PR #17746 (`208c9cd9950`,
"phase 1-5 default build is file -> obj; phased HIR/MIR only behind
SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1"), `bootstrap_select_stage3_file_workers`
refuses 0 unless that debug variable is set:

```
error: stage3_file_workers=0 (host-config) selects the phased HIR/MIR route, which is debug-only
```

The same abort was seen in WSL through
`host_env_wsl_inherits_windows_host_config_2026-12-17`. A native Windows
bootstrap on this host reads the same key and would abort the same way.

## History

- #8931 / `windows_balloon_memory_headroom_false_refusal_2026-11-13.md`: on this
  Hyper-V dynamic-memory guest, `GlobalMemoryStatusEx` under-reports available
  RAM. The fix (2026-11-24) is an **opt-in** physical-uncommitted witness on
  the build-start gate (`SIMPLE_BUILD_MEMORY_ALLOW_COMMIT_WITNESS=1`). It has not
  been verified on a live ballooned guest.
- `windows_msvc_release_bootstrap_lane_gaps_2026-11-22.md` §9: the per-file pool
  logged `per-file worker pool refused (hir_workers=0 mir_workers=0, need >= 2)`
  at 4.7 GB reported free. `file_worker_pool_refusal_v1`
  (`src/app/cli/file_worker_pool_refusal.spl`) still admits on reported free
  memory. The pool refusal is therefore **not known to be fixed** on this
  guest.
- `host_config_matrix_shard_knobs_unreachable_2026-11-23.md`: the matrix/shard
  knobs in the same file. Unchanged here.

## Decision

Set the key to `1`, the per-file pool (the release lane and the
`config/bootstrap.sdn` value), rather than remove it. Removing it would give the
same value. Keeping it explicit records the decision and its reason next to
the other host tuning. `SIMPLE_ALLOW_PHASED_DEBUG_BUILD` is not set anywhere.

## Verification

- Windows Git Bash: `sh scripts/setup/host-env.shs --get stage3_file_workers`
  -> `1`. `bootstrap_select_stage3_file_workers config/bootstrap.sdn` -> rc 0,
  `1 (host-config)`.
- `host-config-matrix-shard-knobs-test.shs`: 39 checks pass.

## Open / unverified

- No Windows bootstrap was run. If the balloon under-reports free memory
  again, the per-file pool can refuse at Stage 3. The phased fallback is gone,
  so that refusal is now a hard stop. The operator levers are freeing host
  memory, `mem_reserve_free_mib`, and the opt-in commit witness.
- `scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs` still retries a
  pool-refused planner build with `adm_run_planner_build 0` (lane-gaps §9). It
  was not checked whether native-build itself refuses that route without the
  debug variable. It is not changed here.

## 2026-12-18 Lane W1 Windows Verification (`3f7adfedb100`)

- Re-verified on Windows x86_64:
  - `sh scripts/setup/host-env.shs --get stage3_file_workers`: `1`.
  - `sh scripts/setup/host-env.shs --selftest`: `12 passed, 0 failed`.
- Held at `fix-implemented-verification-pending` under `blk_win_stage3_balloon_bootstrap_verify`: live Windows Stage 3 bootstrap on the ballooned guest and distinct `_spec.spl` `close_evidence` pair remain pending.
