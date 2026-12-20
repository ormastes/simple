# Profile HIR workers have been Darwin-only since 35541505cd5: Linux lacks PROCESS_GROUP_RETIRE

- Status: CLOSED (2026-12-19) — verified on `linux-aarch64` and `linux_x86_64` (`sh scripts/check/check-process-v4-group-admission.shs` PASS 13 checks incl. 36/94 selfchecks, `--threads=2` native-build hello PASS, `worker_hir_owner_*` SSpecs PASS 19/19; `doc/08_tracking/evidence/audit_fixed_batch2_2026-12-19.md`)
- Severity: P1. On Linux, every HIR shard pool (the coordinator and the Stage 3 capsule) runs serially.
- Found: 2026-11-12, by the early Phase 3 lane on aarch64 Linux
- Component: `src/runtime/runtime_process_owned.c` (Process Observation V4 owner)
- Next gate (2026-11-12, with a Stage 2 built against this fix): `owned executable pin was rejected` — see `profile_hir_workers_linux_pin_rejects_dynamic_elf_2026-11-12.md`

## Observation
With every env admission fixed (#8610, #8619, #8639), the HIR profile admits the pool, but every owner fails to start:

```
[hir-shard] owner=0/2@0 reason: HIR worker process observation unavailable: process-group-retire
```

`worker_hir_owner_start_v1` requires the full monitor-group capability set (`process_observation_monitor_group_gap_v4`) and asks for the `ProcessGroup` descendant policy. On Linux the C owner:
- never advertised `POV4_CAP_PROCESS_GROUP_RETIRE` (`POV4_CAPABILITIES` has it only in the Darwin set);
- admitted only `POV4_DESCENDANT_LEADER` outside Darwin;
- had no Linux body in `owned_group_retire_ready`: it fell through to `#else return 0`, so a Linux group could never retire.

## Why runs 13 and 15 did not show it
- Their phase C matrix tool rows resolved to `[shard] threads=1`, because the host bound was 2 and the 24 GiB parse estimate applied. So no HIR pool was ever spawned.
- The Stage 3 capsule HIR pass was refused earlier, before any owner start, because its `native-build ...` base failed the canonical-route check (fixed in #8520). After that, absent-turned-empty env keys refused it (fixed in #8610, #8619 and #8639).
- The failure only became visible after #8639 added the `reason:` print. Until then a failed start showed only `status=CRASH exit=-1 claimed=0`.

## Fix (this change)
- `owned_linux_group_live`: counts the live members of a pgid with a `/proc` scan. It splits each `/proc/<pid>/stat` at the LAST `)`, because comm may contain spaces or parentheses. A member counts as live unless its state is `Z`/`X`. A process that exits mid-scan (ENOENT/ESRCH) counts as absent. Any other read or parse failure is a sampling failure and never counts as absence.
- `owned_group_retire_ready` now has a Linux body, the same one Darwin uses, with this order: deadline check, then scan, then signal only a group the scan found non-empty. The unreaped leader pins pgid == pid, so the id cannot be recycled between the scan and `kill(-pgid)`. The check runs only for an exited, unreaped leader (the retire check) and at the cleanup deadline, never on an ordinary poll tick.
- Fail closed: `POV4_CAP_PROCESS_GROUP_RETIRE` is advertised, and `POV4_DESCENDANT_PROCESS_GROUP` is admitted, on Linux only when a probe scan of this process's own group succeeds (`owned_linux_group_retire_available`). Otherwise the owner refuses exactly as before.
- No new exported `rt_*` symbol.

## Alternative considered (for review)
`prctl(PR_SET_CHILD_SUBREAPER)` on the coordinator, plus `waitid(P_PGID, pgid, WEXITED|WNOHANG|WNOWAIT)`. This would avoid the `/proc` scan, and orphaned group members would be reparented to the coordinator, so it could observe them. However:
- it changes reparenting for every descendant of the coordinator process, not only HIR workers, and makes the coordinator responsible for reaping all of them;
- `waitid(P_PGID)` reports exited members, not running ones. A count of live members still needs bookkeeping, or a second probe such as `kill(-pgid, 0)`, and that probe cannot tell zombies from runners;
- it does not cover members that never became the coordinator's descendants.
The `/proc` scan is local to the owner, side-effect free, and matches the Darwin semantics (a zombie is not live).

## Evidence
- `src/runtime/test/runtime_process_group_retire_linux_selfcheck.c`. The test runs a leader in its own pgid together with a grandchild, then lets the leader exit unreaped. It asserts four things: the capability is advertised; "not ready" holds while the grandchild runs; "ready" is reached only after the grandchild is retired; and ready comes from an empty-group sample, not the cleanup deadline.
  - Red on origin/release/1.0.0 `196100d40ec`: 3 failures (capability not advertised, never ready, grandchild still running).
  - Green: 8/8 checks, stable across 4 consecutive runs.
- `check-c-runtime-compiles-push.shs`: the same 20 pre-existing vector-provider failures on base and on this change. `runtime_process_owned.c` compiles clean with `-Wall -Wextra`.
- Native confirmation is PENDING: a Phase 1 runtime authority plus Stage 2 rebuild, then the 3-file pre-flight (`completed_workers=2`) and the Stage 3-shape probe. This is sequenced by the coordinator around run 17.

## Verification 2026-11-22 (aarch64 Linux) — partial evidence (Stage 3-shape probe still pending)

- Host: Linux aarch64 (6.17.0-1032-nvidia), clang 23.1.0, worktree at `origin/release/1.0.0` `3c2e4556b6d`.
- Fix commit `998622c8624` is an ancestor of `c1a10190b97`, the source of the Stage 2 used below.
- Unit: `systemd-run --user --scope -p MemoryMax=8G sh scripts/check/check-process-v4-group-admission.shs` ->
  `runtime_process_observation_v4_selfcheck: PASS`,
  `runtime_process_group_retire_linux_selfcheck: PASS (36 checks)`,
  fault-wrapped build `PASS (94 checks)`, cgroup.events parser 27/0. The gate's
  final stage (population-only `runtime_linux_group_owner_unavailable_selfcheck.c`)
  still fails to compile; that is the separately tracked, pre-existing
  `linux_group_owner_unavailable_selfcheck_stale_2026-11-13.md`, not this bug.
- Native: Stage 2 `stage2-admitted/simple` SHA-256
  `ef46f0d2ab4274c4550530851db407bf9bad7f21bfabd50f9b56e87e77fd58d6`
  (runtime authority `libsimple_native_all.a` `1ee15fcff9ea14aaa17e2755b3711d73326b45533599dc49656267e5f9372b01`,
  integ25 s2probe). Its sanity receipts (`stage2-sanity.env`, bound to that sha)
  report `result=pass raw_status=0` for both frontend-bootstrap runs; every
  probe log shows `[hir-shard] done shard=N/6 ... claimed=1` (the HIR pool goes
  through `worker_hir_owner_start_v1` with `ProcessObservationDescendantPolicyV4.ProcessGroup`,
  `native_build_main.spl:1316`) and zero `process-group-retire` / `reason:` refusals.
  The p4 `cli-f26` full-CLI build on the same Stage 2 (log read-only) admitted
  `threads=8` HIR owners, each its own process-group leader, and reported
  `[hir-shard] completed_workers=7 failed_workers=1 failed_modules=2 unfinished=0`;
  the failed owner is `status=FAILED exit=1 ... finished=true` (module compile
  errors in `codegen.spl` and `os_build_run.spl`), i.e. it too was retired.
- First-hand: this session's own native-build probe on the same Stage 2
  (`MemoryMax=8G`) logged 69 `[hir-shard] done` lines through the ProcessGroup
  owner, rc 0, zero `process-group-retire` / `reason:` lines.
- Substitution, stated: the record's literal gates (3-file pre-flight
  `completed_workers=2`, Stage 3-shape probe) were not re-run as named; the
  6-owner sanity pools, the cli-f26 8-owner pool and the probe above stand in.


## Apple M4 Host Verification (2026-12-09, Wave 4)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `BuildVersion 25F71`, 24 GiB RAM)
- All 5 Darwin V4 process observation/pin/retire C selfchecks passed on macOS 26.5 when compiled with `-Wno-deprecated-declarations` (macOS 26.0 deprecated `posix_spawn_file_actions_addfchdir_np` in `src/runtime/runtime_sosix_darwin_process_private.h:120`):
  - `runtime_process_observation_v4_darwin_live_selfcheck.c`: **PASS**
  - `runtime_process_observation_v4_darwin_selfcheck.c`: **PASS**
  - `runtime_process_observation_v4_darwin_interrupted_wait_selfcheck.c`: **PASS**
  - `runtime_process_observation_reserved_v4_darwin_selfcheck.c`: **PASS**
  - `runtime_process_darwin_pin_selfcheck.c`: **PASS**
