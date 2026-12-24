# Goal-Win W2-2 Stage 3 Verification on DESKTOP-VMF96U6 (2026-12-24)

- **Host:** `DESKTOP-VMF96U6` (Windows 11 Pro 10.0.26300, the ballooned Hyper-V host named by
  `blk_win_stage3_balloon_bootstrap_verify`)
- **Tracking branch:** `work/w2-stage3-host-config-close-20261224` from `origin/release/1.0.0` `294edd2536e`
- **Stage 3 worktree:** `C:/dev/wt-goal-w2-bootstrap` (`work/goal-win-w2-bootstrap-20261219`, base
  `dea13bee856`, plus uncommitted patches equivalent to `1d247c1029e`, `39fa8fd26e7` and the
  `parse_impl_target_type(..., false)` change of PR #20210, all of which are now on `release/1.0.0`).
  The Stage 3 source tree was therefore NOT a clean release commit; `source_sha` below names the base.

## 1. Stage 3 file-worker selection, no override

Run in the clean release worktree with `SIMPLE_FILE_WORKERS` and `SIMPLE_ALLOW_PHASED_DEBUG_BUILD`
unset, through the same function `scripts/bootstrap/bootstrap-from-scratch.sh` calls (line 5505 at `294edd2536e`):

```
(unset SIMPLE_FILE_WORKERS SIMPLE_ALLOW_PHASED_DEBUG_BUILD
 . scripts/bootstrap/bootstrap-jobs.shs
 bootstrap_select_stage3_file_workers "$PWD/config/bootstrap.sdn")
rc=0 Stage 3 file workers: 1 (source: host-config)
sh scripts/setup/host-env.shs --get stage3_file_workers   -> 1 (rc 0)
config/host/DESKTOP-VMF96U6.sdn:60  stage3_file_workers: 1
```

The selection comes from host config, is `1`, and is not refused as a debug-only (phased) build.

## 2. Stage 3 (P3b) build with the selected value

The Phase 3a compiler (`build/phased-selfhost/phase3-a/simple.exe`,
sha256 `66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`) built Stage 3 with
`native-build --target x86_64-pc-windows-msvc --backend llvm --mode one-binary --entry src/app/cli/main.spl`
and `SIMPLE_FILE_WORKERS=1`, the value the script passes to its Stage 3 child for this host. The run was
driven by the phased-selfhost commands, not by `bootstrap-from-scratch.sh` end to end.

- Exit observer (`build/phased-selfhost-p3b/logs/stage3-b-inc-observer.log.status.sdn`):
  `state: completed`, `shell_exit_status: 0`, `native_exit_status: 0x00000000`, `output_exists: true`,
  `silent_pre_link_death: false`, 2026-12-23 14:02:54 -> 23:52:51 KST (after one resume: attempt 1 exited 1 on a file-worker pool `0xC0000005` crash with `failed_modules=1367`, not a refusal; kept as
  `stage3-b-inc-observer.attempt1.*`).
- `[file-worker] receipts=3576 overlap_proven=true`
- Artifact: 124,420,608 bytes, sha256 `3d6ae5e40f8c335fc1da88bef8ed2955ba5f2dc9e278e28b2be73081eb6dc9a3`
  (re-hashed 2026-12-24 from `phase3-b/simple.exe.w5b1-observer.bak`), `--version` -> `Simple v1.0.0-rc.1`.

## 3. Close evidence specs

Pair: `test/01_unit/scripts/host_config_stage3_file_workers_repro_spec.spl` and
`test/01_unit/scripts/host_config_stage3_file_workers_prevention_spec.spl`. Both passed 1/1 in the
2026-12-19 receipt `w2_20261219_host_env`.

Re-running them on the Stage 3 binary on 2026-12-24 failed in the harness, not in the specs:

- `simple.exe test <spec>` with the deployed 2026-12-15 `simple_test_runner.exe` placed beside the
  core_host_slim binary: rc 1, `function 'lib.nogc_sync_mut.mcdc.probe_registry.McdcProbeRegistry::create'
  not found by symbol ID 48` (runner and binary are from different sources).
- `SIMPLE_EXECUTION_MODE=interpreter simple.exe run <spec>`: rc 1, `unresolved method call: to_equal
  (receiver kind i64)`. This binary predates the spec-prelude selection of PR #20229.
- Without the runner, `test` exits 2 with `CORE-E-OPTIONAL-TOOL`.

A Stage 4 binary built from current release is needed to re-run them on this host.

## Not covered

- Stage 4 (P4) is not part of this record. The previous P4a attempt stopped on
  `2026-12-22_stage3_mir_erased_generic_record_identity_divergence`; an incremental P3b rebuild with the
  fix was still running when this was written.
- The Windows TODO list in the original W2-2 brief (936, 948, ...) is not verified here.
