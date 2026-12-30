# Win Parallel Lane A — Stage2/CI Bug Verification Evidence (2026-12-21 / 2026-12-22)

- **Branch:** `work/goal-win-parallel-lane-a-20261222` (base `origin/release/1.0.0` at `0c4426e055c05df080939de9aaf6add161afaaa9`)
- **Host:** `windows_x86_64` (Git Bash `C:/dev/tool/Git/bin/sh.exe`, `clang version 18.1.8` `x86_64-pc-windows-msvc`)
- **Simple seed executable:** `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe` (21,128,192 B, mtime `2026-12-10T02:04:44Z`, SHA-256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`)
  - Contains `rt_process_observation_v4_capabilities_value`: `True`
  - Contains `rt_driver_submit_child_exit`: `False`
- **Read-only local Phase 2 binary:** `C:/dev/wt-goal-w2-bootstrap/build/phased-selfhost/phase2/simple.exe` (59,334,656 B, mtime `2026-12-19T15:15:39Z`, SHA-256 `11d6765ab9318ccfa0fc4f8e989cf51d6caf9d8072761530c2108e7aa2373b18`)
  - Contains `rt_process_observation_v4_capabilities_value`: `True`
  - Contains `rt_driver_submit_child_exit`: `True`
  - `--version` exit code: `-1073741511` (`STATUS_ENTRYPOINT_NOT_FOUND`)
- **Deployed `bin/release/x86_64-pc-windows-msvc/simple.exe`:** absent

## Live CI Runs Inspected

1. **`windows-build.yml` run `50768634605`** (`headSha=92577134e0ca521fe24deb98bc64eaadc25e2424`, `status=completed`, `conclusion=failure`):
   - Job `156665536157` (`private-windows-gitlink`): `completed/success` — artifact `17426348988` (`created=1, failed=0, pending_untracked=0, result=complete`).
   - Job `156665536875` (`Windows MSVC`): ran with `--resume-stage3-from-admitted=build/bootstrap`; materialized symlinks (`created=62 already_ok=0 skipped_pending(target missing)=0 failed=0 strict_missing=1`, receipt `windows-materialized-links.1258.env`); retained Stage 2 MSVC `simple.exe` `b91ccb9b9f540f1da61aa69a8022cc15adfae56f41b8090bc6f62fe914f909a9` (`compiler_hash_status=PASS`, `compiler_version` PASS rc=0).
   - Artifact `17439724185` (`msvc-bootstrap-critical-92577134e0ca521fe24deb98bc64eaadc25e2424`) inspected:
     - `stage2-compiler-tests.log`: `tree RSS cap: 9579366 KiB, build-threads=1 ... bound small-host-one-worker; ... Windows per-file route: 1-thread single-unit low-memory admitted (SIMPLE_FILE_WORKERS=1, SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1)`
     - `matrix/verification/logs/compiler_cli_build.log`:
       - `verification_native_route=SIMPLE_BOOTSTRAP_STAGE3=1 SIMPLE_MIR_SHARDING=0 SIMPLE_MIR_SHARD_COUNT=8`
       - `verification_memory_mode=small-host-single-unit-low-memory`
       - `[hir-shard] admission SIMPLE_HIR_SHARD_WORKER_KB=3000000 source=override recorded_kib=0 budget_kib=3000000`
       - `[hir-shard] admission worker estimate=3000000 kB (coordinator peak 912776 kB reserved for the coordinator only); warmup pool only, RSS guard authoritative`
       - Zero `[hir-shard] BLOCKED` / V4 observation refusal lines.
       - `[file-worker] workers=1`, `[file-worker] unit-dispatch total=4483 pure=0 macro=18 aop=66 tldr=4399 remote=0`
       - Completed multiple `[hir-shard] done shard=0/1 lowered=4` / `[mir-shard] done owner=0/1@0+fork-m0..m3 claimed=4 passed=4` / `aop_weave` / `native_cache` units and entered `native_compile`.
     - Step 32 exited `status=88` (`rss-cap-exceeded cap_kib=9579366 peak_kib=9696688`).
     - No `Stage3MaterializedConsumer` line appeared in the MSVC job log because `--resume-stage3-from-admitted=build/bootstrap` resumed past Cargo.
2. **`platform-wide-rc.yml` run `50833650081`** (`headSha=4af595689489deda85d34081f67395cbf5f31844`, `status=in_progress`):
   - Job `156920840601` (`Native Windows MSVC windows-x86_64-msvc (release)`): Step 8 `Materialize Windows source aliases` completed/success; Step 10 `Download qualified windows-x86_64-msvc RC producer` still `in_progress`; Step 13 `Build Windows MSVC simple binary` pending.
3. **`windows-materializer.yml` run `50867773970`** (`headSha=0c4426e055c05df080939de9aaf6add161afaaa9`, `status=queued`):
   - Job `157006312332` (`Windows receipt publication`): `queued`.

## Per-Bug Verdicts & Fresh Verification Results

| # | Bug ID | Verdict | Fresh Local Checks (SHA `0c4426e055c0`) | Remaining Blocker |
|---|---|---|---|---|
| 1 | `windows_materialized_consumer_head_inventory_bound_2026-11-08` | `verification_pending` | `check-materialized-consumer-output-bounds-windows.shs --selftest` PASS (2 fixtures, rc=0); full PASS (`OK 4 0`, rc=0) | `blk_w2_canonical_msvc_consumer`: `50768634605` resumed from admitted Stage 3 (no Cargo consumer line); `50833650081` still `in_progress` at Step 10 |
| 2 | `windows_native_checkout_symlinks_materializer_contract_2026_10_12` | `verification_pending` | `materialize-symlinks-windows.shs --selftest` PASS (0 failed, rc=0); `windows_checkout_placeholder_contract_test.shs` PASS (rc=0); `materializer_junction_access_spec.spl` 1/1 PASS (rc=0); `windows_symlink_checkout_guard_spec.spl` 5/5 PASS (rc=0) | `blk_w2_mat_unit_and_stage3`: `50768634605` had `strict_missing=1` and Step 32 `rss-cap-exceeded`; `windows-materializer.yml` `50867773970` still `queued` |
| 3 | `windows_stage_runnable_pe_admission_2026-11-07` | `verification_pending` | `check-stage-binaries-runnable.shs --selftest` PASS (14/14, rc=0); `windows_stage_runnable_pe_repro_spec.spl` 1/1 PASS (rc=0); `stage_binary_platform_format_prevention_spec.spl` 4/4 PASS (rc=0) | `blk_w4_stage_pe_binaries` (`todo:919`): rebuilt tracked Windows GNU/MSVC PE stage binaries absent; local `phase2/simple.exe` (`11d6765a...`) exits `RC=-1073741511` |
| 4 | `phase2_one_thread_mir_admission_frontend_share_2026-12-15` | `verification_pending` | `phase-c-two-pass-mir-tree-budget-test.shs` PASS (rc=0); `phase2_one_thread_mir_admission_repro_spec.spl` 2/2 PASS (rc=0); `phase2_one_thread_mir_admission_prevention_spec.spl` 2/2 PASS (rc=0) | `blk_w1_phase2_mingw_1t`: `50768634605` is MSVC with `SIMPLE_FILE_WORKERS=1 SIMPLE_MIR_SHARDING=0`, not `--mingw BOOTSTRAP_VERIFY_BUILD_THREADS=1` two-pass MIR-sharding |
| 5 | `phase2_windows_one_thread_plan_cannot_run_file_obj_2026-12-16` | `verification_pending` | `tree-rss-policy.shs --selftest` PASS (134/134, rc=0); `windows-verification-file-worker-policy-test.shs` PASS (rc=0); `phase-default-build-mode-file-test.shs` PASS (21/21, rc=0); `windows_phase2_one_thread_file_obj_repro_spec.spl` 2/2 PASS (rc=0); `windows_phase2_one_thread_file_obj_prevention_spec.spl` 2/2 PASS (rc=0) | `blk_w2_phase2_live_row`: `50768634605` proved live `small-host-one-worker` `file -> obj` admission (`unit-dispatch total=4483`), but exited 88 `rss-cap-exceeded` (`9696688 > 9579366 KiB`) before finishing |
| 6 | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | `verification_pending` | `win32_process_observation_v4_reproducer_spec.spl` 2/2 PASS (rc=0); `win32_process_observation_v4_prevention_spec.spl` 3/3 PASS (rc=0); `runtime_process_observation_v4_win32_selfcheck.c` + `runtime_process_owned.c` (clang 18.1.8 MSVC) `PASS: 0 failure(s)` (rc=0) | `blk_win32_pov4_stage2_rebuild`: `50768634605` had zero V4 `BLOCKED` refusal and ran `shard=0/1`, but under `workers=1` and exited 88 `rss-cap-exceeded`; multi-worker warmup pool admission & clean Phase 2 pass pending |
| 7 | `coordinator_per_child_blocking_probe_16ms_round_2026-12-16` | `verification_pending` | `process_poll_exit_v1_spec.spl` 4/4 PASS; `poll_tracked_process_probe_spec.spl` 4/4 PASS; `process_port_probe_spec.spl` 4/4 PASS; `shard_worker_reap_spec.spl` 31/31 PASS; `runtime_async_child_exit_selfcheck.c` (clang 18.1.8 MSVC) PASS (`backend: iocp`, 40/40, 0 dupes; poll `cpu=15625 us wall=1537 ms 75 rounds 3000 probes` vs completion `cpu=0 us wall=1531 ms 37 wakeups`) | `blk_w3_rebuilt_win_child_exit`: `io_reactor_child_exit_spec.spl` FAIL 0/2 on seed `f9e2a738...` (absent `rt_driver_submit_child_exit`); `phase2/simple.exe` (`11d6765a...`) has symbol but exits `RC=-1073741511`; `bin/release/x86_64-pc-windows-msvc/simple.exe` absent |

## C Selfcheck Output Summary

### `runtime_process_observation_v4_win32_selfcheck.c`
- Compiler: `C:/dev/install/clang+llvm-18.1.8-x86_64-pc-windows-msvc/bin/clang.exe -O0 -Wall -Wextra -Isrc/runtime -Isrc/runtime/include`
- Compile exit: `0` (3 CRT deprecation warnings only)
- Output: `PASS: 0 failure(s)` (run exit `0`)

### `runtime_async_child_exit_selfcheck.c`
- Compiler: `C:/dev/install/clang+llvm-18.1.8-x86_64-pc-windows-msvc/bin/clang.exe -std=gnu11 -O1 -Isrc/runtime/platform ... -lws2_32 -lmswsock`
- Compile exit: `0` (1 CRT deprecation warning only)
- Output:
  - `backend: iocp`
  - `scenario exactly-once: 40 children, 40 completions, 0 duplicates`
  - `scenario pre-exited: delivered`
  - `scenario cancel: 0 control completion(s), no exit delivered`
  - `scenario destroy-pending: objects before=72 after=72`
  - `objects: start=73 end=72`
  - `measure: 40 children x 1500 ms | poll path: cpu=15625 us cycles=5178838 wall=1537 ms (1.02% CPU, 75 rounds, 3000 probes) | completion path: cpu=0 us cycles=2197417 wall=1531 ms (0.00% CPU, 37 wakeups) | peak_rss=6144 KiB`
  - `runtime_async_child_exit_selfcheck: PASS` (run exit `0`)
