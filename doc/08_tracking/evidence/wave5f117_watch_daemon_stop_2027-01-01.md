# Wave 5F-117 Evidence: Watch Daemon Stop State Reporting Fix

- **Bug ID:** `watch_daemon_stop_reports_wrong_state_2026-12-31`
- **Severity:** P2
- **Date:** 2027-01-01
- **Fix Commit (`source_sha`):** `6b22cb078e71f6ebcf071ce7e164da77e6b12e56`
- **Signed Stage-2 Artifact (`S2_V4`):** `sha256:970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`
- **Seed Binary (`simple`):** `sha256:ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`
- **Host Environment:** `linux-x86_64`

## Root Cause

1. **Case (1) — Clock step-back and false status 0 on ignored stop:**
   In `src/app/watch/watcher_daemon.spl`, `WatcherDaemon.handle_daemon_request` validated stop requests (`kind == -1`) solely by wall-clock comparison (`req.timestamp >= self.started_at`), and unconditionally returned `daemon_response_new(req.id, 0)` even when the request was ignored. Simultaneously, `watcher_daemon_stop` checked only `resp.request_id != ""` without checking `resp.status`. When the system clock stepped backward after daemon start (or `started_at` was shifted ahead), a genuine stop request was ignored by the daemon while still returning status 0, causing `simple watch stop` to report `[watch-daemon] stopped` while the daemon kept running.

2. **Case (2) — Late answer misreported as withdrawn and race against request deletion:**
   In `watcher_daemon_stop`, on timeout the client unconditionally deleted the `.req` file and ran a single unguarded 0 ms response check (`daemon_poll_result(..., 0)`). If the daemon had already entered `DaemonRunner.run_poll_cycle` (reading `.req` into memory) or published `.resp` just after the last poll check, the client reported `request withdrawn` while the daemon either stopped after publishing the late answer or failed request acknowledgement (`DAEMON_ACKNOWLEDGEMENT_BLOCKED`) because the client deleted `.req` out from under it.

## Root-Cause Fix

- **`src/app/watch/watcher_stop_protocol.spl`** (compiler-free protocol module):
  - Binds each stop request to the active daemon's cryptographically unique `owned_generation_v1` nonce read via bounded no-follow I/O (`file_read_regular_no_follow_bounded`) from the daemon lock file (`target_generation`), and appends a random 8-byte hex nonce to `req.id` so clock step-back cannot collide with an older `.resp` file.
  - Validates targeted stop requests strictly against `daemon_generation` (independent of wall-clock `started_at`), preserving legacy untargeted compatibility (`timestamp >= started_at`) while returning non-zero `WATCHER_STOP_STATUS_REJECTED_STALE` (`1`, `stop_state = "rejected_stale"`) whenever a stop request is rejected.
  - Classifies responses strictly on `resp.status == 0` (`WATCHER_STOP_STATUS_ACCEPTED`), returning structured `WatcherStopOutcome` (`Stopped`, `NotRunning`, `Rejected`, `Withdrawn`, `Pending`), and deletes consumed `.resp` files so no stale response files remain.
  - Coordinates daemon request dispatch and client withdrawal through an `O_CLOEXEC` kernel `flock` guard (`{lock_path}.stop`) so the client waits for or detects any in-flight poll cycle, collects answers published right after the last poll check as `Stopped`, never deletes `.req` out from under an active daemon batch, and reports `Pending` rather than falsely claiming `Withdrawn` if the guard remains busy.
- **`src/app/watch/watcher_daemon.spl`**:
  - Guards `self.runner.run_poll_cycle(...)` + `self.shutdown()` with `watcher_stop_guard_acquire` / `watcher_stop_guard_release`.
  - Delegates `kind == -1` handling to `watcher_stop_handle_request` using `self.runner.lock_receipt.record` generation.
  - Delegates `watcher_daemon_stop` and `watcher_daemon_stop_outcome` to `watcher_stop_request_daemon`.
- **`src/app/watch/daemon_main.spl`**:
  - Matches all five `WatcherStopOutcome` states (`Stopped`, `NotRunning`, `Rejected`, `Withdrawn`, `Pending`) with truthful exit codes and messages.

## Verification

All commands ran sequentially inside `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0`.

### Signed Stage-2 `S2_V4` (`linux-x86_64`, native LLVM / run)
- `test/01_unit/app/watch/watch_daemon_stop_repro_spec.spl`: **5/5 PASS** (native LLVM compile + execute)
- `test/01_unit/app/watch/watch_daemon_stop_prevention_spec.spl`: **7/7 PASS** (native LLVM compile + execute)
- `test/01_unit/app/watch/watch_dependency_normalization_spec.spl`: **4/4 PASS**
- `test/01_unit/app/watch/watch_numeric_guard_spec.spl`: **1/1 PASS**
- `test/01_unit/app/watch/watcher_exclude_spec.spl`: **8/8 PASS**

### Bootstrap Seed (`simple`, `linux-x86_64`)
- `test/01_unit/app/watch/watch_daemon_stop_repro_spec.spl`: **5/5 PASS**
- `test/01_unit/app/watch/watch_daemon_stop_prevention_spec.spl`: **7/7 PASS**
- `test/01_unit/app/watch/watch_dependency_normalization_spec.spl`: **4/4 PASS**
- `test/01_unit/app/watch/watch_numeric_guard_spec.spl`: **1/1 PASS**
- `test/01_unit/app/watch/watcher_exclude_spec.spl`: **8/8 PASS**
- `test/01_unit/compiler/watcher/smf_manifest_spec.spl`: **16/16 PASS**
- `test/01_unit/compiler/watcher/watcher_client_spec.spl`: **11/11 PASS**
- `test/01_unit/compiler/watcher/watcher_daemon_spec.spl`: **9/9 PASS**
- `test/01_unit/compiler/watcher/watcher_lock_spec.spl`: **11/11 PASS**
- `test/01_unit/compiler/watcher/watcher_protocol_spec.spl`: **8/8 PASS**
- `test/01_unit/compiler/watcher/watcher_types_spec.spl`: **7/7 PASS**
- `simple check src/app/watch/watcher_stop_protocol.spl`: **PASS** (0 errors)
- `simple check src/app/watch/daemon_main.spl`: **PASS** (0 errors)
