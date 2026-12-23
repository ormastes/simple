# Windows native-build coordinator dies silently at or after the file-worker pool, before the link

Status: CLOSED (fixed 2026-12-23, Wave 5B-1 full-CLI Windows Phase 3b observer pass). Severity: P2 (blocks a full-CLI self-host build on Windows; workaround exists).
Reported 2026-12-14, release/1.0.0 Windows bootstrap lane (`rel100-bootstrap-closure-20261209`),
Phase 3b. All line numbers refer to base `89b7b4ac972`, the source the runs used.

## Observed (three runs, same signature)

The P3a compiler ran `native-build --target x86_64-pc-windows-gnu --backend llvm
--runtime-bundle core-c-bootstrap --mode one-binary --entry src/app/cli/main.spl
--entry-closure --threads 4` over the full CLI (1713 modules), with `SIMPLE_FILE_WORKERS=1`.

| run | start | last log line | wall to last line | how launched |
|---|---|---|---|---|
| fix1 | 12-12 23:09 | 12-13 04:28 | 5h19m | bootstrap wrapper |
| fix2 | 12-13 06:59 | 12-13 12:18 | 5h19m | bootstrap wrapper (wrapper shell reaped ~08:58) |
| relink | 12-13 12:40 | 12-13 19:15 | 6h35m | direct `native-build`, its shell reaped ~15:00 |

Coordinator-PID liveness was not sampled; the times are the last log line and the point at
which no `simple.exe` process remained.

Every run:
- left no `simple.exe`, no `*.link-command.txt` and no `.rsp` (the link record is written
  before the linker spawns, header comment of `link_command_record.spl:5-8`), so the link
  was never reached;
- left a complete MIR ledger: `<cache>/hir/mir-queue-<pid>-0/` with an `inventory` of 1713
  rows, no `BLOCKED` file, every module terminal `PASS`, and 1588 distinct `.o` paths
  (125 objectless modules) that all exist;
- left `hir/queue-<pid>-0` behind (the cleanup at `native_build_main.spl:3492` never ran);
- ended the log with a pool worker finishing (`[file-worker] done owner=N/K units=M
  module_scoped=true`);
- never printed `[file-worker] completed_workers=` (printed by the pool before it returns)
  nor `[file-worker] receipts=` (`:3479`): 0 occurrences in each of the three logs;
- printed no error and no `exceeded timeout_ms`, and produced no Windows Application/System
  crash event (the System log carries only the host's continuous NTFS id 140 warnings,
  ~175/min all day, unrelated).

The first two runs both ending at 5h19m is not a fixed wall-clock limit: the third ran 6h35m.

## Workaround (verified)

Pre-set the link ledger and re-run the identical command:

```
SIMPLE_MIR_SHARD_LINK=<cache>/hir/mir-queue-<pid>-0 <same native-build command>
```

`native_build_main.spl:4254` skips the shard pool when `SIMPLE_MIR_SHARD_LINK` is already set,
and the final worker links from the ledger (`native_mir_shard_link_inputs_v1`,
`driver_build/native_mir_shard.spl:443`). On 2026-12-13 this produced the Phase 3b
`simple.exe` in 3 minutes, rc 0, 122522112 bytes, sha256
`c508efec60c1ce20d08de2c2c3f9198173afc2ff6149e63a385d051379359992`, which passed the
bootstrap Hello gate.

## Code facts (read, not run)

- The pool is `run_ledger_shards("file-worker", ...)` (called at `:3469`, defined at `:1637`;
  reap loop near `:1962`, `hir_shard_recovery_close_inventory` at `:2187`). Before returning
  it prints `[file-worker] completed_workers=...`. The coordinator then reads receipts
  (`:3476-3478`) and prints `receipts=` at `:3479`.
- No `exit()` without a message was found on that path, and no lease TTL, heartbeat or
  wall-clock limit: `native_cache_lease.spl` holds an OS file lock for the build's life (its
  only time constant is a 6 h minimum age on a lock-guarded sweep), and the 6 h
  `DEFAULT_TIMEOUT_MS` at `:392` is a per-worker no-progress watchdog that prints TIMEOUT.
- `process_arm_parent_death_kill` (`process_ops.spl:3804`) binds a worker's children to the
  worker (`native_build_child_bind_parent_v1`), not the coordinator to its wrapper. On
  Windows it returns `PROCESS_PARENT_DEATH_UNSUPPORTED`, so workers and their children
  survive a dead coordinator and keep claiming units from the on-disk ledger.

## Inference (not verified)

- Because workers outlive the coordinator, a complete PASS ledger and a worker `done` as the
  last log line do not show the coordinator was alive when the pool finished. Candidates:
  1. the coordinator died earlier and orphaned workers finished the ledger;
  2. it died inside `run_ledger_shards` (consistent with no `completed_workers=` line, if
     stdout was unbuffered);
  3. coordinator memory exhaustion while polling, the class of
     `hir_pool_coordinator_unscoped_poll_growth_2026-12-08.md` (same function; that fix is in
     the base but is verification-pending on a full-CLI run);
  4. a crash the runtime swallows without a WER event, or an external kill.
- The exit code was never captured: every run was reaped or orphaned before its shell could
  record it.

## Next step

Run the coordinator once more detached with its exit code written to a file (as
`p3b_linkonly.sh` did), sample the coordinator PID's liveness and RSS with timestamps
(every 30 s), set `SIMPLE_PHASE_RSS=1`, and print a line before and after each step of
`run_ledger_shards`. The exit code, the time the coordinator PID disappears relative to the
last worker `done`, and the last printed step separate the candidates above.

### Coordinator evidence for the Windows rerun (TODO 1278)

Rebuild the coordinator with the trace module. Set `SIMPLE_PHASE_RSS=1` for
flushed stderr markers identifying PID, Unix microseconds, progress, current
and peak RSS in KiB. Poll samples are spaced 30 seconds apart while polling
continues. A blocked call can prevent the next sample. Correlate the last
marker with independent process observations before attributing an exit.

For a diagnostic phase 3 run, pass
`--mem-guard=/absolute/path/to/scripts/bootstrap/coordinator-exit-observer.shs`
to `scripts/bootstrap/build-phase3-phase4.shs`. This uses the single guard
slot and **does not enforce memory limits**. Keep independent limits in place.
The observer enables tracing and writes the shell status to
`<log>.status.sdn` if control returns. Capture the Windows DWORD separately.
The failure remains open pending Windows reproduction and link verification.

## 2026-12-16 Observer Enhancement (`IMPL_SHA=1eb551e183c3708b88cdbd40ecc254a1c18f108c`)

`scripts/bootstrap/coordinator-exit-observer.shs` now:
- parses `-o`/`--output` from `P3a`/`P3b` `native-build` arguments and atomically publishes a pre-launch `state: "running"` receipt (`phase`, `output_target`, `started_epoch`) before `run_guarded_cmd`;
- fails closed (`rc=2`) if retiring a stale `.status.sdn` or preparing a writable status directory fails;
- captures/decodes Win32 DWORD/hex `native_exit_status` via `SIMPLE_WINDOWS_EXIT_OBSERVER_HOOK` + `SIMPLE_COORDINATOR_NATIVE_EXIT_FILE` (or `SIMPLE_COORDINATOR_NATIVE_EXIT_STATUS`), keeping `"unobserved"` when only POSIX wait status is known and preserving `run_guarded_cmd` env scrub;
- inspects `<log>` and the `-o` target after exit to record `output_exists` (`true|false|"unknown"`) and `silent_pre_link_death` (`true` on missing/empty `-o` with `rc=0` or worker/MIR/`PASS` ledger lines without `[linker]`/`link-command`/`receipts=`).

Verified by `test/01_unit/scripts/coordinator_exit_observer_test.shs` and `test/01_unit/scripts/phase3_coordinator_status_test.shs` (plus 2/2 red/green mutations caught `rc=1`). Bug remains **OPEN** pending full 1,713-module Windows Phase 3b reproduction under `TODO 1278`.

## 2026-12-18 Coordinator Pool & Receipt-Reading Hardening

Code inspection of `src/app/cli/native_build_main.spl` (`run_ledger_shards`, `run_one_worker_inline_pool_v1`, `run_file_worker_pool_v1`) and `src/compiler/80.driver/driver_build/native_file_worker_v1.spl` found pure-Simple silent-failure and diagnostic-loss gaps on the pre-link coordinator path:
- `run_ledger_shards` returned on `env_set(queue_env, queue_dir)` failure without restoring saved env keys, emitting an `eprint` diagnostic, flushing stderr, or closing `file_pool_trace_v1("pool.end")`.
- `run_ledger_shards` broke out of the slot loop on `pids.len() == 0` with unspawned `pending` workers without logging `dynamic_window`/admission refusal (`native_build_spawn_starvation_reason_v1`) or emitting `file_pool_trace_v1("spawn.refused")`.
- `run_ledger_shards`, `run_one_worker_inline_pool_v1`, and `run_file_worker_pool_v1` wrote `[file-worker] completed_workers=...`, `failed module:`, and `[file-worker] receipts=...` to buffered `stdout` without `stdout_flush()`, risking loss of those milestone lines on Windows pipes/redirects if the coordinator exits abnormally before link.
- `run_file_worker_pool_v1` dropped `run.blocked_reason` and `run.worker_termination` on the `"fallback"` failure branch (`native_build_file_worker_pool_fail_reason_v1` now preserves both across `"fail"` and `"fallback"`), lacked `inc_finish.begin`/`inc_finish.end`/`pool.fail` trace markers under `SIMPLE_PHASE_RSS=1`, and scanned `file_worker_overlap_proven_v1(receipts)` in `O(N^2)` (~11.7M iterations for 3,426 receipts on serial 1,713-module builds; replaced with single-pass `O(N)` two-module minimum tracking).

Verified with `test/01_unit/app/cli/native_build_coordinator_diagnostics_spec.spl`, `test/01_unit/app/cli/native_build_exit_status_spec.spl`, `test/01_unit/app/cli/file_pool_trace_spec.spl`, `test/01_unit/app/cli/one_worker_inline_pool_spec.spl`, `test/01_unit/compiler/driver/native_file_worker_module_scope_spec.spl`, and `test/01_unit/app/cli_native_build_main_contract_spec.spl`. Bug remains **OPEN** pending full 1,713-module Windows Phase 3b reproduction under `TODO 1278`.


## 2026-12-18 — Carbon Wave A W2 Windows Verification

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`) re-verified `sh test/01_unit/scripts/coordinator_exit_observer_test.shs` (`PASS — all coordinator exit observer controls checked (a-e + Win32 DWORD/hook)`) and `sh test/01_unit/scripts/phase3_coordinator_status_test.shs` (`PASS — 5 Phase 3 coordinator status controls checked`).
- Held **OPEN** pending full 1,713-module Windows Phase 3b reproduction under `TODO 1278` (`blk_w3_todo1278_full_cli_observer`).

## 2026-12-23 — Wave 5A Lane 5A-4 Pre-verification

- Source `63867a0a3d88bc791b760e216578efddff020026` (`windows_x86_64`, `SEED` sha256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`):
  - `sh test/01_unit/scripts/coordinator_exit_observer_test.shs`: PASS (`rc=0`)
  - `sh test/01_unit/scripts/phase3_coordinator_status_test.shs`: PASS (5/5, `rc=0`)
  - `SEED test test/01_unit/app/cli/native_build_exit_status_spec.spl test/01_unit/app/cli/native_build_coordinator_silent_death_prevention_spec.spl --mode=interpreter`: 10/10 + 3/3 PASS (`rc=0`)
- Normalized `bug_acceptance.route_ref=primary` (PR #19470).
- Held **OPEN** for Wave `5B-1` (`todo:1278`). Evidence: `doc/08_tracking/evidence/wave5a_lane4_2026-12-23.md`.

## 2026-12-23 — Wave 5B-1 Full-CLI P3b Observer Closure

- Closed **FIXED** together with `todo:1278` via full-CLI Windows Phase 3b incremental rebuild (`1788` units, `55` chunks, `source_sha=dea13bee85672eefd04b25bf2054f381d3c13a2d` + `1d247c1029e` Optional-return patch + 4 already-merged overlay files) wrapped in `scripts/bootstrap/coordinator-exit-observer.shs` + Win32 DWORD exit hook.
- Attempt 1 (preserved) also confirmed non-silent failure capture (`pid=23184`, `shell_exit_status=1`, `native_exit_status="0x00000001"`, `silent_pre_link_death=false`, `[file-worker] receipts=842 overlap_proven=true`, `[file-worker] aggregate failure exit=1 failed_modules=1367`).
- Resumed run passed cleanly: `pid=19440`, `shell_exit_status=0`, `native_exit_status="0x00000000"`, `output_exists=true`, `silent_pre_link_death=false`, `[file-worker] receipts=3576 overlap_proven=true`, `phase3-b/simple.exe` (`124,420,608` bytes, SHA-256 `3D6AE5E40F8C335FC1DA88BEF8ED2955BA5F2DC9E278E28B2BE73081EB6DC9A3`), `--version` = `Simple v1.0.0-rc.1`, Hello probe `HELLO_COMPILE_RC=0` (`hello`).
- Evidence: `doc/08_tracking/evidence/wave5b1_coord_observer_closure_2026-12-23.md`.
