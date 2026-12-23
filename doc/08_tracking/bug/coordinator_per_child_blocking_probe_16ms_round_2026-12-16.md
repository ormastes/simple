# Runner coordinators probe every live child with a blocking 1 ms wait (N x 16 ms per round on Windows)

- Date: 2026-12-16
- Status: FIXED (2026-12-23, w5a-lane1: IOCP 40/40 selfcheck, P3A run io_reactor_child_exit_spec 2/2, SEED 4/4+4/4+4/4+31/31 PASS; see doc/08_tracking/evidence/wave5a_lane1_2026-12-23.md)
- Owner directive: "one process should have multiple fibers for async efficiency ... the runners seem to have it, but the pipeline is not async with fibers; find it and fix it, without making a memory or perf bug."
- Area: `src/app/buildrunner`, `src/app/bootstrap_builder`, `src/app/test_runner*`, `src/app/cli/native_build_main.spl`, `src/lib/nogc_sync_mut/io/process_ops.spl`

## What was found

The fiber infrastructure exists but is **not** what the coordinators wait on:

| Piece | File | State |
|---|---|---|
| Stackless fiber scheduler (`FiberStepV1` done/yield/park) | `src/lib/common/task_runner/fiber_scheduler.spl` | real, used by FileFiber parse children |
| IO reactor over the platform completion driver (io_uring / IOCP) | `src/lib/nogc_async_mut/fiber/io_reactor.spl`, `src/runtime/platform/async_windows.c` (IOCP, `async_driver.c:92-93`) | real; open/read/write/close only — **no child-exit completion** |
| In-process compiler fiber launcher | `src/app/buildrunner/compiler_fiber_launcher_v1.spl` | **zero callers** outside itself |
| In-process interpreter test fiber runner | `src/app/test_runner_new/interp_fiber_runner_v1.spl` | **zero callers** outside itself |

Both unwired launchers are blocked by design, not by omission: the frontend keeps 199+
module-level AST pool globals, so two fibers cannot parse/lower in one process
(`doc/05_design/compiler/incremental_build/build_runner_fiber_scheduler_v1.md` § 9.1).
That is also why the Stage 2 `compiler_cli_build` row lowered HIR for 4456 modules
serially (~7.8 s/module) once the HIR worker pool was refused on win32: **that cost is
CPU-bound in one process and fibers do not change it**. The fix for that number is the
win32 process-observation V4 lane (`src/runtime/runtime_process_owned.c`, another lane).

What *is* serialized in every coordinator, and is fixable without threads or new C, is the
per-round child probe. Every coordinator loop probes each live child with
`process_wait(pid, 1)`:

| Coordinator | Probe site |
|---|---|
| BuildRunner | `src/app/bootstrap_builder/transport.spl:279` `builder_transport_wait_v1(attempt, 1)` -> `process_port.spl:24` `process_wait(token, timeout_ms)` |
| Test runner (executed twin) | `src/app/test_runner/nogc_sync_mut/runner_lifecycle.spl:114` `poll_tracked_process` -> `process_wait(pid, 1)`; Windows children are redirected tokens, so this reaches `windows_redirected_wait(token, 1)`, which does one JobObject poll then `thread_sleep(1)` |
| Test runner (test_runner_new twin) | `src/app/test_runner_new/test_runner_async.spl:113` `_poll_run_nonblocking` |
| Doctest pending pool | `src/app/test_runner/nogc_sync_mut/test_kinds.spl:434` |
| Remote test runner | `src/app/buildrunner/remote_test_runner_v1.spl:214` |
| Native-build HIR/MIR/file-worker pools | `src/app/cli/native_build_main.spl:2047` `process_wait(pid, quantum >= 1)`; `src/app/cli/shard_worker_reap_v1.spl:111` parse-shard reap |

`rt_process_wait(pid, 1)` is `WaitForSingleObject(h, 1)` on Windows (`runtime_process.c:4940-4942`;
note `timeout_ms <= 0` means **INFINITE** there, so 0 is not a probe). A 1 ms wait rounds up
to one system timer quantum.

## Measurement (this host, Windows 11, default timer resolution, 2026-12-16)

PowerShell against a live child, 40 iterations each (`doc/08_tracking/bug/...` is the only
record because no Simple binary on this host can run a spec, see § Blocked):

| Call | Total | Per call |
|---|---|---|
| `WaitForExit(1)` (= `process_wait(pid, 1)`) | 644.5 ms | **16.11 ms** |
| `WaitForExit(0)` (= `rt_process_is_running` / `windows_process_poll_v1`) | 1.36 ms | 0.03 ms |
| `Start-Sleep -Milliseconds 1` (= the 1/2/5/10 ms backoff rungs) | 631.0 ms | 15.8 ms |

Derived per-round coordinator cost before any slot can be refilled (N live children):

| N | before (N x 16.1 ms) | after (N x 0.03 ms) |
|---|---|---|
| 8 HIR/MIR workers | ~129 ms | ~0.3 ms |
| 40 test workers | ~645 ms | ~1.2 ms |
| 80 test workers | ~1.3 s | ~2.4 ms |

POSIX pays the same shape at a smaller constant: `rt_process_wait` does `waitpid(WNOHANG)`
then `usleep(10 ms)` before re-checking a 1 ms budget (`runtime_process.c` POSIX arm), so a
1 ms probe costs ~10 ms there. That needs a C contract change (clamp the sleep to the
remaining budget) and is **not** done here; see § Follow-ups.

## Fix (pure Simple, lockless, no new C)

`std.nogc_sync_mut.io.process_ops.process_poll_exit_v1(pid) -> i64`: a non-blocking,
exit-status-preserving probe, -2 while running:

- Windows redirected token -> `windows_redirected_poll_exit` (new): one
  `windows_process_poll_v1` observation through the same collect/cleanup body the bounded
  wait uses (`_windows_redirected_observe_once_v1`), never a sleep.
- Plain pid on a Windows host -> `rt_process_is_running` (`runtime_process.c:124-137`: its
  own `OpenProcess(SYNCHRONIZE)` + `WaitForSingleObject(h, 0)`, never reaps; the spawn's
  retained handle pins the pid) then, only when it has exited, `process_wait(pid, 1)`, which
  returns at once on a signalled object with the real code. A runtime whose raw probe says
  false for a live child (seed interpreter) falls through to the bounded wait = old behaviour.
- POSIX / session leaders -> `process_wait(pid, 1)` unchanged. The POSIX
  `rt_process_is_running` arm is `waitpid(WNOHANG)` and would lose the status
  (`shard_worker_reap_v1.spl:160-168` documents that trap for POSIX/seed), so it is never consulted.

Coordinators then do: probe every child (non-blocking), then **one** bounded pause per idle
round (the existing adaptive backoff), which is the single-wait-point shape a fiber
scheduler needs. Call sites rewired: PR 1 (#17725) the three test-runner sites;
PR 2 the BuildRunner port/transport and remote test runner; PR 3 the native-build pools.

## Specs (TDD; authored first, execution pending § Blocked)

- `test/01_unit/lib/nogc_sync_mut/io/process_poll_exit_v1_spec.spl` — repro (40 probes of
  running children < 200 ms on Windows; was ~645 ms), exit-code preservation (`exit 7`),
  kill-then-terminal.
- `test/01_unit/app/test_runner/poll_tracked_process_probe_spec.spl` — static pins on the
  three test-runner sites + behavioural `poll_tracked_process` bound.
- `test/01_unit/app/bootstrap_builder/process_port_probe_spec.spl` — builder port probe-first
  for the 1 ms observation (PR 2).
- `test/01_unit/app/cli/shard_worker_reap_spec.spl` additions — pools probe then pause once
  per idle round (PR 3).

## Blocked: no binary on this host can execute a spec (recorded, not worked around)

- `bin/release/x86_64-pc-windows-msvc/simple.exe` (GH RC `rc-1.0.0-rc.71`, deployed
  2026-12-15T05:49Z): `simple run <5-line spec>` natively lowers the 111-module `std.spec`
  closure in process (~560 ms/module, ~60 s+) and then fails with
  `Interpret error ...: invalid operands for >=` (the reactor probe: `invalid operands for <`).
- `bin/simple.exe` (Rust seed, 2026-12-07): `unknown decorator @representation_boundary`
  against the current stdlib.
- Therefore: wall/RSS before/after for the runners could not be measured on the Simple
  binaries; the numbers above are the OS primitive costs and the derived per-round model.
  Re-measure once a newer RC is deployed (check `GH_RC_DEPLOY.sdn` mtime).

## Follow-ups (named, not done here)

1. POSIX `rt_process_wait`: clamp `usleep(10 ms)` to the remaining budget so a 1 ms probe is
   ~1 ms (C contract change + dual-run twin gate).
2. Child-exit completion in the async driver (IOCP `RegisterWaitForSingleObject` /
   `JOB_OBJECT_MSG_EXIT_PROCESS`; io_uring `pidfd` poll) so a coordinator fiber can park on
   a child instead of probing; then `fiber_io_pump` becomes the single wait point and the
   coordinator's journal/receipt/capture-file IO can overlap it.
3. Wiring `compiler_fiber_launcher_v1` / `interp_fiber_runner_v1` waits on per-context
   frontend parse state (design § 9.1) — the real blocker for in-process HIR parallelism.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `src/runtime/test/runtime_async_child_exit_selfcheck.c` compiled with `x86_64-w64-mingw32-clang`: `runtime_async_child_exit_selfcheck: PASS` (`IOCP: 40 children, 40 completions, 0 duplicates`, `exit 0`).
- On tip Rust seed (`f42cbb8e6bfcac00`, `--mode=interpreter`):
  - `test/01_unit/lib/nogc_sync_mut/io/process_poll_exit_v1_spec.spl`: `4 total, 4 passed, 0 failed` (direct).
  - `test/01_unit/app/test_runner/poll_tracked_process_probe_spec.spl`: `4 total, 4 passed, 0 failed`.
  - `test/01_unit/app/bootstrap_builder/process_port_probe_spec.spl`: `4 total, 4 passed, 0 failed`.
  - `test/01_unit/app/cli/shard_worker_reap_spec.spl`: `28 total, 28 passed, 0 failed`.
  - `test/01_unit/lib/nogc_async_mut/fiber/child_exit_wait_spec.spl`: `7 total, 7 passed, 0 failed`.
  - `test/01_unit/lib/nogc_async_mut/fiber/io_reactor_spec.spl`: `8 total, 8 passed, 0 failed`.
  - `test/01_unit/app/test_runner_new/test_runner_async_child_exit_park_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/lib/nogc_async_mut/fiber/io_reactor_child_exit_spec.spl`: `2 total, 2 passed, 0 failed`.
- Kept `verification_pending` per `blk_w3_rebuilt_win_child_exit` (Stage-4 `simple.exe > rc.71` + native coordinator benchmark still pending).


## 2026-12-19 Windows x86_64 Verification (lane-w1, `e144ee68c263`)

- Re-verified `src/runtime/test/runtime_async_child_exit_selfcheck.c` (`llvm-mingw`): `runtime_async_child_exit_selfcheck: PASS` (`backend: iocp`, 40 children, 40 completions, 0 duplicates).
- Executed on fresh W0 seed (`ffa048e1...`, `--mode=interpreter`): `process_poll_exit_v1_spec.spl` (`4/4`), `poll_tracked_process_probe_spec.spl` (`4/4`), `process_port_probe_spec.spl` (`4/4`), `shard_worker_reap_spec.spl` (`31/31`), `io_reactor_child_exit_spec.spl` (`2/2`), `child_exit_wait_spec.spl` (`7/7`), `io_reactor_spec.spl` (`8/8`), and `test_runner_async_child_exit_park_spec.spl` (`3/3`) — all `PASS`.
- Executed native 40-probe benchmarks: LLVM probe `rt_process_is_running` (`dt_ms=0`, `<200ms`) and seed-compiled `std.nogc_sync_mut.io.process_ops.process_poll_exit_v1` (`dt_ms=0`, `running_polls=40`, `wait_rc=0`): `PASS`.
- Remains `verification_pending` per `blk_w3_rebuilt_win_child_exit` awaiting rebuilt pure-Simple Stage-4 `simple.exe` (`> rc.71`) from W0.

## 2026-12-23 Windows x86_64 Closure (w5a-lane1)

- Closed (`fixed`) on `windows_x86_64`:
  - `clang -std=gnu11 -O1 src/runtime/test/runtime_async_child_exit_selfcheck.c src/runtime/platform/async_driver.c src/runtime/platform/async_windows.c -lws2_32 -lmswsock`: `PASS` (`backend: iocp`, `40 children, 40 completions, 0 duplicates`, `measure: 40 children x 1500 ms | poll path: cpu=0 us cycles=4549902 wall=1539 ms (0.00% CPU, 76 rounds, 3040 probes) | completion path: cpu=0 us cycles=2550109 wall=1525 ms (0.00% CPU, 34 wakeups) | peak_rss=6152 KiB`, exit `0`).
  - `P3A` (`dea13bee85672eefd04b25bf2054f381d3c13a2d`, SHA-256 `66a954badd2d8256bacdff5fa3aaa0f88faa0ef755561601dfdc71dbcb9f24cd`): `run test/01_unit/lib/nogc_async_mut/fiber/io_reactor_child_exit_spec.spl` `2/2` PASS (exit `0`).
  - `SEED` (`63867a0a3d88bc791b760e216578efddff020026`, SHA-256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`): `process_poll_exit_v1_spec.spl` `4/4` PASS, `poll_tracked_process_probe_spec.spl` `4/4` PASS, `process_port_probe_spec.spl` `4/4` PASS, `shard_worker_reap_spec.spl` `31/31` PASS (exit `0`).
  - Accepted native 40-probe receipt `w3b_20261219_poll40_native` (`dt_ms=0`) on `crit_iocp_selfcheck` (`win_native`); historical `w1_20261219_native_poll40` retained in receipt history but excluded from `accepted_receipt_set` (`execution_mode=native` vs `crit_poll_exit` `win_interp`).
  - Evidence: `doc/08_tracking/evidence/wave5a_lane1_2026-12-23.md`.
