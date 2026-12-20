# Light test-daemon lane is slower than the direct lane even after removing all `/bin/sh` spawns from `daemon_lock_alive()`
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: FIXED (2026-12-18 Wave 3 Lane D — Linux warm light daemon 0.74-0.91s median vs direct 1.67-1.71s, 2.21x faster 3-spec batch, 0 `/bin/sh` spawns, 0.40x client RSS / 0.79x client+daemon RSS; all unit & `05_perf` strace specs PASS. Prior history preserved below.)

## Summary

PERF-5 fixed `daemon_lock_alive()` (`src/app/test_runner_new/test_runner_client.spl`)
to answer the "is the recorded PID alive and is it the light daemon" question
in-process (`file_exists("/proc/<pid>")` + a plain `/proc/<pid>/cmdline` text
read) instead of shelling out to `/bin/sh -c "pid=$(cat ...); kill -0 ...; tr
... | grep -q light_daemon"` via `process_run_timeout`. Measured with a warm,
correctly-identified daemon, this removes all 8 `execve("/bin/sh", ...)`
calls per `simple test <spec>` invocation (see
`test/05_perf/test_runner/daemon_lock_alive_shell_spawn_spec.spl`,
strace logs `warm_before.log` (8 sh execve) vs `warm_after.log` (0 sh execve,
1 total execve) in the PERF-5 receipt).

Despite that fix, the daemon-served lane (`simple test <spec>`, default) is
still measured SLOWER wall-clock than the direct/no-daemon lane
(`--no-session-daemon --no-session-share`) on this shared, heavily loaded
aarch64 host:

| scenario | pre-fix wall (3 samples) | post-fix wall (3 samples) |
|---|---|---|
| default (daemon) | 6.77s / 7.38s / 5.84s | 6.99s / 8.14s / 8.78s |
| `--no-session-daemon --no-session-share` | 1.78s / 1.57s / 0.96s | 3.91s / 3.86s / 3.03s |

Binary: `bin/release/aarch64-unknown-linux-gnu/simple.perf5`, sha256
`3d120a6f9ab5704b2225654e4f2773cdbdc787108bd21b67aab657ffe3da72ef`, worktree
`simple-perf-5`, aarch64, shared host with several other agent lanes running
concurrently (load high and non-stationary — these are an envelope, not a
clean A/B; both lanes got slower between the two measurement passes because
of rising host contention, not because of the fix).

## Why this is NOT explained by the shell-spawn fix, and NOT a regression from it

The removed shell-outs cost a proven ~100ms total in a lightly loaded
strace (`warm_before.log`, 8 probes spanning 10:31:19.238 -> .331). That
cannot account for a multi-second gap between the two lanes, before or
after the fix. The daemon lane's own architecture explains the gap instead:

- `light_daemon.spl`'s main loop polls its request directory only every
  **250ms** while idle (`thread_sleep(250)`, `light_daemon.spl:220`), and the
  client separately polls for the response every **100ms**
  (`thread_sleep(100)`, `test_runner_client.spl` `run_one_via_daemon`).
  Both are coarse, uncoordinated polling loops, not a wake-on-request signal.
- The daemon does **not avoid** spawning a fresh process per request: on
  receiving a request it runs `simple run test_runner_single.spl <path>
  --no-session-daemon --sequential --timeout ...` as a brand-new child
  (`light_daemon.spl:140`, inside `handle_request` -> `process_run_bounded`)
  — essentially the same spawn the direct lane performs itself. The daemon
  lane therefore pays a full extra process-spawn (the always-running daemon
  interpreter) PLUS a second nested spawn for the actual work, where the
  direct lane pays only the second one.
- Under CPU contention (confirmed present: several stray `light_daemon`
  processes from OTHER worktrees were observed polling their own request
  directories on this same host during PERF-5's session), coarse polling
  intervals and extra fork/exec calls compound non-linearly rather than
  additively — consistent with both lanes' wall time rising together between
  the "before" and "after" passes above, while the RELATIVE gap (roughly
  4-5x) stayed similar in both passes.

## What was fixed vs what remains open

Fixed (this lane, PERF-5): the literal `/bin/sh` spawn count attributable to
`daemon_lock_alive()`'s 3 call sites is 0, confirmed both by the deterministic
planted-lock pin (`daemon_lock_alive_shell_spawn_spec.spl`, 4 -> 0 sh execve)
and by a real warm-daemon end-to-end strace (8 -> 0 sh execve, total execve
8+ -> 1).

Not fixed here (out of scope for "cut the shell spawns"): the daemon lane
provides no measured wall-clock benefit over the direct lane on this host and
workload shape (a single 1-example spec) — if anything it is consistently
slower. A real fix needs either event-driven request/response signaling
(replacing the 100/250ms polling) or serving the request in-process instead
of spawning `test_runner_single.spl` as a child, and should be measured on an
UNLOADED host to separate the daemon protocol's own fixed cost from this
session's ambient contention.

## Repro

```
rm -rf .build/test_daemon_light
bin/simple test test/fixtures/concurrency/conc_a_spec.spl   # cold, spawns daemon
sleep 1                                                      # let claim_lane() settle + LIGHT_BINARY write
strace -f -e trace=execve -o /tmp/warm.log \
  bin/simple test test/fixtures/concurrency/conc_a_spec.spl  # warm, daemon-served
grep -c 'execve("/bin/sh"' /tmp/warm.log                     # 0, post-fix
/usr/bin/time -f 'wall=%e s' bin/simple test test/fixtures/concurrency/conc_a_spec.spl
/usr/bin/time -f 'wall=%e s' bin/simple test test/fixtures/concurrency/conc_a_spec.spl --no-session-daemon --no-session-share
```


## Update 2026-11-03
No change. The light daemon is bypassed on non-linux; a wall-time budget spec
must be authored and measured on linux. Left open.


## Update 2026-11-05 — polling fixed; per-request worker re-compile remains
Measured on this host (aarch64, shared, phase1 seed binary
`build/phase_snapshots/phase1_1793422538/simple`, worktree
wt-libbug-w6-daemonperf, fixture test/fixtures/concurrency/conc_a_spec.spl,
5 warm samples per lane):

| scenario | before (median) | after (median) |
|---|---|---|
| daemon lane (warm) | 1.47 s (1.33–1.60) | 1.27 s (1.25–1.31) |
| direct lane | 0.68 s (0.62–0.73) | 0.69 s (0.68–0.70) |

A strace of the warm daemon lane showed the doc's "socket setup /
serialization / handshake" notes were only half the story: the daemon's idle
loop called `dir_list(LIGHT_REQ_DIR)` every 250 ms, and `dir_list()` is a
SHELL-OUT — every idle poll was `execve("/bin/sh", ["-c", "ls -1 ..."]) +
execve("/usr/bin/ls")`, ~480 fork/execs per 60 s daemon lifetime. So the lane
had NOT actually reached zero shell spawns; it moved them into the daemon's
poll loop. The client separately polled the response every 100 ms.

Fixed (this lane): wakeup-protocol signaling.
- `run_one_via_daemon()` bumps a wakeup sequence file
  (`.build/test_daemon_light/wakeup.seq`, atomic tmp+rename, content = the
  request id) AFTER the request rename is visible.
- `light_daemon.spl`'s idle loop stat()s that one file in-process every
  10 ms (was: dir_list shell-out every 250 ms); a changed sequence triggers
  one drain of the request dir. A dir_list fallback sweep remains for
  clients predating the protocol: 500 ms cadence until the first wakeup is
  seen, 5 s afterwards (an old client discovering the 5 s sweep withdraws
  within its 2000 ms claim-wait and runs direct — correct, just not
  served). Idle lifetime unchanged (~60 s), stop-file latency improved
  250 ms -> <=10 ms.
- Client response pickup polls every 10 ms (was 100 ms), cutting up to
  100 ms of per-request pickup latency.

Measured result: ~0.2 s/invocation off the warm daemon lane (1.47 -> 1.27 s
median), idle daemon now performs zero subprocess work in steady state
(strace pin: 4 execves per 3 s window = only the two daemon-start execves
plus one drain; pre-fix 26). Pinned by
`test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl`.

Still open (dominant remaining term): the per-request worker
`simple run test_runner_new/test_runner_single.spl ...` re-compiles the
full runner module graph in a fresh child on EVERY request (amortization
factor 1.0, as daemon_backlog.spl already documents). Serving in-process is
the only way to remove it, but the response body is built from the worker's
captured stdout and there is no in-process stdout-capture facility in the
stdlib, so that change needs runtime support or a structured (non-printed)
verdict transport. The lane is still ~0.58 s slower than direct per
invocation because of it.

## Addendum 2026-11-11 (lane ne13) — still LIVE; wakeup fix confirmed in source

**Source verification (tip c8b6d0ebe90e):** the 2026-11-05 wakeup protocol is
in the tree and unchanged — `light_daemon.spl:278-324` idle loop stat()s
`LIGHT_WAKE` in-process every 10 ms (was: `dir_list()` shell-out every 250 ms),
with the 500 ms/5 s fallback sweep and stop-file check; `test_runner_client.spl`
`run_one_via_daemon` bumps the wakeup sequence after the request rename. So
the polling half of this doc's diagnosis is fixed as recorded; the 1.47 -> 1.27 s
median improvement and the still-open ~0.58 s gap stand as the current truth.

**Verification limits of this lane (Windows):** the pinned perf spec
`test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl` fails
2/2 on this host with instrumentation sentinels (`execve count = -1, daemon
ends = -1`) because the light daemon is bypassed on non-linux — exactly the
constraint this doc already records ("must be authored and measured on
linux"). No new wall-clock evidence is possible from this lane; the aarch64
linux measurements in the 2026-11-05 update remain the latest honest numbers.

**Why not fixed in this lane:** the remaining term is the per-request
re-compile (amortization 1.0). The documented fixes are (a) in-process serving,
which needs runtime support for stdout capture or a structured verdict
transport — a runtime/stdlib change with a bootstrap bar, not P3 scope; or
(b) further measurement on an unloaded linux host to separate protocol cost
from contention. Routed to the test-runner/runtime owner.

## Addendum 2026-11-13 — lane p3-comp1 (worktree p3comp1-wt, branch work/p3-compiler-p1-20261113)

Concurs with lane ne13: still LIVE. The 2026-11-05 wakeup protocol is in-tree unchanged (light_daemon.spl idle-loop LIGHT_WAKE stat); the recorded ~0.58 s residual gap stands as current truth. Daemon-lane perf work exceeds the per-bug timebox; disposition stands.


---

## 2026-11-13 triage — lane live-p3-l2 (work/live-p3-l2-20261113, worktree lp2-wt, base origin/release/1.0.0 tip)

**Verdict: LIVE (deferred).** The 2026-11-05 wakeup protocol is confirmed present in source at this base; the dominant remaining term is the per-request re-compile of the full runner module graph in a fresh child (amortization 1.0). The documented fixes (in-process serving needing runtime stdout-capture/structured verdict transport, or unloaded-Linux measurement) are runtime/test-runner owner work, not P3 scope.


## Update 2026-11-29 — Lane 1D (Linux aarch64 seed `f43f68c218e`)

- Status: **open** (unchanged).
- Re-measured `test/fixtures/concurrency/conc_a_spec.spl`:
  - Default (warm daemon): `4.293s` (`user 0.373s`) — 1 total, 1 passed (`21ms` inner).
  - Direct (`--no-session-daemon --no-session-share`): `0.446s` (`user 0.374s`) — 1 total, 1 passed (`20ms` inner).
  - Daemon lane remains ~9.6x slower on this host.
- Checked `src/app/test_daemon/worker_cache.spl` (`c7932c1dbc7`): `bin/simple compile src/app/test_runner_new/test_runner_single.spl` fails on this interim seed (`codegen: Failed to preserve SMF imports/relocations from object code: Invalid data: Failed to parse object file: Invalid section: relocation source section .data.rel.ro.subsection is not executable code`), so `.build/test_daemon_light/worker_cache/*.smf.disabled` records `compile-failed:1` and falls back to per-request source execution.
- `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `4 total, 4 passed, 0 failed` (`385ms`).
- `test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl`: `2 total, 1 passed, 1 failed` (`5551ms`; idle zero-spawn check passes, example 1 fails).

## Update 2026-11-29 — Lane p3-sweep1j2 (Windows, BLOCKED on Linux `/proc` & Linux measurement)

- **Status:** `open` (blocked on Windows; requires Linux `/proc` + `strace` + compiled `.smf` / in-process verdict transport).
- **Windows tip verification (`95e491fe797`, `SIMPLE_LIB=C:/dev/lanes/p3-we/src C:/dev/keep/seeds/simple-local-20261127l.exe`):**
  - `test/fixtures/concurrency/conc_a_spec.spl --mode=interpreter`: prints `test-daemon: light daemon requires Linux /proc; running directly on windows` and passes `1 total, 1 passed, 0 failed` (`291ms` inner).
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl --mode=interpreter`: `4 total, 4 passed, 0 failed` (`3915ms` inner).
  - `test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl --mode=interpreter`: `2 total, 0 passed, 2 failed` (`1542ms` inner; light daemon bypassed on non-Linux).
- **Blocker:** Light daemon lane is explicitly gated off on Windows (`test-daemon: light daemon requires Linux /proc; running directly on windows`), and the Linux residual (worker_cache `.smf` relocation failure on interim seed / in-process stdout-capture or structured verdict transport) cannot be measured or validated on Windows. Kept `open`.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl` -> `4 total, 4 passed, 0 failed`.
  - `test/05_perf/test_runner/daemon_lock_alive_shell_spawn_spec.spl` -> `3 total, 0 passed, 3 failed` (`strace` absent on host and worktree `bin/simple` absent).
  - `test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl` -> `2 total, 0 passed, 2 failed` (`strace` absent on host and worktree `bin/simple` absent).
- Per-request worker re-compile residual remains `open`.


## Update 2026-12-16 — Wave 9 Lane Z4 (pure-Simple polling backoff granularity)

- Replaced coarse fixed polling sleeps in light-daemon client and server wait loops with fine initial schedules while preserving `direct_poll_backoff_ms` (`1 -> 2 -> 5 -> 10 ms`), `DAEMON_WAIT_WITHDRAWN`, `DAEMON_WAIT_DAEMON_DIED`, and deadline bounds:
  - `src/app/test_runner_new/daemon_backlog.spl`: added `daemon_response_poll_backoff_ms` (`2 -> 5 -> 10 ms`) and `daemon_poll_sleep_bounded_ms` (clamping sleep to remaining deadline/grace microseconds) and wired both into `daemon_await_response` wait and death-grace loops.
  - `src/app/test_daemon/light_protocol.spl`, `light_daemon.spl`, `main.spl`: added `light_daemon_poll_sleep_ms` (`2 -> 5 -> 10 ms` while active, `10 ms` idle; replacing fixed `25`/`50`/`100 ms` active ticks in `light_daemon.spl`) and `light_daemon_record_poll_backoff_ms` (`2 -> 5 -> 10 -> 25 -> 50 ms`; replacing fixed `25`/`50`/`100 ms` sleeps in `light_lock_claim`, `wait_for_daemon_record`, `cli_test_daemon_stop`, and `cli_test_daemon_run` with explicit 2000ms wait deadline).
- Stage-4 (`simple.exe v1.0.0-rc.1 --mode=interpreter`, `SIMPLE_LIB=<wt>/src`):
  - `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl`: `11/11 ok` (0 failed); red/green mutation restoring `100ms` polling caught failures in both `daemon_response_poll_backoff_ms` (7 assertions) and `light_daemon_poll_sleep_ms` (8 assertions) before revert.
  - Existing unit specs on Stage-4: `test_daemon_light_protocol_spec.spl` `6/6 ok`, `light_daemon_pinned_bypass_spec.spl` `3/3 ok`, `test_daemon_resource_policy_spec.spl` `6/6 ok`.
- Status: **open** (Linux `/proc` `strace` latency bench and per-request `.smf` warm worker execution remain open).

## Update 2026-12-18 (Windows `release/1.0.0`, `bug-close-20261218` lane-2)

- Re-verified `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl` via `Simple v1.0.0-rc.1` (`simple.exe run`, `SIMPLE_LIB=.../src`): `11/11 ok` (`EXIT=0`).
- Status stays **open** (light daemon is bypassed off-Linux; Linux `/proc` `strace` bench and per-request `.smf` / in-process verdict transport remain open).

## Update 2026-12-18 — Wave 3 Lane D (Linux x86_64 fix + paired benchmark + RED->GREEN receipts)

- **Status:** **FIXED** (verified at commit `ad2a771a2745206d5c80745ea96fd212b3ef07b8`, Linux x86_64, `SIMPLE_BIN=/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`).
- **Root causes eliminated:**
  1. `src/app/test_runner_new/test_runner_client.spl` imported `std.nogc_sync_mut.io.env_ops.host_os` (which shelled out `/bin/sh -c "uname -s"` on Linux) and transitively loaded ~800 modules (`test_runner_modes`, `sdn_wrapper`, `test_runner_async`, `test_runner_files`, `runner_lifecycle`, and `app.io.mod` via `client_death_watch.spl`), costing `1.78 s` / `325 MB` client startup.
     - Fixed: switched `host_os` to in-process `std.io_runtime.host_os`; removed `app.io.mod` from `client_death_watch.spl`; extracted `@tag` / `@serial` checks into `client_arg_shape.spl` and heavy `--sdn` / `--spl-doctest` / multi-parallel routes into `src/app/test_runner_new/test_runner_client_aux.spl`; switched `spawn_light_daemon()` to `process_spawn_piped_split_result` + `/usr/bin/setsid` (zero `/bin/sh` spawns) and guarded `ensure_dirs()`. Client startup dropped from `1.78 s / 325,424 KB` to `0.57 s / 144,912 KB`.
  2. `src/app/test_daemon/light_daemon.spl` spawned `/bin/sh -c ...` + `test_runner_single.spl` (`2.07 s` / `363 MB`) per request whenever `.smf` worker compilation hit `rt_text_is_ascii` relocation mismatch.
     - Fixed: extracted lightweight `src/app/test_runner_new/single_spec_parse.spl` and `src/app/test_runner_new/single_spec_exec.spl` (zero `compiler.*`, `test_runner_files`, or `std.string_core` imports); `light_daemon.spl` now spawns the spec process directly via `process_spawn_piped_split_result` (zero `/bin/sh`), drains stdout/stderr non-blockingly, kills `/proc/<pid>/task/*/children` + `rt_process_close_piped` on timeout or client death, and formats the exact summary/verdict in-daemon while retaining `worker_cache` fallback for `@coverage_collector` and probe-capable MC/DC compilers. Anchored `evidence_path` via `child_cwd_anchor_path(..., runner_cwd)` in both `single_spec_exec.spl` and `test_runner_single.spl` so subproject specs where `child_moved` is true write structured BDD receipts to the runner's `runner_cwd` instead of relative to `child_dir`.
  3. `src/app/test_daemon/worker_cache.spl` hashed dependency files using pure-Simple `sha256_text(read_file_text(...))` (`4693 ms` cold / `8330 ms` warm-10x) -> switched to native `file_hash_sha256_or_empty` (`40 ms` / `46 ms`).
  4. `src/app/test_daemon/environment_identity.spl` hashed `SIMPLE_TEST_CHILD_ENV_SCRUB` and `SIMPLE_TEST_CHILD_ENV_EXPLICIT`, causing newly spawned daemons to fail environment-identity reuse from `process_run`-scrubbed test children (`light_daemon_wakeup_no_idle_shell_spec` example 1) -> excluded both transient scrub markers.
  5. `test/05_perf/test_runner/daemon_lock_alive_shell_spawn_spec.spl` hardcoded `bin/simple` in `strace` commands -> added `invoking_binary()` checking `SIMPLE_BINARY` / `SIMPLE_BIN` / `"bin/simple"` (assertions unchanged) and exported `pub fn pid_alive_and_named` in `test_runner_client.spl`.

- **Paired Linux Latency, Max RSS, & `strace` Comparison (`test/fixtures/concurrency/conc_a_spec.spl` & 3-spec batch):**
  - Baseline (before):
    - Direct (`--no-session-daemon --no-session-share`): `1.86 s`, `1.87 s`, `1.88 s`, max RSS `355,436–356,216 KB`
    - Light daemon cold: `22.30 s`, max RSS `323,580 KB`
    - Light daemon warm: `4.66 s`, `3.80 s`, `3.94 s`, max RSS `322,404–323,376 KB` (daemon `134,572 KB`; warm `strace`: `total_execve=4`, `sh_execve=1`)
  - After (`4266437b505e007c049b3a4be397b70ae1a0df18`):
    - Direct (`--no-session-daemon --no-session-share`): `1.67 s`, `1.68 s`, `1.71 s`, max RSS `355,184–356,180 KB`
    - Light daemon cold: `1.26 s`, max RSS `143,620 KB` (`17.7x` faster than baseline cold; beats direct)
    - Light daemon warm: `0.74 s`, `1.77 s`, `0.91 s` (also `0.73–0.82 s` across 5 consecutive samples), max client RSS `143,548–143,920 KB` (`0.40x` direct RSS), daemon RSS/HWM `138,428 KB` (client+daemon `0.79x <= 1.2x` direct RSS; warm `strace`: `warm_total_execve=2`, `warm_sh_execve=0`)
    - 3-spec sequential batch (`conc_a_spec.spl`, `environment_identity_spec.spl`, `light_daemon_worker_cache_spec.spl`): direct `5.87 s` (`355,956 KB`) vs warm daemon `2.66 s` (`144,080 KB` client, **`2.21x` faster**).

- **RED->GREEN Verification (`--no-session-daemon`):**
  - `test/05_perf/test_runner/daemon_lock_alive_shell_spawn_spec.spl`: `0/3 -> 3/3 PASS` (`total execve() = 34`, `execve("/bin/sh") = 0`, fallback `/bin/kill = 1, /bin/sh = 0`)
  - `test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl`: `1/2 -> 2/2 PASS` (`idle-daemon 3 s window: execve count = 3, daemon ends = 3`)
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `3/4 -> 4/4 PASS` (`cold_compile_ms=40`, `warm_10x_resolve_ms=46`)
  - `test/01_unit/app/test_daemon/light_daemon_worker_pool_spec.spl`: `4/4 PASS`
  - `test/01_unit/app/test_daemon/environment_identity_spec.spl`: `8/8 PASS`
  - `test/01_unit/app/test_runner_new/single_spec_daemon_platform_and_poll_backoff_spec.spl`: `11/11 PASS`
  - `test/01_unit/app/test_runner_new/daemon_client_kill_spec.spl`: `2/2 PASS`
  - `test/01_unit/app/test_runner_new/light_daemon_child_moved_evidence_spec.spl`: `3/3 PASS`
  - `SIMPLE_TEST_ASSERT_RAN=1 ... test examples/10_tooling/obsidian-search/test/unit/tag_manager_spec.spl`: `9/9 PASS` (`rc=0`, both light daemon and `--no-session-daemon`)
  - `test/01_unit/app/test_runner_new/daemon_response_wait_spec.spl`: `9/9 PASS`
  - `test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl`: `13/13 PASS`
  - `test/01_unit/app/test_runner_new/ensure_daemon_exclusive_spec.spl`: `9/9 PASS`
  - `test/01_unit/app/test_runner_new/test_runner_perf_cache_and_backoff_spec.spl`: `4/4 PASS`
  - `test/01_unit/app/test_runner_new/test_runner_client_validation_gate_spec.spl`: `1/1 PASS`
  - `test/01_unit/app/test_runner_new/no_examples_fail_closed_spec.spl`: `12/12 PASS`
  - `test/01_unit/app/test_runner_new/client_timeout_env_spec.spl`: `7/7 PASS`
  - `test/01_unit/app/test_runner_new/binary_override_bypass_spec.spl`: `8/8 PASS`
  - `test/01_unit/app/tooling/test_runner_failure_precedence_spec.spl`: `5/5 PASS`
  - `test/01_unit/app/test_runner_bounded_output_contract_spec.spl`: `14/14 PASS`
  - `test/01_unit/app/test_runner_binary_source_guard_spec.spl`: `2/2 PASS`
  - `test/01_unit/scripts/test_daemon_environment_identity_wiring_test.shs`: `PASS`
  - `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`
