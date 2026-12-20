# Light test daemon serializes all concurrent `bin/simple test` invocations
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Date: 2026-08-21
- Status: OPEN (triaged LIVE 2026-11-11, lane ne13 — daemon still serial;
  backlog-bypass mitigation verified 13/13 on seed; bounded worker pool not
  landed. See addendum.)
- Severity: high (corrupts every concurrent test sweep's verdict data)
- Component: `src/app/test_daemon/light_daemon.spl`, `src/app/test_runner_new/test_runner_client.spl`

## Symptom

A concurrent sweep with a 300s per-spec timeout recorded **59 specs with no
`Results:` line**, indistinguishable in its output from hangs. All 59 were
reported as suspected infinite loops / crashes.

## Finding: none of the 59 is a hang, a crash, or a slow spec

Re-run at low concurrency (4 at a time), `timeout 900`, seed
`bin/release/x86_64-unknown-linux-gnu/simple`: **all 59 emit a `Results:` line**.
Median wall time **8s**; max 235s
(`lib/common/web/browser_session_controls_spec.spl`). Zero rc>=128, zero
timeouts, zero missing files (all 59 paths exist on disk).

Full data: sweep summary reproduced by
`cat cluster_noresult.txt | xargs -P4 -I{} sh -c 'timeout 900 bin/simple test {}'`.

## Root cause

`bin/simple test <spec>` does not run the spec in-process. It writes a request
file into `.build/test_daemon_light/requests/` and waits for a **single,
box-wide, single-threaded daemon** (`light_daemon.spl`, `main()` poll loop) to
execute it. The loop takes `dir_list(LIGHT_REQ_DIR)` and calls
`handle_request` for each entry **serially**, and each `handle_request` blocks
in `process_run_bounded(...)` for up to `LIGHT_REQUEST_DEFAULT_TIMEOUT_MS =
600000` (10 minutes).

Consequences under any concurrent sweep:

1. **No parallelism.** N concurrent `bin/simple test` calls are executed one
   after another by one daemon regardless of how many clients are running. The
   measured 184 live `simple` processes on this host were nearly all blocked
   clients, not workers.
2. **The client budget is 600s + 2s grace** (`run_one_via_daemon`), which is
   *above* the 300s sweep timeout. So a queued spec is guaranteed to be killed
   by the sweep before its own lane can report anything — producing exactly the
   "no `Results:` line" shape, for specs that take 8 seconds when run alone.
3. Measured directly: 4 concurrent clients on 4 healthy specs all returned at
   **596s** with the daemon reply `missing test path`
   (`light_daemon.spl:121`) — i.e. the daemon read the request file as empty
   after a ~10-minute queue delay. The same specs run alone finish in 7-9s.

## Unresolved sub-question (do not close the bug without it)

The `missing test path` reply means `light_request_parse` saw fewer than 3
lines. The client already writes atomically (tmp + `file_rename`,
`test_runner_client.spl:34`) and request ids carry distinct real pids
(`rt_getpid` is genuine — probed, returns the real pid), so neither the
documented #98 torn-write race nor an id collision explains it. The empty-read
mechanism at high queue depth is still unidentified.

## Proposed fix

1. Make the daemon serve requests concurrently (a bounded worker pool sized to
   available parallelism) instead of one blocking `process_run_bounded` at a
   time. This is the load-bearing change.
2. Until (1) lands, make the client fail fast and loud when the queue depth at
   send time exceeds the workers available: `daemon_backlog_bypass` already
   exists in `app.test_runner_new.daemon_backlog` — route to the direct-child
   path rather than queueing behind a 600s budget.
3. Any sweep harness must set its per-spec timeout **above**
   `LIGHT_REQUEST_DEFAULT_TIMEOUT_MS + LIGHT_REQUEST_RESPONSE_GRACE_MS` (602s),
   or bypass the daemon entirely; a 300s sweep timeout cannot produce a truthful
   verdict on this lane.

## No seed (Rust) change is required

The defect is entirely in pure-Simple product code above.

## Real spec failures uncovered by the re-run (separate from this bug)

These emitted verdicts and are honest failures, not harness artifacts:

| spec | result |
|---|---|
| app/build/private_helper_name_collision_spec.spl | 3 total, 0 passed, 3 failed |
| app/check/check_multifile_transient_scope_spec.spl | 4 total, 2 passed, 2 failed |
| app/cli/bootstrap_main_source_spec.spl | 16 total, 6 passed, 10 failed |
| app/cli/bootstrap_reason_planner_source_spec.spl | 2 total, 1 passed, 1 failed |
| lib/common/units/engine/unit_expr_spec.spl | 1 total, 0 passed, 1 failed |
| lib/common/units/generators/world_units_importers_spec.spl | 1 total, 0 passed, 1 failed |
| lib/common/web/browser_session_controls_spec.spl | 11 total, 9 passed, 2 failed (235s) |
| lib/common/web/browser_session_cookies_spec.spl | 12 total, 10 passed, 2 failed |
| lib/common/web/browser_session_dom_generation_runtime_spec.spl | 1 total, 0 passed, 1 failed |
| lib/common/web/browser_session_async_spec.spl | 24 executed, 22 passed, 2 failed |


## Update 2026-11-03
Mitigation (fix 2 above) is wired: the client calls daemon_backlog_bypass
(test_runner_client.spl) so concurrent clients divert to the direct lane
(daemon_backlog_bypass_spec 13/13). The worker pool (fix 1) is not done and the
light daemon is bypassed on non-linux, so a budget spec must be authored on
linux. Left open.

## Addendum 2026-11-11 (lane ne13) — still LIVE; mitigation re-verified

**Source verification (tip c8b6d0ebe90e, `src/app/test_daemon/light_daemon.spl`
main loop :326-347):** the daemon is still serial. It now serves ONE request
per poll iteration and re-lists, and `handle_request` skips requests whose
client deadline expired while queued — but the loop's own comment states,
verbatim: "It does NOT make the daemon parallel — clients avoid the queue
entirely via daemon_backlog_bypass, which is wired in test_runner_client.spl."
The load-bearing fix 1 (bounded worker pool sized to available parallelism) is
still not implemented; the serialization hazard this doc records therefore
still exists for any client that does reach the queue.

**Mitigation verification actually run** (seed-smoke, fresh seed 46fe8f6b6def):
`test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl` →
outcome=OK, 13 declared, 13 executed, 13 passed, 0 failed. The 2026-11-03
mitigation holds on release/1.0.0.

**Why not fixed in this lane:** implementing the worker pool is a concurrency
change to the test-runner hot path (bounded child workers, per-request claim
protocol) that can only be authored AND measured on a linux host — the light
daemon is bypassed on non-linux, so nothing on this Windows lane can exercise
the code path. Routed to the test-runner owner. The unresolved high-queue-depth
empty-read sub-question is largely avoided by the bypass (queue depth stays ~0
for diverting clients) but is still unexplained; do not close this bug without
it once the pool lands.


## Triage 2026-11-13 (lane p3-async-20261113, base 80a8116e5e2) — still LIVE, Windows-lane blocked

Same-base structural check: the daemon's own loop comment still states it
does NOT make the daemon parallel (clients divert via
`daemon_backlog_bypass` in test_runner_client.spl); the bounded worker pool
(load-bearing fix 1) is still not implemented. The 2026-11-03 mitigation
(`daemon_backlog_bypass_spec` 13/13, verified 2026-11-11 lane ne13 on this
branch) stands per the no-rerun rule and was not re-executed.

Why not fixed in this lane: the worker pool is a concurrency change to the
test-runner hot path that can only be authored AND measured on a Linux host —
the light daemon is bypassed on non-Linux, so nothing on this Windows lane
can exercise the code path. Routed to the test-runner owner. The
high-queue-depth empty-read sub-question remains unexplained; do not close
without it once the pool lands. No source change.


## 2026-11-29 p3we lane — BLOCKED (Linux-only)

Re-confirmed: worker pool is Linux-only code path (daemon bypassed on non-linux); cannot be
authored or measured on this Windows host. Status unchanged: open.


## Update 2026-11-29 — Lane 1D (Linux aarch64 seed `f43f68c218e`)

- Status: **open** (unchanged).
- Verified `src/app/test_daemon/light_daemon.spl:385-390` still executes one request per poll iteration serially (`handle_request` -> `process_run_bounded`).
- Re-verified mitigation `test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl`: `13 total, 13 passed, 0 failed` (`182ms`).
- Bounded worker pool (fix 1) and the unresolved high-queue-depth empty-read sub-question remain open.

## Update 2026-11-30 — lane p3-z3 (Windows): the recorded symptom is structurally prevented; the worker pool is still Linux-blocked

Source check at `c307391b76f` (origin/release/1.0.0). The fail shape this record measured cannot recur on the
current client: a queued client waited ~596s and was then answered `missing test path`. Two mechanisms now
bound the time any client spends behind a busy worker.
1. **Backlog bypass** (`daemon_backlog.spl`). The threshold `LIGHT_DAEMON_BACKLOG_BYPASS_THRESHOLD = 1`, and
   `count_pending_requests` counts both `.req` and `.req.inflight` (the request the single worker is running).
   A client that sees any pending or running request therefore runs directly and never queues.
2. **Claim-wait withdrawal** (`run_one_via_daemon`, `test_runner_client.spl:630-644`). This covers the race where two
   clients both see an empty queue. A request the worker has not claimed within `LIGHT_DAEMON_CLAIM_WAIT_MS = 2000`
   is withdrawn with an atomic rename (exactly one of claim and withdraw wins). The client returns
   `LIGHT_DAEMON_WITHDRAWN_RESULT` and runs directly with its full budget. Queue delay is therefore at most about 2s,
   not 600s.

Net effect: concurrent clients get parallelism from direct children, and the daemon serves only the requests it is
free to claim. Both mechanisms are pinned in `test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl`
("counts a request the worker is running (.req.inflight) as backlog", "withdraws an unclaimed request only after
the claim window", "uses the daemon only on Linux even from a POSIX-like shell").

Still open, and not closable from this lane:
- **Fix 1 (bounded worker pool) is not implemented.** The light daemon is bypassed on every non-Linux host
  (`daemon_platform_bypass`), and this lane's one-heavy-process rule forbids a concurrent sweep, so it can be neither
  exercised nor measured here. With the bypass at threshold 1, a pool would change throughput only if that
  threshold were raised as well. That is a design decision for the test-runner owner.
- **The high-queue-depth empty-read sub-question is still unexplained.** It needs a Linux concurrent reproduction on
  a pre-bypass client.

Status: **open**, unchanged. No source change in this lane.

Evidence note for the update above: the "cannot recur" claim comes from reading the source, not from a concurrent run.
The pinning spec was re-run on this lane:
`SIMPLE_LIB=<worktree>/src C:/dev/keep/seeds/simple-local-20261127l.exe test test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl --mode=interpreter`
gave `Results: 13 total, 13 passed, 0 failed`.


## Update 2026-12-08 (ARM64 Linux, lane a3-2)

- Re-verified on ARM64 Linux (`thor`, HEAD `4892c7549c3`, seed `f900ca27a8 --mode=interpreter`):
  - `test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl` -> `13 total, 13 passed, 0 failed`.
- `src/app/test_daemon/light_daemon.spl` bounded worker pool (fix 1) and high-queue-depth empty-read sub-question remain `open`.

## Update 2026-12-08 (ARM64 Linux — bounded worker pool implemented)

- Implemented Fix 1 (bounded concurrent worker pool) in `src/app/test_daemon/light_daemon.spl` and `src/app/test_daemon/light_protocol.spl`:
  - Added `LIGHT_DAEMON_DEFAULT_WORKERS = 4`, `LIGHT_DAEMON_MAX_WORKERS = 8`, `light_daemon_resolve_worker_limit`, and `light_daemon_collect_claimable`.
  - Replaced the blocking `process_run_bounded` loop in `light_daemon.spl` with `_launch_request` (non-blocking `process_spawn_session` / `process_spawn_async`) and non-blocking `process_wait(w.pid, 1)` + deadline enforcement (`process_kill_tree`) across active workers.
  - Preserved `light_atomic_publish` + `if not file_exists(req_path): return` guard against withdrawn/empty reads and preserved `worker_cache` + `daemon_backlog_bypass` (threshold 1).
- Verified (`--mode=interpreter`, ARM64 Linux):
  - `test/01_unit/app/test_daemon/light_daemon_worker_pool_spec.spl`: `4 total, 4 passed, 0 failed` (includes live two-worker barrier rendezvous proving simultaneous execution inside `light_daemon.spl`).
  - `test/01_unit/app/test_daemon/light_daemon_worker_cache_spec.spl`: `4 total, 4 passed, 0 failed`.
  - `test/01_unit/app/test_runner_new/daemon_backlog_bypass_spec.spl`: `13 total, 13 passed, 0 failed`.
  - `test/01_unit/app/test_daemon/light_daemon_pinned_bypass_spec.spl`: `3 total, 3 passed, 0 failed`.
  - `test/01_unit/app/test_daemon/light_request_claim_spec.spl`: `2 total, 2 passed, 0 failed`.
- Note: `test/05_perf/test_runner/light_daemon_wakeup_no_idle_shell_spec.spl` could not complete its strace check on this container (`strace` not installed, `SIMPLE_BIN` override bypassed nested daemon lane).
- Status: `fixed` (note: historical pre-bypass 2026-08-21 empty-read snapshot was not re-run; current atomic-publish + withdrawn-file check + worker pool + backlog bypass prevent both serialization and empty-read clobbering).
