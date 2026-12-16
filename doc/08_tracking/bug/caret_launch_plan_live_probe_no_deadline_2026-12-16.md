# launch-plan's pre-placement live probe has no overall deadline

- **Id:** caret_launch_plan_live_probe_no_deadline_2026-12-16
- **Severity:** P3
- **Status:** SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f108486939fa36b9cd8a6eaa3a1e8f96b2996dc3/doc/08_tracking/bug/db/caret_launch_plan_live_probe_no_deadline_2026-12-16.sdn)
- **Found by:** lane R1 Fable review, 2026-12-16

## Symptom

`launch-plan` naming a stale or lease-expired second worker probes it
synchronously (`caret_session_service_v1.spl:681` ->
`_orch_caret_live_probe_worker_v1` -> `caret_worker_rpc_call_v1`,
`caret_worker_dispatch_v1.spl:985-988`: 10 s connect, then 10 s per read and
write). The serve loop is single-threaded, so a hung worker blocks every other
request, and the cs client (`caret_session_protocol_v1.spl:174-177`, 10 s read)
reports a client timeout instead of `worker-stale`.

## Fix direction

A probe deadline below the client read timeout, or an asynchronous probe.
Not reproduced live (the live spec's worker answers promptly).

## Fix log

- 2026-12-16 lane T4 (legacy copy on release/1.0.0; shard left as migrated):
  `_orch_caret_live_probe_worker_v1` now calls the new
  `caret_worker_rpc_call_within_v1` with one 3000 ms budget
  (`ORCH_CARET_LIVE_PROBE_BUDGET_MS_V1`) shared by connect, write and every
  frame-line read (read timeout shrunk to the time remaining, clock re-checked
  per line). A timed-out probe is not live; reservations survive. Red->green in
  CSO-05 "bounds the pre-placement live probe of a worker that accepts and
  never answers": 8/9 (probe took ~10 s) -> 9/9. Other RPC callers keep their
  10 s per-operation timeouts.
