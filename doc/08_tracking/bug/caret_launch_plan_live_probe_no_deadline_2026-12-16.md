# launch-plan's pre-placement live probe has no overall deadline

- **Id:** caret_launch_plan_live_probe_no_deadline_2026-12-16
- **Severity:** P3
- **Status:** open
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
