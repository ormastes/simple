# auto_place never probes: a stale second worker process is skipped

- **Id:** caret_auto_place_skips_stale_second_worker_2026-12-16
- **Severity:** P3
- **Status:** SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f108486939fa36b9cd8a6eaa3a1e8f96b2996dc3/doc/08_tracking/bug/db/caret_auto_place_skips_stale_second_worker_2026-12-16.sdn)
- **Found by:** lane R1, 2026-12-16

## Symptom

A second worker process (loopback only) has no heartbeat push; only the
controller's live probe refreshes it. `launch-plan` probes a plan that names
its `workerId`, but an `autoPlace` plan walks the candidates in
`caret_registry_prepare_launch_v1` (`caret_worker_dispatch_v1.spl:649`) with
no probe, so a live worker that was not probed in the last 60 s is
`worker-stale` and skipped.

## Fix direction

A background probe loop, or a deadline-bounded probe of candidates (see
`caret_launch_plan_live_probe_no_deadline_2026-12-16`). Design, not a local fix.
