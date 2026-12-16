# Feature request: opt-in drain of registered workers on /orchestrator stop

- **Id:** caret_orchestrator_stop_no_drain_opt_in_2026-12-16
- **Severity:** P3 (feature)
- **Status:** SUPERSEDED (migrated to https://github.com/ormastes/simple-caret-suite/blob/f108486939fa36b9cd8a6eaa3a1e8f96b2996dc3/doc/08_tracking/bug/db/caret_orchestrator_stop_no_drain_opt_in_2026-12-16.sdn)
- **Found by:** lane R1, 2026-12-16, second worker process (loopback only) live run

## Observed

`/orchestrator stop` (`shutdown`, `caret_session_service_v1.spl:1306`) stops
only the controller. A registered worker process and its agents keep running
until whoever started the worker stops it (live: SIGTERM to the worker ran its
pane cleanup and reaped the agent).

Ruling R-a (Fable, 2026-12-16): this is the correct default; the controller
does not own workers it did not start.

## Request

An explicit opt-in (flag or verb) that drains registered workers and stops
them on controller stop, with a defined shutdown order.
