# `browser_session_security_boundary_spec.spl` never finishes; two of its cases fail alone

Status: OPEN. Found while changing the JS step watchdog (PR #13312).

## Symptom

`simple test test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl` (45 cases) is stopped by the runner at its 900 s budget with no case reported:
`SPEC FILE VERDICT ... executed=1 passed=0 failed=1 timeout=1 reason=daemon-no-response budget_ms=900000`.
The child ran at 95 % CPU and 1.3 GB RSS for the whole time.

## Measurements

- **Binary:** seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`.
- **Tree:** `release/1.0.0` at `16ac9bee262`, before any watchdog change. Wall time 15 m 04 s.

Two cases were copied into a temporary spec file and run alone (20 to 29 s). Both fail on that base:

| case | failing assertion | cause |
|---|---|---|
| bounds hostile do-while script execution | `iterations` is `0.0`, expected greater than 0 | `do { } while ()` is not parsed (`js_engine_do_while_not_parsed_2026-12-01.md`) |
| shares one execution budget across nested script loops | `session.advance_time(0)` returns 0, expected 1 | the timer does run (`timerRan` reads 1 afterwards) but is not counted |

## Not known

Which of the 45 cases takes the time. No case was profiled individually beyond the two above.

## Next step

Run the cases one at a time from a temporary copy inside `test/` (a spec file outside the repository tree reports `executed=0`), find the slow ones, and decide whether `advance_time` should count a timer that already ran during the script's flush.
