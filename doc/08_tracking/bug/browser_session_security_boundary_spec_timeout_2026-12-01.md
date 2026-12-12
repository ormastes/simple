# `browser_session_security_boundary_spec.spl` never finishes; two of its cases fail alone

Status: OPEN (2026-12-12 re-probe below). Found while changing the JS step watchdog (PR #13312).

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

## 2026-12-12 re-probe (macOS aarch64, deployed `bin/simple` Nov 15 symlink)

- `bin/simple test <this spec> --filter "do-while"` exits `Error: unknown option: --filter`
  after **6 m 05 s** wall, nearly all of it in `[scv] cold-init scan` (107,283 files,
  51,227 entries) before option parsing. A single-case run is therefore not
  achievable on this host in under the per-spec budget with this binary; the
  scv cold-init cost (before argv validation) is itself a slow path.
- `do { } while ()` parsing now exists (`parser.spl:423`, `_js_parser_do_while_statement`
  at `:861`, `exec_do_while` in `interpreter_exec.spl:378`); the do-while case needs a
  re-run to confirm.
- `advance_time` counting of a timer already run during flush is not yet decided.
