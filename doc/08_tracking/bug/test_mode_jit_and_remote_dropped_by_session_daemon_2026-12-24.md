# Test runner: `--mode=jit` and the remote/baremetal modes are dropped when a file goes through the session daemon

**Status:** CLOSED (P2) — fixed on `release/1.0.0` (2026-12-25)

Found by reading, not run. A file without --native-backend is sent to the session daemon with test_submit_and_wait(path, config, clean, timeout) (test_daemon_seam.spl:129); the request carries no mode, so the daemon runs the spec on its interpreter and the run can end OK. Review 181 (60cb95e7ef9) turns the daemon off for native, smf and compile (resolve_session_daemon_options, test_runner_args.spl). parse_mode_str("jit") is Composite("jit"), and the remote and baremetal modes are Composite too; they are not covered. The daemon is taken with an explicit --session-daemon or --session-share, or for more than one file where the default is on (Linux). Wanted: the same rule for every mode that is not the interpreter, or a request that carries the mode; and a verdict line that names the mode that ran.

## Resolution

- `resolve_session_daemon_options` in both `src/app/test_runner/nogc_sync_mut/test_runner_args.spl` and `src/app/test_runner_new/test_runner_args.spl` now disables `session_daemon` and `session_share` for every non-interpreter `TestExecutionMode` (including `Composite("jit")`, baremetal, remote, and container modes) whenever `native_backend == ""`, overriding explicit `--session-daemon` / `--session-share` flags just like compiled modes.
- `run_tests_via_daemon` in `src/app/test_runner_new/test_runner_main.spl` routes non-interpreter modes without `native_backend` directly to `run_single_test` (which prints `[route] mode=<mode>`) instead of `test_submit_and_wait`, and `run_single_test` refuses `--safe-mode` combined with any non-interpreter mode.
- Verified with `test/01_unit/app/test_runner_new/session_daemon_jit_remote_mode_repro_spec.spl` (2/2 PASS), `test/01_unit/app/test_runner_new/session_daemon_non_interpreter_mode_prevention_spec.spl` (3/3 PASS), and existing `test_runner_new` specs (131/131 PASS).

## Evidence

Read at 60cb95e7ef9: test_runner_main.spl:1226-1231, test_daemon_seam.spl:129, test_runner_args.spl parse_mode_str and resolve_session_daemon_options. No run.
