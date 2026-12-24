# Test runner: `--mode=jit` and the remote/baremetal modes are dropped when a file goes through the session daemon

**Status:** OPEN (P2)

Found by reading, not run. A file without --native-backend is sent to the session daemon with test_submit_and_wait(path, config, clean, timeout) (test_daemon_seam.spl:129); the request carries no mode, so the daemon runs the spec on its interpreter and the run can end OK. Review 181 (60cb95e7ef9) turns the daemon off for native, smf and compile (resolve_session_daemon_options, test_runner_args.spl). parse_mode_str("jit") is Composite("jit"), and the remote and baremetal modes are Composite too; they are not covered. The daemon is taken with an explicit --session-daemon or --session-share, or for more than one file where the default is on (Linux). Wanted: the same rule for every mode that is not the interpreter, or a request that carries the mode; and a verdict line that names the mode that ran.

## Evidence

Read at 60cb95e7ef9: test_runner_main.spl:1226-1231, test_daemon_seam.spl:129, test_runner_args.spl parse_mode_str and resolve_session_daemon_options. No run.
