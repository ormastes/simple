# A3 DevHub supervised local dashboard slice

Base: `699ae3a3669`. Adds a foreground headless choice to the existing
loopback-only read-only dashboard; no remote listener, credentialed route,
SSO, project grant, service discovery or authenticated team API is admitted.
The existing CLI remains the writer for its operations.

The POSIX wrapper now executes the selected admitted runtime directly for
the effective headless GUI option. It streams diagnostics and preserves the
supervisor PID. Missing/malformed port operands are rejected before bind.

## Executed wrapper check

Producer: host POSIX shell. Command:
`sh test/00_unit/scripts/devhub_windows_launch_modes_test.shs`.
Exit 0, PASS. The test creates a temporary synthetic runtime/provenance fixture,
records the runtime PID, proves it equals the wrapper PID, sends TERM to that
PID, and observes the fixture's intentional exit 42. Ordinary quiet and
argument forwarding, failure propagation, unsupported mode and stale
provenance rejection also pass. This is wrapper behavior only; the fixture is
not a qualified compiler or DevHub server. The Windows checks remain static.

## Native host acceptance (pending)

Compile the standalone `test/fixtures/devhub/headless_gui/main.spl` with the
admitted compiler. Run with a free unprivileged port and both orderings of
`--headless` and `--port`. Observe actual HTTP status and dashboard content
on 127.0.0.1, reject a conflicting bind and an invalid port, terminate the
server, and verify the port can be reused. Repeat against the installed
`bin/devhub --gui --headless` command and verify stopping the wrapper PID
releases the real listener. No native run is represented by the wrapper test.
The remaining A3 acceptance requires two users and two projects with
authenticated remote transport and shared CLI/web authorization.
