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

## Native host acceptance procedure

Compile the standalone `test/fixtures/devhub/headless_gui/main.spl` with the
admitted compiler. Run with a free unprivileged port and both orderings of
`--headless` and `--port`. Observe actual HTTP status and dashboard content
on 127.0.0.1, reject a conflicting bind and an invalid port, terminate the
server, and verify the port can be reused. Repeat against the installed
`bin/devhub --gui --headless` command and verify stopping the wrapper PID
releases the real listener. No native run is represented by the wrapper test.
The remaining A3 acceptance requires two users and two projects with
authenticated remote transport and shared CLI/web authorization.

## Executed native listener acceptance

Source revision `5f20cab43bf8da8a9a2e2496691e7e5a72d207af`. Admitted
attempt-4 compiler SHA-256
`5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`.
Native entry-closure build (core-c-bootstrap, two workers, source app/lib)
exit 0, probe SHA-256
`cd938964d32661882abdba07cf567e34e4cfac62bb96a087bc79c3c8a60ecf7f`.
Build log SHA-256
`da95eb87c21d80e03b0e4438de92fd82747fcb8365af71b54ca7c0624d09e13d`.

An independent host Python HTTP client (acceptance harness, not a runtime or
shipped dependency) selected an available loopback port, launched the native
fixture as a child, and issued GET requests to that real listener. It checked
the exact status JSON, actual dashboard title and command, unknown route,
conflicting bind, process TERM, port reuse and both option orderings.
Four invalid-port invocations returned 2. The harness exited 0. Its logged
evidence follows; the server and independent client were real processes.
The standalone fixture exercises `run_devhub_gui`, not the installed
full CLI/wrapper composition.

- Client log SHA-256: `c6224471fa6c79238819f5c7725d441f05a8321d1db1ba258ebfa416e92b63d7`.
- Server log SHA-256: `efeda96242f4947abcd828976406a88a67d7ff48e6483a94bc4299686d3e99b7`.

```text
PASS actual_status=200 pid=3803906 args=['--headless', '--port', '41743'] body_sha256=97d5579e258989ee48571efe4439aff701efa364d6dfa2a22b340059e56d8638
PASS actual_dashboard=200 bytes=32879 sha256=992cd735856c10e1c8ee34591f2498767a9075b658b24ab887fb463cec1e3e75
PASS unknown_route=404
PASS conflicting_bind=1
PASS TERM_exit=-15
PASS port_released=41743
PASS actual_status=200 pid=3803908 args=['--port', '41743', '--headless'] body_sha256=97d5579e258989ee48571efe4439aff701efa364d6dfa2a22b340059e56d8638
PASS actual_dashboard=200 bytes=32879 sha256=992cd735856c10e1c8ee34591f2498767a9075b658b24ab887fb463cec1e3e75
PASS unknown_route=404
PASS conflicting_bind=1
PASS TERM_exit=-15
PASS port_released=41743
PASS invalid_port=['--headless', '--port'] exit=2
PASS invalid_port=['--port', '80', '--headless'] exit=2
PASS invalid_port=['--headless', '--port=9000x'] exit=2
PASS invalid_port=['--headless', '--port=9223372036854775808'] exit=2
PASS native loopback headless listener, restart and invalid-port acceptance
```
