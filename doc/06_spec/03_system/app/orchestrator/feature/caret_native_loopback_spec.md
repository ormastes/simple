# Standalone orchestrator Caret loopback lifecycle

Source [caret_native_loopback_spec.spl](../../../../../../test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl). Status **AUTHORED_NOT_RUN**.

1. Make a fresh runtime path in a private work directory. Choose a unique controller ID and session name for this run. Use a same-host SDN with a local transport server, an explicit current context and that server as the context’s `sharedServer`. The [existing same-host fixture](../../../../../../test/03_system/app/orchestrator/feature/caret_orchestrator_container_agy_acceptance_spec.spl) shows the configuration shape.
2. In a supervised terminal, start the native `simple-orchestrator caret-serve --runtime-dir <runtime> --config <sdn> --controller-id <id> --session <name>`. Keep that terminal available for teardown if the test stops before shutdown.
3. In the test process, set `SIMPLE_CARET_LOOPBACK_BINARY`, `SIMPLE_CARET_LOOPBACK_CONFIG`, `SIMPLE_CARET_LOOPBACK_ROOT` and `SIMPLE_CARET_LOOPBACK_CONTROLLER` to the absolute native executable, absolute same-host SDN, absolute runtime path and expected controller ID.
4. Run the spec. It checks the native client reports the expected controller and a loopback listener before requesting shutdown. It then verifies the stopped receipt, removal of the runtime record and the native client's missing-record refusal.
5. Confirm the supervised server exits zero and retain its terminal log alongside the spec verdict. On failure, stop only the owned fixture and retain its diagnostics. Keep the process exit and SSpec verdict as separate evidence. Retain the sanitized controller, listener and shutdown fields from the test output. The runtime record contains the session token and stays inside the fixture directory.

Missing fixture inputs block the case.
