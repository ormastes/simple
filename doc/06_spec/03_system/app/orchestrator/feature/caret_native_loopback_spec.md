# Standalone orchestrator Caret loopback lifecycle

Source [caret_native_loopback_spec.spl](../../../../../../test/03_system/app/orchestrator/feature/caret_native_loopback_spec.spl). Status **AUTHORED_NOT_RUN**.

Set `SIMPLE_CARET_LOOPBACK_BINARY`, `SIMPLE_CARET_LOOPBACK_CONFIG` and `SIMPLE_CARET_LOOPBACK_ROOT` to the absolute native orchestrator executable, a same-host server SDN and a private work directory.

1. Start `caret-serve` in a fresh runtime directory and wait for its runtime record.
2. Run `caret-client status` and `caret-client shutdown` against that server.
3. Check the native client reports the expected controller and the loopback listener, the server exits cleanly, and the runtime record is removed.
4. Run `caret-client status` again and check that it reports the server as stopped through its missing-record error.

The test owns the server process for the duration of the case. Missing fixture inputs block the case.
