# Caret Suite desktop SSH gateway acceptance

Source [caret_desktop_ssh_gateway_spec.spl](../../../../../../test/03_system/app/orchestrator/feature/caret_desktop_ssh_gateway_spec.spl). Status **AUTHORED_NOT_RUN** on Windows and macOS.

Run the spec with the native self-hosted test CLI on each desktop platform. Supply the operator-owned SSH fixture documented in the [desktop verification plan](../../../../../03_plan/sys_test/orchestrator_caret_windows_macos.md). The SSH profile must pin the gateway's host key and authorize only the test principal.

1. Load the selected server, context, SSH profile and request on the native client.
2. Read the protected, canonical `inspect` request for a retained controller intent.
3. Call Caret Suite's production remote action. Poll for the reply and close the exchange.
4. Verify the reply correlates to the original controller and request UID and carries no execution authority.

Missing inputs or a different client OS produce a blocked example. Unreadable requests, failed cleanup, transport failures and mismatched replies fail the example.
