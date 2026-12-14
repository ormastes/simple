# CSO-02: Target Placement Independence & Keyboard/Mouse Parity

Unit specification covering `REQ-CSO-02` (`host_picker`, `session_launcher`, and `mouse_router`).

## Scenarios Verified

1. **Creation Target Independence**: Confirms `creation_target_id` defaults to `"local"` and remains unchanged when connecting to a controller or clicking/selecting a session on `worker-b`.
2. **Remote Client Host Distinction**: Verifies `Local · spark01` renders separately from `worker-b · managed` on host B, and selecting `worker-b` marks orchestrated execution required.
3. **Metric Formatting & Placement Guards**: Verifies `"shared"` RAM for `shared_capacity_of`, `"unavailable"` for `-1` metrics, disabled placement on stale/offline/draining/revoked/unsupported hosts, and enabled `[Refresh]` / `[Test connection]` / `[Details]` controls.
4. **Quick Launch, Broadcast Opt-In & Draft Isolation**: Verifies local vs saved-profile remote quick launch gating, opt-in broadcast confirmation guard, and per-(session, generation) composer draft isolation.
5. **Keyboard/Mouse Parity**: Confirms `Ctrl+G` leader chords and `Tab`/`Shift+Tab`/`Up`/`Down`/`Left`/`Right`/`Space`/`Enter`/`Escape` dialog keys emit identical `CaretUiActionV1` commands to mouse clicks.
