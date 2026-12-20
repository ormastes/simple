# CSO-10: Resilience, Link Partition, Restart Recovery & Zero Input Replay

Integration resilience specification covering `REQ-CSO-10` (`caret_pane_mux_v1` and `remote_pane_writer_v1`).

## Scenarios Verified

1. **Service Restart Generation Bump & Reconciliation**: Verifies `pane_mux_restart_recover_v1` clears stale writer leases, preserves `last_snapshot`, sets `recovery_required = true`, increments `generation`, rejects stale-generation input, and requires snapshot resync + fresh writer lease before re-enabling client input.
2. **Bounded Output Ring Gap & Snapshot Resync**: Pushes 80 output frames and an oversized `> 262,144` byte burst while a fast viewer drains cleanly and a slow viewer caps at `64` frames with `gap_detected = true`, then recovers via full `Snapshot` frame at `latest_seq` with current `(pty_cols, pty_rows)`.
3. **Link Partition Immediate Read-Only & Zero Input Replay**: Confirms `remote_client_on_link_loss_v1` transitions immediately to `DegradedReadOnly`, clears `pending_raw_carry`, preserves `last_frame` + `last_frame_at_ms`, renders `"READ-ONLY · link lost Ns ago"`, drops raw bytes during partition, follows bounded backoff (`250..8000 ms`), and refuses writer grant until `display_synced == true`.
4. **Expired Writer Lease Handoff, Epoch Fencing & Deduplication**: Verifies non-expired leases reject unauthorized steals, expired leases allow handoff with monotonic `epoch`, stale epochs fail closed on input and resize, `force_approved_transfer` fences prior owners, duplicate `input_seq` returns `"duplicate-ignored"`, and `detach` preserves session PTY state and `last_snapshot`.
