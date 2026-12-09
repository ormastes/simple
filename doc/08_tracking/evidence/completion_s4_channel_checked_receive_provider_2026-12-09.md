# S4/C3 atomic checked receive provider contract

The native Channel diagnostic reproduced an open-empty receive as a non-nil language value. The existing C provider uses raw integer zero for both empty and a legitimate queued zero word. The legacy scalar C ABI must remain compatible; guessing presence from that word or checking queue length separately is insufficient.

The transitional POSIX C owner now exposes `rt_channel_try_recv_checked(id, out)` and `rt_channel_recv_checked(id, out)`. A single channel-lock decision returns status 1 (Present, writes the exact raw payload word), 2 (OpenEmpty, nonblocking only), or 0 (Closed/invalid, no output change). Unsupported build provider returns 3 without writing. A null output pointer is rejected before dequeue. Closing preserves buffered FIFO receive. The legacy scalar methods delegate to the same owner and intentionally retain their zero-sentinel behavior. This consolidates the two existing C dequeue implementations; the C3 replacement work must preserve the checked status/out contract and eventual pure-Simple provider semantics.

This is a C-provider interface change only. The Simple language adapter must still adopt an atomic status/out representation with correct generic payload ABI, explicitly preserve legitimate zero and nullable payloads, and qualify interpreter/native/other providers before claiming the library contract fixed. No SDK or SSpec execution is claimed. The existing native C selfcheck adds explicit status/out controls alongside the legacy checked-send and serial cases.

## Actual POSIX C selfcheck

- Source `d70241577c907ad2517f07826fdcddd5539b0ab7` (native runtime and selfcheck bytes identical in rebased tree `0553cff6186`, release base `73a834f165b13b6e0640a8b4980af4db70898839`).
- Producer Ubuntu clang 23.1.6 (`++20261116013916+5b10d2d74929-1~exp1~20261116133927.96`), Linux host. Command `sh scripts/check/check-serial-baud-and-channel-checked.shs`; compiles actual native provider and harness, links and executes the result. Exit 0. Run log SHA-256 `40f84e90ef41381897fd0b1e1851fcb91a10e45eaacf3a4d06bb8551d4603f2f`.
- Actual checks: open empty/no output change; queued raw zero present; null output pointer no dequeue; FIFO drain after close; blocking closed/empty and invalid handle leave output unchanged; two bounded open-empty POSIX waiters did not return early, then send-zero and close woke them with exact status/output. The blocking cases carry a 30-second process watchdog covering even synchronous send/close stalls. Legacy checked-send, zero-payload and serial fail-closed checks retained.
- Output `channel_checked_receive_status_out=verified`, `serial_fail_closed_pty=verified`, `rt_serial_baud_and_channel_checked_selfcheck: PASS`.

This is actual C execution on Linux, not the Simple typed channel, language optional/nil representation, unsupported-provider runtime execution, macOS or installed SDK qualification.
