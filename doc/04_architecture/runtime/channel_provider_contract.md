# Channel Provider Contract

The common lifecycle is finite admission, FIFO drain, explicit close, explicit
free, and stale-handle rejection. Capacity is 1024. Send returns accepted or
rejected; full and closed are ordinary rejection for a live scalar handle.
Close rejects later sends while preserving queued FIFO values. Empty,
closed-and-drained, timeout, invalid, and stale typed-scalar receive all return
the scalar sentinel `0`; callers needing those states distinguished must carry
an outer lifecycle/status envelope. `try_recv` never blocks. Blocking receive
wakes on send, close, or free. Free retires the generation and waits for
admitted native operations before slot reuse.

The C `rt_channel_*_i64` API admits signed values representable by Simple's
tagged integer (`[-2^60, 2^60-1]`). Its legacy `Any` entry admits only classified
inline scalar words. The interpreter typed-scalar adapter accepts only
`Value::Int` within that exact closed interval and uses the same
capacity/send/close/drain/sentinel contract. Both endpoints round-trip
unchanged; `-2^60-1` and `2^60` reject before provider dispatch. Malformed calls
are interpreter errors rather than native memory values. Receive performs no
arithmetic conversion: admitted `Value::Int` is returned unchanged, while a
non-integer or absence maps to the `0` sentinel.

Rust `ChannelProvider` is an in-process object channel, not the scalar ABI. It
shares capacity, FIFO, backpressure, close/drain/free, and nonblocking-empty
semantics, but admits recursively immutable `Value` objects and reports invalid
or stale handles as `CompileError`. Mutable dynamic descendants reject before
admission. No timeout method exists on `ChannelProvider`; watchdog polling in
the interpreter blocking receive is execution control, not a channel outcome.

## Focused evidence (2026-08-12)

`scripts/check/check-runtime-native-channel-lifecycle.shs` produced
`runtime-native-channel-lifecycle: PASS` for the direct C contract probe. The
combined run then stopped compiling the Rust test on a test-only ambiguous
string conversion, before Rust execution. That conversion was corrected, but
the bounded suite was not rerun. C runtime evidence is PASS; interpreter and
Rust object-provider execution remain HOLD.

The scalar-range correction added exact endpoint and adjacent-rejection tests.
Its isolated targeted Cargo run compiled dependencies and reached the
`simple-compiler` final build, then produced no progress for several minutes;
it was interrupted under the repository runaway guard. No scalar-test PASS is
claimed from that run.

## Checked Send Outcomes (Simple 1.0, 2026-12-06)

To prevent service workers from misclassifying temporary backpressure as
permanent channel closure while keeping `rt_channel_send` and `SendError<T>`
backward-compatible:

- `Channel.try_send_status<T>(value) -> ChannelSendStatus` (`Accepted`, `Full`,
  `Closed`, `UnsupportedTransfer`) and `rt_channel_send_checked` (`1=Accepted`,
  `2=Full`, `3=UnsupportedTransfer` where supported, `0=Closed/Invalid`)
  define the checked provider contract. The adapter must invoke the checked
  entrypoint once and map its returned status without a second state query.
  The repair implements that mapping; native and interpreter dispatch
  qualification remains pending. See the [open verification finding](../../08_tracking/bug/checked_channel_provider_status_collapse_2026-12-08.md).
- `bounded_typed_channel<T>(capacity)` creates a finite-capacity typed channel
  whose `Sender<T>.try_send_checked(value) -> Result<(), CheckedSendError<T>>`
  distinguishes `CheckedSendError.Full(value)`, `CheckedSendError.Closed(value)`,
  and `CheckedSendError.UnsupportedTransfer(value)`, returning ownership of the
  unsent value on every rejection.
- Legacy `Sender<T>.send` and `Sender<T>.try_send` return the same
  `Err(SendError.Closed(value))` for Full, Closed and UnsupportedTransfer.
  This compatibility result does not prove the channel is closed.
  Existing exhaustive matches remain valid; workers needing backpressure
  must use the checked method. Raw `Channel.try_send` remains unchanged.
- Full is retryable once capacity becomes available; the caller retains the
  payload until a checked send succeeds. Closed requires a new endpoint;
  UnsupportedTransfer requires a provider-supported value or transport, not
  an unbounded retry of the same rejected value.

### Qualification scenarios

The owning suite is
[`typed_channel_spec.spl`](../../../test/01_unit/lib/nogc_sync_mut/concurrent/typed_channel_spec.spl)
(REQ-STRONGER-TYPES-P4-CHANNEL, REQ-PROD-005, NFR-PROD-003). The capacity-one
acceptance workflow sends A, receives Full with B retained, drains A, resends B, receives
B once, then closes and receives Closed with C retained. The legacy acceptance workflow
checks that Full and Closed share the compatibility error while the full
endpoint is still open. Exercise UnsupportedTransfer separately against a
provider fixture known to reject that representation; a successful transfer
on another provider is not a rejection test. Source wording and scenario
presence do not constitute installed-runtime qualification.
