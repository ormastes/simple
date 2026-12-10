# Native POSIX Channel.try_recv returns a non-nil empty value

- Status: open; reproduced using an actual native executable.
- Source: `5a26e097c2739e37cb4cea96308041a5cb465a57`.
- Producer: admitted attempt-4 compiler SHA-256
  `5113610940bf2fc94e281a7a19d63059b4997d86a552476ca5795861e82d4e20`.
- Fixture: `test/fixtures/runtime/channel_checked_provider_native_probe.spl`.
- Build exit 0, executable SHA-256
  `0628b8abf7dc69265f56128b102521db9590651ad84c7001f6bec33a8669dffe`.
- Run exit 7, actual output: `FAIL: provider empty receive did not yield nil`.
- Build / run log SHA-256:
  `ce3ed7df32d546792efa30e92c14baa9f0c362e25e7def7d017eca5adac9f0e7` /
  `61625431299eb4941d38045f12de85ddd79c9d0c3462e6e81414f460f1577681`.

The same capacity-one opened native provider admitted 101, rejected 202 as
Full, rejected the compatibility send 303, drained 101, admitted the original
202 retry and received the second payload as 202. The next receive (open,
empty, no other sender) failed the documented nil comparison. Closed status
was not reached. The first, combined assertion failure at source
`73a2aef9e583` was narrowed without dropping any assertion.

`src/runtime/runtime_native.c::rt_channel_try_recv` initializes the raw result
to integer zero, then replaces it with the stored word on a successful dequeue.
The same raw zero value is a permitted actual payload (existing C selfcheck).
`src/lib/nogc_sync_mut/concurrent/channel.spl` declares that ABI as generic
`T?` and documents nil on empty, without a separate presence observation.
The Rust provider instead uses its RuntimeValue::NIL convention.
A native raw integer sentinel is therefore not sufficient evidence of a
language optional value. The typed channel's receive path also depends on that
optional contract; its original generic constructor currently fails earlier
during MIR lowering, so the typed behavior has not executed.

**Owner:** runtime provider and SFFI/channel owners. Preserve the existing
legacy raw C ABI while adding or adopting a coherent atomic presence-and-value
contract across supported providers; preserve legitimate zero and nil-valued
payloads where the type permits them. Do not use an independent queue-length
check before dequeue (racy), change zero to another ambiguous payload sentinel,
or collapse Empty and Disconnected in the typed API. Verify open-empty,
closed-empty, buffered post-close drain, zero, nil-capable payloads, retry and
concurrent receivers on the actual provider; separately re-run the typed
constructor and CheckedSendError conformance.
