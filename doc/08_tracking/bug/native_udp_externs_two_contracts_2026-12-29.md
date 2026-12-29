# `native_udp_*` externs have one contract interpreted and another compiled

Status: open. Severity: medium. Found while running two game peers as separate
processes (`simple run`).

The interpreter answers `native_udp_bind` with a tuple, `native_udp_recv_from`
with a nested array, and so on. The compiled symbols return several registers
and fill buffers the caller passes. A program that declares them the
interpreter's way is not compiled:

```
[engine-demotion] reason=jit-compile-error detail=Cranelift JIT compile: ...
Unsupported feature: Too many return values to fit in registers. (#9510)
```

It then runs interpreted, with only that log line to say so.

Remaining user: `src/lib/nogc_async_mut/io/quic/quic_udp_socket.spl`.
`game_net/udp_transport.spl` moved to `std.nogc_sync_mut.io.udp.UdpSocket`
(`rt_io_udp_*`), whose contract is the same in both lanes; the same move is the
fix for the remaining user.
