# Native `thread_spawn_with_args` Corrupts Class Pointer (`self`) in `SimpleHttpServer.serve_loop`

- **Date:** 2026-12-07
- **Branch:** `release/1.0.0` (`6ec55f39263`)
- **Affected Component:** `src/lib/nogc_sync_mut/concurrent/thread.spl` (`thread_spawn_with_args`) / `src/lib/nogc_sync_mut/http_server/server.spl` (`SimpleHttpServer.serve_loop`)

## Symptom

When `SimpleHttpServer.start_plaintext` runs in a native-compiled ELF binary (`scv-gateway`), accepting the first TCP connection immediately crashes the server with `SIGSEGV` (exit 139):

```text
[simple-runtime] Fatal: SIGSEGV at address 0xbfb3ec0dcdc (si_code=1: address not mapped — wild/null pointer)
Backtrace:
/home/yoon/.local/bin/scv-gateway(+0x18929e) [0x5fd9d6d0b29e]
/usr/lib/x86_64-linux-gnu/libc.so.6(+0x45cb0) [0x73398d045cb0]
/home/yoon/.local/bin/scv-gateway(+0xfe27d) [0x5fd9d6c8027d]
```

A second instance (`scv-gateway-publish`) crashed identically at `+0xfe27d` with fault address `0xbd5ae68c1d6`.

## Disassembly / Root Cause

`0xfe27d` resolves to `lib.nogc_sync_mut.http_server.server.SimpleHttpServer.handle_connection_owned_v1`:

```asm
00000000000fe240 <lib.nogc_sync_mut.http_server.server.SimpleHttpServer.handle_connection_owned_v1>:
   fe252: mov    %rdi,%rax              ; self (SimpleHttpServer)
   fe26a: mov    %eax,%edx
   fe26c: and    $0x7,%edx
   fe276: sub    $0x1,%edx              ; tag check (tag == 1 -> pointer)
   fe279: cmove  %rcx,%rax
   fe27d: mov    0x20(%rax),%rax        ; load self.policy -> SIGSEGV!
```

`SimpleHttpServer.serve_loop` (`src/lib/nogc_sync_mut/http_server/server.spl:251`) invokes:

```simple
val handler = thread_spawn_with_args(stream, self, \conn_stream, server:
    val srv: SimpleHttpServer = server
    SimpleHttpServer.handle_connection_admitted(srv, conn_stream)
)
```

Passing the `SimpleHttpServer` class reference across `rt_thread_spawn_isolated_with_args` delivers a shifted/corrupted `RuntimeValue` (`0xbfb3ec0dcdc` / `0xbd5ae68c1d6`, i.e., shifted left / untagged asymmetrically) as `server` to the spawned worker closure, so `self.policy` dereferences an unmapped address.

## Reproduction

1. Build native `src/app/scv/gateway_main.spl` (`scv-gateway`).
2. Start `scv-gateway gateway serve --config <read.sdn> --development-loopback --reason "repro"`.
3. Send any TCP/HTTP connection to `127.0.0.1:<port>`.
4. Observe immediate `SIGSEGV` at `SimpleHttpServer.handle_connection_owned_v1+0x3d` (`0xfe27d`).

## Mitigation

Added opt-in `SimpleHttpServer.with_inline_accept()` in `src/lib/nogc_sync_mut/http_server/server.spl` and enabled it in `scv_gateway_serve_with_mode_v1` and `scv_gateway_publish_serve_v2` so SCV gateways handle connections synchronously on the accept loop without spawning `thread_spawn_with_args`. The underlying `rt_thread_spawn_isolated_with_args` class-argument marshaling bug remains open for a dedicated runtime/compiler fix.
