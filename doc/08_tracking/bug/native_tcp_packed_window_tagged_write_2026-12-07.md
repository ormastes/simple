# Bug: Native `TcpStream.write` / `tcp_packed_window` transmits 64-bit tagged slots instead of raw bytes

- **Date:** 2026-12-07
- **Severity:** P1 (breaks native TCP clients using `TcpStream.write`, including `bounded_http_post_v1` / `scv-gateway`)
- **Status:** FIXED (`rt_io_pack_byte_array` in `src/runtime/runtime_native.c` unpacks `flags == 0` tagged-int slots for `rt_io_tcp_write`, `rt_io_socket_send_nosigpipe`, `rt_io_udp_send_to`, and `rt_io_udp_send`; verified via `check-tcp-write-nosigpipe.shs` + `tcp_packed_window_byte_write_spec.spl` + `udp_tagged_byte_array_send_spec.spl`)

## Symptom

A native `scv-gateway` binary calling `bounded_http_post_v1` / `bounded_http_post_with_request_limit_v1` fails on plaintext TCP loopback with `read_failed` or `publish_client_transport_failed`.
Capturing the bytes received on a local listening socket showed 8 bytes per character as 64-bit tagged Simple integer slots (`0x0280` = `80 << 3` for `'P'`, `0x0278` = `79 << 3` for `'O'`, etc.) instead of ASCII HTTP text (`POST ...`).

## Root Cause

1. `tcp_packed_window` in `src/lib/nogc_sync_mut/io/tcp.spl` constructs:
   ```simple
   var result: [u8] = []
   ...
   result.push(byte)
   ```
   In native C compilation, dynamic `[u8]` push builds a standard word-backed `RtCoreArray` (`ca->flags == 0`) containing 8-byte tagged integer slots.
2. `TcpStream.write` passes that array to `sosix_tcp_write` -> `rt_io_tcp_write` (`src/runtime/runtime_native.c:24349-24353`):
   ```c
   int64_t rt_io_tcp_write(int64_t fd, int64_t data_val) {
       RtCoreArray* ca = rt_core_array_ptr((SplArray*)(uintptr_t)data_val);
       if (!ca || !ca->data || ca->len <= 0) return 0;
       return (int64_t)rt_io_tcp_send_no_sigpipe((int)fd, ca->data, (size_t)ca->len);
   }
   ```
   Unlike `rt_io_socket_send_nosigpipe` (`src/runtime/runtime_native.c:24359-24391`), which checks `ca->flags == 0` vs `RT_CORE_ARRAY_FLAG_BYTES` and packs `slots[i]` before `send()`, `rt_io_tcp_write` forwards `ca->data` raw without checking `ca->flags` or unpacking tagged slots.

## Workaround

Added `TcpStream.write_text_partial(s: text) -> Result<i64, IoError>` in `src/lib/nogc_sync_mut/io/tcp.spl` using `sosix_tcp_write_text` (`rt_io_tcp_write_text`), which reads `RtCoreString->data` directly and returns exact bytes sent, and switched `bounded_tcp_write_v1` in `src/lib/nogc_sync_mut/http_client/bounded_transport_v1.spl` to use `stream.write_text_partial(data)`.

## Follow-up Fix Needed

Update `rt_io_tcp_write` (and audit `rt_io_udp_send*`) in `src/runtime/runtime_native.c` to pack `ca->flags == 0` arrays cleanly like `rt_io_socket_send_nosigpipe`, and/or construct true packed byte arrays in `tcp_packed_window`.
