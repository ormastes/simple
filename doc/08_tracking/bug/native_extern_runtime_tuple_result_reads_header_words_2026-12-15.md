# Native code reads the header words of a runtime tuple returned by a non-facade extern

- **Date:** 2026-12-15
- **Status:** open (compiler). The terminal-size consumers have a lib-side workaround (PR #17549).
- **Severity:** P2. The results are silently wrong values, with no crash.

## Symptom
On Windows, natively compiled TUI programs reported a **258x2** terminal instead of the real 80x24.

## Mechanism
- A C runtime extern declared `-> (i64, i64)` (or any other tuple) returns a registered **runtime tuple**. That is an `RtCoreArray` handle whose slots hold tagged words.
- Native code models a typed tuple as an inline block of raw words. `GetField` untags the base pointer and loads word N (`llvm_get_field_impl`, `_MirToLlvm/aggregate_intrinsics.spl:581`).
- On a runtime tuple, field 0 is therefore `kind | flags << 8` = `2 | 0x01 << 8` = **258**, and field 1 is `len` = **2**.
- Results are rebuilt into native blocks only for the externs listed in `runtime_tuple_result_facade` (`src/compiler/50.mir/text_extern_abi.spl:282`): process-run and cpuid. Every other tuple-returning extern is read wrongly.
- `builtin_method_extras.spl:255` documents the same symptom for `enumerate()` pairs.

## Workaround in place
`terminal_size_raw` (`std.nogc_sync_mut.tui.terminal`, an allowlisted rt provider) validates the result with `rt_tuple_len`; if `rt_tuple_get` disagrees with the language read, it decodes the slots with `rt_value_unbox_int`. `terminal_get_size` and `terminal_console.size` (`std.sys`) both call it. The `rt_tuple_len` validation follows `system_env_core.env_vars_nilable` and `http_client_core`; the disagree comparison is new here. The C selfcheck mirrors this decode in C, so it pins the runtime layout, not the `.spl` code itself.
- Pinned by `src/runtime/test/rt_terminal_size_selfcheck.c`.

## Still exposed: same shape, no decode
These externs return tuples and have no facade or decode (grep of 2026-12-15). Each needs checking:
- `rt_http_get` / `post` / `put` / `delete` / `patch` / `head`, `rt_http_request`, `rt_http_download`
- `rt_shell_exec_tuple`
- `rt_ssh_exec`, `rt_sftp_stat`
- `rt_gamepad_*`
- `rt_lyon_*`
- `rt_rapier2d_*`
- `rt_vulkan_api_version`
- `rt_compile_to_native*`, `rt_execute_native`

`rt_io_udp_recv_from` was found the same way on 2026-12-24: a native `UdpSocket.recv_from` and the UDP receive of `IoDriver` gave a wrong value for the bytes and the sender, so a natively built name lookup ended in "array index out of bounds". Both now go through `io_udp_recv_from` (`std.nogc_sync_mut.io.udp`), which decodes the slots with `rt_tuple_get`; tested by `test/03_system/net_service/net_client_main.spl`, part 4.

## Fix direction (needs a compiler redeploy)
Choose one:
1. **General rebuild at the call site.** Have the compiler rebuild every tuple-typed result of a Foreign- or Runtime-origin extern into a native block (`rt_tuple_get` plus decode by field type), the same way `builtin_runtime_tuples_to_native` does for arrays.
2. **Facade per extern.** Add a raw-block `_block` facade for each extern to `runtime_tuple_result_facade`, with C and Rust twins.

Once that is deployed, remove the lib-side decodes.
