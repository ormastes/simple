# Seed: `xs.ptr()` gives an eighth of the address in compiled code

**Status:** fixed (verified 2026-12-27 on fresh release/1.0.0 Rust seed `56ea32a848154b8415e23cb4816768670732678cb59658c3c09a35753506146c` built from `959e2cf6a355ad76b41f25e94aefca69e78cbe93`). **Severity:** P1 (wrong addresses reach the kernel)

## Symptom

`time.ptr() as u64` on an array is the address divided by 8, without a message.
Found by the networking lane of simple-os as a SIGSEGV in a native check of the
clock system call.

Measured on aarch64 Linux with a seed of release 77f3cdfabaf (sha256 `119093615ad2`), JIT and
native-build alike: 128 of 128 cells give an eighth. The cells are nine element
types (u8, u16, u32, u64, i32, i64, f64, bool, text) in 14 uses each (local,
inferred, returned, pushed, parameter, own field, field of an object, `if`,
argument, `data_ptr`, kept in a value first, and without a cast into an `i64`
value or argument), and `text.ptr()` as i64 and u64. The self-hosted rc.78 is right: it prints all 16 expected
lines of the fixture in a native program.

## Cause

HIR lowering (`hir/lower/expr/mod.rs`, `lower_builtin_method_call`) gave the
call no type. A cast of an untyped value to an integer decodes a tagged number
(`rt_any_cast_int`), and an address aligned to 8 looks like one.

## Where it matters

- The desktop kernel image of simple-os main (x86_64, built 2026-12-24) holds two functions
  that fetch the address of an array, `ipc_send_owned_v1` and
  `vfs_ipc_request_status_bytes`. The machine code of both passes it to
  `rt_any_cast_int`. The file functions over IPC stand on them.
- simple-os main, by reading: `userlib/ipc_endpoint.spl:58,80,102,124`,
  `userlib/fs.spl:250`, `userlib/process.spl:79,152,153`,
  `services/vfs/vfs_service.spl:185`,
  `sosix/fs/completion_receive_transport.spl:154`,
  `sosix/fs/registered_buffer_client_v1.spl:271`.
- simple-os sockets branch 7d19d010: `frame_processing.spl:207,221,406`,
  `ipc_handlers.spl:60`.
- No code that multiplies the address back was found in release or simple-os.

## Repair

`ptr` (array, text) and `data_ptr` (array) are typed `i64`. The cast is then a
plain conversion and `rt_any_cast_int` is not called; no runtime changes.

Still wrong: `.ptr()` on a receiver without a known type.

## Tests

- `test/03_system/compiler/data_pointer_address_spec.spl`
- `src/compiler_rust/compiler/tests/data_pointer_address_jit.rs`
