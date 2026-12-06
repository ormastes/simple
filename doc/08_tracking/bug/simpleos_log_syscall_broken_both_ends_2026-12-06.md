# SimpleOS log syscall (90) broken at both ends

Date: 2026-12-06. Status: open.

## Userlib side
`src/os/userlib/log.spl` `log()` falls back to `syscall(90, ...)` but cannot pass
a text pointer: there is no userland text-pointer helper (see the byte-slice arg
note in `syscall_raw.spl`). It currently sends a combined `(facility << 8 | level)`
in arg0, a null pointer in arg1 and `msg.len()` in arg2, so the message body never
reaches the kernel.

## Kernel side
`_handle_log_write` in `src/os/kernel/ipc/syscall_log_time_sysinfo.spl:24-38`
reads arg0 = level and arg1 = facility, and writes an empty string, ignoring any
pointer. This disagrees with the userlib ABI (combined arg0 + pointer arg1).

## Fix needed
Define one ABI (combined arg0, ptr arg1, len arg2), add a userland text-pointer
helper, and make the kernel handler copy and log the user buffer.
