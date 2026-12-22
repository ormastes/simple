# An integer in the closure slot is jumped to

Status: open (P3). Linux aarch64, 2026-12-22.

`rt_thread_spawn_isolated_with_args(1000003 << 3, 8, 8)` kills the process with
SIGBUS (signal 7). Both owners do it: `spl_worker_callable`
(`src/runtime/runtime_thread.c:1009`) and `native_callable` (`executor.rs`).

Under kind VALUE an int-tagged word decodes to `word >> 3`. When that payload is at
least 4096 and not 8-aligned, it is taken as an odd code entry without checking
that it is code. The branch cannot simply be deleted: JIT code is not inside a
`PT_LOAD` segment, so `rt_native_address_is_code` answers no for it.

An 8-aligned integer payload is a second case, by reading only: off Windows it is
dereferenced as a record, because there is no fault-free readability probe.

Expected: spawn returns 0. A correct Simple program cannot reach this through the
typed API; it needs a wrong value passed to the raw extern.
