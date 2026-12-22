# SimpleOS file calls that still have no permission check

The path handlers in `src/os/kernel/ipc/syscall_file.spl`, and the ARM64 C ones,
now check the caller's permission record (`chdir` and the x86-64 mode below do not):
open, unlink and rename, and (second change, same day) `stat`, `mkdir`, `rmdir`
and `readdir`. A refused `stat` answers "no such file"; the others answer "not permitted".

These still have no check:

- **Security gap, x86-64 bare-exec mode.** While it is on, `_bare_exec_handle`
  in `arch/x86_64/boot/baremetal_stubs.c` answers open, stat, unlink and rename
  itself, before the checked handlers see the call. The ring-3 clang lanes use it.
- `chdir` stores any path. It does not say whether the path exists, and every
  later use of a relative name is checked.

Also open:

- The record belongs to the scheduler task the launcher bound, not to each page
  table root. The clang bring-up launcher
  (`arm64_fs_exec_spawn_ring3_payload_resident`) creates no task, so all its
  programs share one record with full permission.
- `src/os/kernel/ipc/syscall.spl` asks for a blanket `FileRead("")` or
  `FileWrite("")` before open and rename. A program with narrow grants is
  refused there before the path decision runs. The spec
  `arm64_file_boundary_contract_spec.spl` has a failing case for it.
- `/srv/data` has no dispatcher for `stat`, `mkdir`, `rmdir`, `readdir` or
  `unlink`, so all five are refused there for every program.
- ARM64 has no `mkdir`, `readdir` or `rmdir` system call (35, 36, 45): -38.
- `shim_init` resets the positioned read and write route. An ARM64 program that
  launches another one gets its other owners back, but not that route.
- Replay mode only: when the ARM64 launcher is refused because the scheduler
  dispatched nothing, it still calls `yield_current()`, which queues the running
  outer task. Yield only if the current task changed.
