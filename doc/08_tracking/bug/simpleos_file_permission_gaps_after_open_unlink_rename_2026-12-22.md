# SimpleOS file calls that still have no permission check

The path handlers in `src/os/kernel/ipc/syscall_file.spl`, the ARM64 C ones and
the x86-64 bare-exec ones (third change, same day; every authenticated x86-64
launch uses those) now check the caller's permission record (`chdir` does not):
open, unlink and rename, and (second change, same day) `stat`, `mkdir`, `rmdir`
and `readdir`. A refused `stat` answers "no such file"; the others answer "not permitted".

These still have no check:

- x86-64 bare-exec: `/dev/urandom` and `/dev/random` open for reading without a
  grant, by exact name. They hold no file data. The generator has a fixed seed,
  so its output is predictable and must not be used for keys.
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

x86-64 bare-exec, still open after the third change:

- **The gate limits a program's file calls, not a hostile program.** Programs
  enter ring 3 with IOPL 3, so they can use I/O ports directly, disk controller
  included, and mask interrupts. All x86-64 launches do: `arch_x86_64_enter_user_scalars` (every
  authenticated launch), the bring-up launcher in `x86_64_fs_exec_ring3.spl`,
  and `Scheduler` when it sets a user task's page table root.
- The bring-up launcher gives its program the full file record and says so on
  serial. Only example kernels call it. `hello_world_ovmf_entry.spl` creates no
  task, so its program's file calls are refused.
- User addresses are checked in the C bare-exec handlers only. The Simple
  handlers use `vmm_copy.spl`, which walks the recorded kernel page table, not
  the program's, and tests the user bit at the last level only.
- FIXED: `rt_native_eq` in the x86-64 `baremetal_stubs.c` compared two enum
  values by address, so a kernel linked with the bootstrap compiler refused every
  authenticated launch with -38. It now compares variant and payload. Still open:
  a payload that is an array, tuple or struct compares by address (ARM64 compares
  arrays by content); a payload that contains itself loops forever (ARM64 too);
  the arm32 and x86_32 copies still compare enums by address.
- The compile and link recipes may write and create anywhere in their work
  folder, because LLVM writes a temporary file there and renames it. A compile
  can therefore overwrite its own source. The image needs the real folders
  (`/dbfs/work`, `/nvfs/work`): a file found only in the root is refused unless
  its root name is granted too. No guest clang has run with these
  grants yet.
- An exclusive create needs no read permission, because the open handlers refuse
  a file that exists. No passing test proves that refusal in the Simple handler:
  `syscall_file_open_flag_honesty_spec.spl` fails 2 of 2, before this change too.
