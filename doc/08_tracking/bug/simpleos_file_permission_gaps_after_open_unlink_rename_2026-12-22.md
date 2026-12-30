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

- FIXED: programs entered ring 3 with IOPL 3, so they could use every I/O port,
  disk controller included, and mask interrupts. `rt_x86_enter_user_first` now
  drops IOPL whatever the launcher passes. With IOPL 0 alone, ports 0-55 stayed
  open: the TSS had its I/O map offset inside its own limit. The syscall entry
  now also clears DF, TF, NT and AC, not only IF.
  `check-simpleos-x86_64-user-port-io.shs` tries all 65536 ports.
- FIXED: a program could replace kernel code. Both loaders took a segment at any
  address from 0x1000 up and mapped it over the kernel's own pages. A program's
  pages may now lie only at 0x40000000-0x4FFFFFFF or from 0x8000000000 up, not
  at 0xC000000000-0xFFFFFFFFFF where OVMF puts the NVMe registers
  (`memory_types.spl`), enforced in both loaders and in every mapper. The PMM
  keeps the low range's physical frames unused, and the mappers refuse that
  range if the kernel, firmware or the end of RAM lies in it. Not covered: a
  boot path without a memory map cannot see an initrd elsewhere in the range.
  mmap and munmap no longer replace, remove or free a kernel page above 4 GiB.
  Also fixed, all found by
  running the probe: a program's low pages went into the kernel's shared page
  directory, so every other program saw them; ending a program freed the
  kernel's tables and identity frames; mmap, munmap and mprotect wrote through
  2 MiB kernel pages; 6 MiB of the 8 MiB stack lay below 0x8000000000.
  `check-simpleos-x86_64-user-range.shs` covers these.
- mmap, munmap, mprotect and BAR mapping in the Simple handlers still edit the
  kernel's page table, not the caller's. On x86-64 the mapped memory is
  therefore not visible to the program. They cannot reach the kernel's pages any
  more. Programs under an exec token are served by the C handlers instead.
  Mapping a user page there sets the user bit on the kernel root's own tables
  above 0x8000000000. That is safe only while a new address space copies slot 0
  and the kernel half, never slots 1 to 255: per-process code reads that bit as
  "private table".
- FIXED for the two x86-64 ELF loaders (`x86_64_fs_exec_ring3.spl`,
  `hello_world_ovmf_entry.spl`): each launch lost the program's image, 8 MiB
  stack and optional 512 MiB heap until reboot. They now use
  `destroy_loaded_user_address_space`, which clears and frees those pages;
  `check-simpleos-x86_64-user-range.shs` compares free pages around real
  launches. Still open: programs started by the scheduler (`scheduler_exec.spl`,
  `segment_mapper.spl`) lose their pages the same way. `fork` there copies
  the page tables without taking a reference on each page, so freeing them
  needs that fixed first.
- mmap, DMA buffers and the partly filled pages of the segment mapper give a
  program pages without clearing them, so it can read what the last owner of a
  page left there (after a munmap, for example).
- Fixed 2026-12-23: 14 x86-64 example kernels gave programs the kernel's own
  memory. See `simpleos_x86_64_entries_understate_kernel_end_2026-12-23.md`.
- `x86_64_fs_exec_ring3.spl` installs no exec token, so a program's exit is
  refused with -1 there and never returns to the kernel.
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
