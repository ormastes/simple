# SimpleOS file calls that still have no permission check

Open, unlink and rename check the caller's permission record since 2026-12-22
(`file_path_authorize_v1` in `src/os/kernel/ipc/syscall_file.spl`). These do not:

- `stat` by path, in both the ARM64 C handler and the shared Simple handler. It
  reveals whether a file exists and how big it is. Refusing it without the read
  permission would break programs that probe for optional files.
- `mkdir`, `rmdir` and `readdir` in the shared Simple handlers.

Also open:

- The record belongs to the scheduler task the launcher bound, not to each page
  table root. The clang bring-up launcher
  (`arm64_fs_exec_spawn_ring3_payload_resident`) creates no task, so all its
  programs share one record with full permission.
- `src/os/kernel/ipc/syscall.spl` asks for a blanket `FileRead("")` or
  `FileWrite("")` before open and rename. A program with narrow grants is
  refused there before the path decision runs. The spec
  `arm64_file_boundary_contract_spec.spl` has a failing case for it.
- The shared unlink handler makes no `/srv/data` namespace decision. Open and
  rename do. The ARM64 C handlers refuse every `/srv/data` path.
- `shim_init` resets the positioned read and write route. An ARM64 program that
  launches another one gets its other owners back, but not that route.
- Replay mode only: when the ARM64 launcher is refused because the scheduler
  dispatched nothing, it still calls `yield_current()`, which queues the running
  outer task. Yield only if the current task changed.
