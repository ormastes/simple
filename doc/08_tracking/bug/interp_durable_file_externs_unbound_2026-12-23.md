# `simple run` could not run programs that save durably

- **Status:** fixed in source; not yet run in a released compiler
- **Found:** 2026-12-23, release rc-1.0.0-rc.82, `ormastes/simple-media-editor`

`simple run` stopped with `unbound extern function: rt_file_fsync (no runtime binding)`.
`rt_file_read_under_root_bytes`, `rt_file_close`, `rt_fd_pread` and `rt_fd_pwrite` were unbound too,
and `sffi/bounded_bytes.spl` could not fill the buffer it had allocated.

Fix: `src/compiler/70.backend/backend/interpreter_run_abi.spl`.
Spec: `test/01_unit/compiler/backend/native_interpreter_gaps_spec.spl`, four scenarios, red first.
