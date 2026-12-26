# A bounded child process on Windows inherits the stack marker and runs on the small stack

- **Status:** closed (P2)
- **Found:** 2026-12-25; named by the web/GUI handover (stack overflow in the pen-origin spec), confirmed in the source at `434c1cd960`
- **Fixed:** 2026-12-26 at `8078b27dc75f65df01d19c057de98e3678b7f9e7`

## What is wrong

The Windows path of `src/runtime/runtime_process_owned.c` calls `CreateProcessW` with a NULL environment, so the child gets the
parent's whole environment, `_SIMPLE_STACK_SET` included. `main.rs` (`src/compiler_rust/driver/src/main.rs:1185`) starts its
large-stack thread only when that variable is absent. A Simple program started this way therefore stays on the main thread's
stack, 1 MiB according to the handover.

The other Windows spawn paths remove the variable (`runtime_process.c`, `win_piped_strip_stack_env_v1` and the filtered
environment), as do the seed's own launchers. `windows_redirected_stack_marker_inheritance_2026_12_01` is the same fault in
another launcher and is closed.

## Evidence

By reading only. The overflow was seen on the old Windows host at `3ec49a5bb15`, a commit that is not in the public
repository. No Windows host was available here.

## To close

Pass an environment block without the variable, with `CREATE_UNICODE_ENVIRONMENT`. Test on Windows that a child started by the
bounded path does not see the marker and still sees another variable of the parent.

## Resolution (2026-12-26)

Added `owned_win_child_environment()` in `src/runtime/runtime_process_owned.c` (mirroring `win_filtered_environment` /
`win_piped_strip_stack_env_v1` in `src/runtime/runtime_process.c`): copies the parent environment into a double-NUL UTF-16 block
while stripping `_SIMPLE_STACK_SET=` case-insensitively (`_wcsnicmp`), guarding against integer overflow and empty blocks, and
failing closed with `ENOMEM` rather than passing `NULL`. Updated both `CreateProcessW` call sites (sync bounded in
`src/runtime/runtime_process_owned.c` and async V2/V3 in `src/runtime/runtime_process_owned_windows_async_private.h`) to pass
`env_block` with `CREATE_UNICODE_ENVIRONMENT` and free `env_block` on every exit path.

Verified on `windows_x86_64` at `8078b27dc75f65df01d19c057de98e3678b7f9e7`:
- Pre-fix C selfcheck `src/runtime/test/rt_process_owned_win32_stack_env_selfcheck.c` (MSYS2 MinGW64 GCC 15.2.0): FAIL 6/6 (reproduced inheritance in sync bounded canonical/mixed/empty, async V2 canonical/mixed, async V3 canonical).
- Post-fix C selfcheck `src/runtime/test/rt_process_owned_win32_stack_env_selfcheck.c`: PASS 6/6.
- Regression `src/runtime/test/rt_process_owned_win32_selfcheck.c`: PASS 48/48.
- Regression `src/runtime/test/runtime_process_owned_windows_async_selfcheck.c`: PASS 6/6 suites.
- Reproducer spec `test/02_integration/lib/io/windows_owned_process_stack_marker_spec.spl` (interpreter mode, Windows seed): PASS 3/3.
- Prevention spec `test/01_unit/runtime/process/windows_owned_process_stack_marker_prevention_spec.spl` (interpreter mode, Windows seed): PASS 4/4.
