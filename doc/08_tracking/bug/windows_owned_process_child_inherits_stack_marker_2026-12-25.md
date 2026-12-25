# A bounded child process on Windows inherits the stack marker and runs on the small stack

- **Status:** open (P2)
- **Found:** 2026-12-25; named by the web/GUI handover (stack overflow in the pen-origin spec), confirmed in the source at `434c1cd960`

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
