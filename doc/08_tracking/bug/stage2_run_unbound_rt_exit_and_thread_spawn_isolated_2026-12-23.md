# Stage 2 `run` does not bind `rt_thread_spawn_isolated` and `rt_exit`

Status: open. Found 2026-12-23 (linux_aarch64) while checking
`perf_specs_blocked_no_self_hosted_binary_and_unregistered_font_fixture_2026-08-18`.

## Reproducer

`SIMPLE_LIB=src SIMPLE_BIN=<Stage 2> <Stage 2> run test/05_perf/stress/multicore_green_fanout_spec.spl`

The spec starts its probe programs with `SIMPLE_BIN`, so Stage 2 runs them too.

## Observed

Stage 2 sha256 `12300caf...`, built from `eefba6a212f`: rc 1, 3 total, 1 passed, 2 failed.

| Probe | Error |
|---|---|
| OS threads (`thread_spawn`) | `unbound extern function: rt_thread_spawn_isolated (no runtime binding)` |
| cooperative green | `unbound extern function: rt_exit (no runtime binding)` |

Both probes also fail the empty-stderr check, because Stage 2 `run` writes progress there. That is a separate cause.

## What is known

- A comment in `src/compiler/70.backend/backend/interpreter_run_abi.spl` leaves `rt_exit` out on purpose: it would end
  the interpreter host.
- `stage2_hls_loopback_unbound_externs_2026-12-22` covers the sibling `rt_thread_spawn_isolated_with_args`. Its blocker, making the
  interpreter's global state safe for threads, applies here too.
- 2026-12-25: the `rt_exit` half is fixed in source, see `interpreter_program_args_and_exit_unbound_2026-12-25`. The
  `rt_thread_spawn_isolated` half stays open.
