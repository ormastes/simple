# SimpleHttpServer drops every connection when the worker spawn is rejected (handle 0)

- **Date:** 2026-12-16
- **Status:** CLOSED (2026-12-16)
- **Branch:** `release/1.0.0` (`5de80f2d615`)
- **Severity:** P1 (scv draft gateway unusable under the current seed)
- **Component:** `src/lib/nogc_sync_mut/http_server/server.spl` (`SimpleHttpServer.serve_loop`)
- **Reproducer:** `test/03_system/app/scv/feature/scv_gateway_draft_process_spec.spl`

## Symptom

On the seed deployed 2026-12-16 17:29 (`bin/local/simple`, built from
`bf7bb44ac15` in `simple-seed-redeploy-20261216`), `simple run
src/app/scv/gateway_main.spl gateway draft serve ...` listens but never answers:
every client call fails `draft_transport_failed`, and the process spec fails
`put_ok=false`. `bin/local/simple.prev-20261216` (built in the since-removed
`simple-sub4-seedbuild`, rev unrecorded) passes. `simple.prev-20261212`
(`02c60c366cd`) fails too.

## Root cause

`serve_loop` spawns one worker per connection with `thread_spawn_with_args` and
falls back to inline handling only when `handler.handle < 0`. A rejected spawn
is handle **0**, not negative: the native executor
(`src/compiler_rust/runtime/src/executor.rs`, `spawn_isolated_with_args_kind`)
returns `0` when `native_callable` or `clone_for_isolated_thread` refuses. The
interpreter ids start at 1. So with handle 0 the stream was never handled or
closed, and its admission slot was never released.

Evidence (debug prints in `serve_loop`, strace):

- new seed: `L13 ok count=0 limit=4 parser=false inline=false`, then
  `L13 handle=0`. The worker closure never runs. strace shows
  `accept4(...) = 5`, then no `clone`/`read`, only the next accept ticks.
- prev-20261216: `[engine-demotion] reason=jit-compile-error ...
  unresolved external symbol 'sosix_tcp_bind' ... deferring to interpreter`,
  then `L13 handle=1`, `L13 in thread`. It worked only because the gateway
  module failed to JIT and ran in the interpreter, where spawn is a real
  thread.
- `SIMPLE_JIT_SCRIPT_ENTRY=0` on the new seed still gives `handle=0`.

The trigger is the seed JIT-admitting the gateway module again. That is not a
seed regression and there is no bad commit to revert. The latent bug is the
`< 0` check from `7e546ba4f006` (2026-10-09). Sibling gateways
(`gateway_service_v1`, `gateway_publish_service_v2`) already avoid the spawn
with `with_inline_accept()` (`7d9c11657b2`). `gateway_draft_service_v1` does
not.

**The 1 ms accept poll is not the cause.** `accept_timeout(100)` accepts
correctly on both seeds (minimal repro, plus strace `accept4 = 5`). That poll
is tracked separately in `seed_tcp_accept_timeout_1ms_sleep_poll_idle_cpu_2026-12-16.md`.

## Still open

Why native spawn rejects the payload is **not established**. A minimal
`thread_spawn_with_args(Box1(n: 1), 2, ...)` also returns 0 on both the new
seed and prev-20261216. Only a plain int payload spawns. See
`native_thread_spawn_with_args_class_ptr_shift_2026-12-07.md` (the class
argument marshaling bug that is still open). Until that is fixed, the native
lane serves `SimpleHttpServer` connections inline.

## Fix

`server.spl`: `if handler.handle <= 0:` now handles the connection inline on
the accept loop.

## Verification (lane worktree `5de80f2d615` + fix)

| spec | seed | before | after |
|---|---|---|---|
| scv_gateway_draft_process_spec | bin/local/simple (new) | FAIL 0/1 | PASS 1/1 |
| scv_gateway_draft_process_spec | simple.prev-20261216 | PASS 1/1 | PASS 1/1 |
| scv_gateway_draft_process_spec | simple.prev-20261212 | FAIL (handle=0) | PASS 1/1 |
| http_serve_loop_stop_spec | bin/local/simple (new) | - | PASS 2/2 |

Other `.handle < 0` sites (`io/retained_file.spl`) check file handles, not
thread handles, so they are unaffected.

## Other runtimes that return 0 (added after review)

The C runtime (`src/runtime/runtime_thread.c`, `spl_thread_start`) and
`src/runtime/simple_core/core_thread.spl` (a stub, lines 77-87, that always returns
0) also yield handle 0, so the `<= 0` fallback is the right contract for them too. One C edge case is
filed separately: `c_runtime_thread_start_table_full_double_handles_live_worker_2026-12-16`
(`spl_thread_start` starts the thread before `alloc_handle`, which returns 0 when
the 4096-slot table is full, so a live worker could also be handled inline).

## Verification (2026-12-16, VP Wave 1)

- Verified on deployed seed `380c1296513a66266a61d2ea6f57e28aea4a4a12` (`linux-aarch64-seed-deployed`):
  - `test/03_system/app/scv/feature/scv_gateway_draft_process_spec.spl`: `6/6` PASS (`RC=0`)
  - `test/03_system/web/server/http_serve_loop_stop_spec.spl`: `2/2` PASS (`RC=0`)
  - `test/03_system/web/server/http_serve_loop_live_socket_spec.spl`: `1/1` PASS (`RC=0`)
