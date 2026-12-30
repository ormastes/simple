# An integer submitted as a pool callable crashes the process

Status: closed (both C pool owners fixed & verified; no separate Rust pool; P3). Linux aarch64, 2026-12-22.

## Closure (2026-12-22, wave3-lane10)

- Landed fix `615aede38cb` guards both C pool owners (`src/runtime/runtime_pool.c` and `src/runtime/runtime_thread.c`; the Rust runtime links `runtime_pool.c`) via `spl_native_callable_shape` in `src/runtime/rt_native_code_probe_private.h`.
- Verified on `linux_aarch64`: `sh scripts/check/check-rt-pool-characterization.shs` PASS (Lane A 6325/0, Lane B 6316/0; 12641 checks total), `test/01_unit/lib/nogc_sync_mut/concurrent/rejected_spawn_reporting_spec.spl` 3/3 PASS, `test/01_unit/runtime/pool_callable_shape_prevention_spec.spl` 2/2 PASS.
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane10_2026-12-22.md`.

`rt_pool_state_try_submit_i64_v1(pool, 1000003 << 3, 1)` died of a signal.
`rt_pool_resolve_scalar_callable_v1` read the decoded payload as an `[entry, marker]`
record without asking whether it is mapped, and `rt_pool_submit` did the same with its
legacy record. A correct typed Simple program cannot reach this; it needs a wrong value
passed to the raw extern. Same class as [isolated_thread_closure_slot_integer_jump_2026-12-22](isolated_thread_closure_slot_integer_jump_2026-12-22.md).

The Rust runtime links `runtime_pool.c`, so it gets the same fix.

## Fix (`828e065a3401790d10ef5ed08a0b41a83ccb2b19`)

The check written for thread spawn is now `spl_native_callable_shape` in
`src/runtime/rt_native_code_probe_private.h`. Thread spawn and every submit entry
(`rt_pool_submit`, `rt_pool_state_try_submit_i64_v1`,
`rt_pool_state_try_submit_i64_kind_v1`) use it, in `runtime_pool.c` and in
`runtime_thread.c`. A word that names neither code nor a readable record of code is
refused: -3 from the state submits, 0 from `rt_pool_submit`. The host limits listed in
the thread row apply here too: the BSDs, and Linux without `/proc/self/maps`, cannot tell.

**Evidence** (`rt_pool_characterization_selfcheck`, case `non_callable_words`, clang 23):

| Run | runtime_pool.c | runtime_thread.c |
|---|---|---|
| before | 36 checks failed, 34 of them died of a signal | same |
| after | 6325 checks, 0 failed | 6316 checks, 0 failed |
| after, TSan and ASan+UBSan | 10 of 10 runs each, no report | same |
| after, repeated | 200 of 200 runs | 200 of 200 runs |

Cost, best of 20 on a loaded host: 5.0 us for a heap record before, 5.2 us with the
cheaper probe of `78f5d301cae79fa8a2fa4d2eeeac912805872de0` (25.3 us without it).

## What callers do with a refused spawn or submit

Fixed, because the error was lost: `async_wrapper.spl` (the future never completed),
`thread_join_by_id` (answered 0, like a result), `elf_par.spl` (joined handle 0; now links
serially), and the TUI, Tauri, Electron and web UI servers (ran on without a reader or
dropped the connection silently).

Already handled before this change: `group_native_thread_capability.spl` (fails the pair),
`http_server/server.spl` (serves inline), `async_host/runtime.spl` (the task fails with a
JoinError), `thread_pool.spl` (panics), `multicore_green.spl` (runs inline),
`thread_pool_state.spl` (status -3) and `host_io.spl` (counts fewer threads).

The callers still losing it are tracked in `refused_spawn_ignored_by_remaining_callers_2026-12-22`.

**Not verified:** Windows was compiled against llvm-mingw headers but not run, FreeBSD was
syntax-checked, Darwin was only read. No x86_64 or board run. The UI server branches have no
test that forces a refused spawn.
