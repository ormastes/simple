# GC-family payloads with a reference cycle are never reclaimed (seed interpreter)

- **Id:** gc_payload_cycles_never_reclaimed_2026-12-01
- **Severity:** P2 (unbounded RSS growth for cyclic object graphs; no wrong value)
- **Status:** open. Pinned in
  `test/01_unit/lib/gc_async_mut/async_host_gc_payload_in_development_spec.spl`
  ("reclaims dropped futures holding cyclic payloads").
- **Observed:** 2026-12-01, Rust seed `f43f68c218e` (`sha256` prefix
  `f5e6d28ee6bb6585`), interpreter, `test/01_unit/lib/gc_async_mut/`.
  Found by step 2 of `doc/03_plan/language/concurrency/gc_nogc_async_api_unification.md`.

## Measurement

RSS growth (KiB) after a 1,000-round warm-up, each round building one
~1 KiB `PayloadNode` and dropping it:

| rounds | payload | through `HostPromise` | growth |
|---|---|---|---|
| 8,000 | acyclic | no | 0 |
| 8,000 | acyclic | yes | -24 |
| 8,000 | with a 2-node cycle | no | 12,344 |
| 8,000 | with a 2-node cycle | yes | 16,384 |
| 16,000 | with a 2-node cycle | yes | 32,768 |

Growth is linear in the number of cycles (~2 KiB each) and does not depend
on `async_host`: a cycle that never enters a promise leaks the same way.

## Cause (read, not traced)

Values are reference-counted; nothing collects cycles during a run. The
seed's `GcRuntime.collect` (`src/compiler_rust/runtime/src/memory/gc.rs:229`)
is called only post-run (`driver/src/exec_core.rs:342`) and from the SFFI
allocator hook; `src/lib/gc_async_mut/pure/runtime.spl` `gc_collect()` is a
stub that returns 0; there is no `rt_gc_*` extern. So a GC-family program
cannot force a collection, and the plan's "across a forced collection" check
cannot be run. `rc_graph.rs` states RC graphs are acyclic by contract (I5).

## Fix direction (owner decision)

Either a cycle collector for GC-family values (with a callable trigger for
tests), or a documented rule that GC-family payloads must be acyclic, checked
at `rt_rc_share` (`SIMPLE_RC_CYCLE_CHECK=1` already fails closed there).
