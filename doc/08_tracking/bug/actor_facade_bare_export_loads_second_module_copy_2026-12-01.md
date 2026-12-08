# Seed: importing through the `actor` facade gives a module a second `_next_actor_id`

- **Id:** actor_facade_bare_export_loads_second_module_copy_2026-12-01
- **Severity:** P2. Two actors registered on one scheduler can share an id; a
  send to one then reaches the other, and `stop()` removes the wrong actor.
- **Status:** wait-verify (2026-12-08 ARM64 interpreter specs PASS; seed/module loader fix in module_loader.rs awaiting deployed Rust seed rebuild). Product workaround landed with async
  unify R4: `process_set/manager.spl` imports the `actor/` submodules directly.
- **Observed:** 2026-12-01, Rust seed `f43f68c218e`, `simple test`
  (interpreter), branch `work/async-unify-r4-20261201`. Related:
  `mock_policy_global_lost_when_seed_runs_foreign_checkout_2026-10-05.md`
  (a module loaded twice, one global store per copy).

## Repro

`test/01_unit/lib/nogc_async_mut/process_set/process_set_actor_id_spec.spl`,
with `manager.spl` importing `use std.nogc_async_mut.actor.{HandlerTable,
spawn_on, get_scheduler}` (the facade):

1. spec: `spawn_on(get_scheduler(), h)` (imported from
   `std.nogc_async_mut.actor.spawn`) -> actor id 1;
2. `manager.cast("svc", "record", ...)` -> its per-call actor is also id 1
   (`manager.spl`'s `spawn_on` reads a different `_next_actor_id`);
3. `cast` returns `Ok`, the `record` handler never runs (`expected 0 to equal
   1`), and the spec's actor is gone from the scheduler.

Fable's review probe: with three spec actors at ids 7-9, top-level casts ran
under ids 1 and 2. From one spec file the explicit submodule paths and the
facade share a counter; only the module that reached `spawn_on` through the
facade did not. The scheduler singleton was shared in that probe.

## Cause (partly read)

`src/lib/nogc_async_mut/actor/__init__.spl` re-exports with bare `export
spawn_on` / `export get_scheduler` lines whose names it never imports (it
imports only `spawn`, `ActorRef`, `HandlerTable`, `run_all`, and those through
tier-less `std.actor.*`). How the seed resolves those bare exports, and why
that yields a separate instance of `actor.spl`'s module `var`, is not
established.

## Workaround and fix direction

Import `std.nogc_async_mut.actor.{actor,spawn,scheduler}` directly (with
`export spawn_on` / `export get_scheduler` in their modules). Fix: one module
instance per source file regardless of import spelling; or make the facade
import every name it exports, tier-explicitly, and verify the counter is shared.
