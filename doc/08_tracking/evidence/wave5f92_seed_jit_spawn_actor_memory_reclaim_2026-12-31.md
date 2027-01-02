# Wave 5F-92 Evidence: Seed JIT Spawn Actor Memory Reclamation

- Date: 2026-12-31
- Bug ID: `seed_jit_spawn_actor_memory_never_freed_2026-12-31` (P3)
- Platform: `linux-x86_64`
- Fix commit SHA: `446962e243375bf09679565049718de2d952510e`
- Baseline release seed binary digest (`origin/release/1.0.0`, `src/compiler_rust/target/release/simple`): `sha256:56eee1d8fc5bdfe9c8ffec897429112f085a341b97222de326313237dba1845e`
- Rebuilt release seed binary digest (`build-commit: 446962e243375bf09679565049718de2d952510e`, `src/compiler_rust/target/release/simple`): `sha256:d24a96e78429ef118eaab9e721dc4f14f4f48f4e39e1455df3a5b9489604cf9d`

## Root Cause

1. In `src/compiler_rust/runtime/src/concurrency/mod.rs`, `spawn_actor` allocated two bounded `std::sync::mpsc::sync_channel(DEFAULT_ACTOR_MAILBOX_CAPACITY)` ring buffers (`256` slots of `Message` each, ~16 KB per channel, ~32 KB total) and inserted both a `SyncSender<Message>` into `Scheduler.mailboxes` and a cloned `ActorHandle` (owning both `inbox` and `outbox` `Arc<Mutex<...>>` handles plus `ActorLifecycle`) into `Scheduler.joins`. Neither table ever removed entries on actor thread exit or on `join_actor` / `rt_actor_join`, retaining ~34 KB per spawn forever.
2. In `src/compiler_rust/runtime/src/value/actors.rs`, `ACTOR_REGISTRY` duplicated `Scheduler`'s handle table. `rt_actor_join` only removed from `ACTOR_REGISTRY` on `Ok(())` (leaking panicked actors and never removing detached/fire-and-forget actors that exited without `join`), and never removed entries from `Scheduler.mailboxes` or `Scheduler.joins`. For detached actors, retaining `ActorLifecycle::Running(JoinHandle)` also prevented `pthread_detach`, leaking ~100 KB/spawn of un-reaped thread stacks/TLS on top of the ~34 KB channels (~134 KB/spawn total).

## Fix Summary

- `src/compiler_rust/common/src/actor.rs`: added `ActorHandle::lifecycle_handle(&self) -> Arc<Mutex<ActorLifecycle>>` so the scheduler can retain a lightweight join handle without retaining inbox/outbox channel buffers.
- `src/compiler_rust/runtime/src/concurrency/mod.rs`:
  - Unified scheduler tables under a single `Mutex<SchedulerState>` with strictly monotonic, never-reused `next_id` (zero ABA ID reuse hazard).
  - Reserved `ActorSlot::Spawning` before `thread::spawn` (with `SpawnRollbackGuard` on spawn failure) and transitioned to `ActorSlot::Active(handle)` in `install_handle`, eliminating the race where a fast thread exits before registration.
  - Added an `ExitGuard` inside every actor thread (dropped after the body, `in_rx`, `out_tx`, and any `death_reasons` recording) that removes the actor from `mailboxes` and `actors`, drops both 16 KB channel buffers outside the lock, and moves only the lightweight `Arc<Mutex<ActorLifecycle>>` into a bounded `finished_joins` FIFO (cap 16, evicting and detaching older detached actors outside the lock).
  - Updated `Scheduler::join` to join active or recently-finished actors via real OS `pthread_join`, immediately remove any leftover `finished_joins` entry (zero retained state after join), preserve panic death reasons (capped at 1024 entries), and keep double-join idempotent.
  - Added `shrink_to_fit()` when maps empty past capacity 64 and `clear_scheduler()` that preserves monotonic `next_id`.
- `src/compiler_rust/runtime/src/value/actors.rs`:
  - Removed the duplicate `ACTOR_REGISTRY`; routed `rt_actor_spawn`, `rt_actor_try_send`, `rt_actor_stop`, `rt_actor_join`, `rt_actor_is_alive`, and `clear_actor_registry` through the single unified scheduler.
  - Added a `TlsCleanup` drop guard in `rt_actor_spawn` so `CURRENT_ACTOR_INBOX` and `CURRENT_ACTOR_OUTBOX` are always cleared even if the actor body panics.
  - Kept `RuntimeActor` heap objects intact after join so post-join `join(h)`, `rt_actor_id`, `rt_actor_is_alive`, `rt_actor_death_reason`, `rt_actor_try_send`, and `rt_actor_stop` remain 100% memory-safe with zero UAF.

## BEFORE vs AFTER RSS Measurements (Strict JIT, `linux-x86_64`)

### Probe 1: 8,000 Sequential `val h = spawn f(i); val j = join(h)`

| Step | BEFORE VmRSS (`56eee1d8...`) | AFTER VmRSS (`d24a96e7...`) |
| --- | ---: | ---: |
| 0 | 60,180 kB | 61,316 kB |
| 2,000 | 126,956 kB | 61,952 kB |
| 4,000 | 194,136 kB | 61,988 kB |
| 6,000 | 261,048 kB | 61,988 kB |
| 8,000 | 329,032 kB | 62,192 kB |
| Done | 329,060 kB | 62,196 kB |
| Net VmRSS growth | +268,880 kB (+262.6 MB, ~33.6 kB/spawn) | +880 kB (+0.86 MB, ~0.11 kB/spawn) |
| `/usr/bin/time` maxrss | 327,160 kB (0.70 s) | 89,016 kB (0.54 s) |

### Probe 2: 4,000 Detached `spawn`s (Awaited via Channel, Never Joined)

| Step | BEFORE VmRSS (`56eee1d8...`) | AFTER VmRSS (`d24a96e7...`) |
| --- | ---: | ---: |
| 0 | 61,672 kB | 61,656 kB |
| 1,000 | 194,688 kB | 62,992 kB |
| 2,000 | 328,904 kB | 63,024 kB |
| 3,000 | 462,756 kB | 63,028 kB |
| 4,000 | 597,112 kB | 63,020 kB |
| Done | 597,176 kB | 63,036 kB |
| Net VmRSS growth | +535,504 kB (+523.0 MB, ~133.9 kB/spawn) | +1,380 kB (+1.35 MB; +28 kB across steps 1000..4000) |
| `/usr/bin/time` maxrss | 595,156 kB (0.62 s) | 89,312 kB (0.41 s) |

## Verification Results

- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-common actor` (with `MALLOC_PERTURB_=165`): 1/1 PASS.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib -- tests::concurrency_tests value::actors::tests` (with `MALLOC_PERTURB_=165`): 40/40 PASS (19 in `src/compiler_rust/runtime/tests/concurrency_tests.rs`, 21 in `src/compiler_rust/runtime/src/value/actor_tests.rs`), including new tests for sequential spawn/join table reclamation, detached actor reclamation and bounded `finished_joins`, panic death-reason retention + channel reclamation, concurrent messaging + reclamation, and monotonic non-ABA actor IDs.
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --test jit_spawn_function_call_repro` (with `MALLOC_PERTURB_=165`): 3/3 PASS.
- `test/01_unit/compiler/seed/seed_jit_spawn_actor_memory_reclaim_spec.spl` on rebuilt release seed (`d24a96e7...`, `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1`): 3/3 PASS (8,000 sequential spawn+join RSS bound, 2,000 detached spawn RSS bound, 32 concurrent spawns + double-join safety).
- `test/01_unit/compiler/seed/seed_jit_spawn_actor_memory_reclaim_spec.spl` (interpreter outer, strict JIT inner): 3/3 PASS.
- `test/01_unit/compiler/seed/seed_jit_spawn_actor_memory_reclaim_prevention_spec.spl` on rebuilt release seed (`d24a96e7...`, `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1` and interpreter outer): 3/3 PASS (2,000 detached spawns without join RSS bound, 32 concurrent batch + double-join safety, 50x16 repeated concurrent waves RSS bound).
- Existing spawn regression specs on rebuilt release seed:
  - `test/01_unit/compiler/seed/seed_jit_spawn_caller_values_spec.spl`: 19/19 PASS.
  - `test/01_unit/compiler/seed/seed_jit_spawn_function_call_sigill_repro_spec.spl` (strict JIT): 2/2 PASS.
  - `test/01_unit/compiler/seed/seed_jit_spawn_function_call_sigill_prevention_spec.spl` (strict JIT): 3/3 PASS.
