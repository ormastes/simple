# event_scope_reclaim Feature Expert

## Role

Own the interim memory reclaim for long-running native servers: one transient
scope per event batch, the pump root kept automatically, fixed in-place
buffers, a meter. Use this skill when work touches
`src/lib/nogc_async_mut/service/event_reclaim.spl`, `byte_fifo.spl`, a server
loop that calls them, or `scripts/check/check-event-scope-module-state.shs`.

## Feature Links

- [Design, rules, measurements](../../../05_design/runtime/memory_analysis/event_scope_reclaim.md)
- [Source](../../../../src/lib/nogc_async_mut/service/) — `event_reclaim.spl`, `byte_fifo.spl`
- [Spec](../../../../test/01_unit/lib/nogc_async_mut/service/event_reclaim_spec.spl) (seed: unscoped path only)
- [Native proof](../../../../test/03_system/native_reclaim/) — `pump_reclaim_main.spl`,
  `audit_chain_scope_main.spl`, `reclaim_probe_main.spl`
- [Ownership recovery plan](../../../03_plan/language/memory_safety/nogc_ownership_recovery_plan_2026-10-19.md) — the fix that retires this

## Traps (measured on rc.78 native, 2026-12-23)

- Nothing dropped is freed without a scope; a value reachable from the root
  that is replaced, or that crosses one `event_end` and is dropped later, is
  never freed. Mutate in place, reuse slots, finish actions inside the event.
- Module-level `var`s are not reachable from the root: a value stored there
  during an event dangles (`audit_chain` did). Run the census guard with the
  entry's native-build log.
- `[0u8; n]` is a word-per-element array (8x memory, and `event_end` visits
  every element); build byte buffers by `push`.
- A store of a u64 >= 2^60 into a retained `[u64]` leaks one box per store.
- `event_end` costs about 1.7 us per live connection: scope a batch, and call
  `event_checkpoint` between events; no heap local may be live across it.
- The runtime has one scope per process: one reclaiming loop, no scope on
  worker threads.
- An out-of-range read returns 0 and continues; a write or a panic exits 1.
- The seed reports `functional == false`; only the native program proves reclaim.
- SimpleOS: sshd is kernel-linked today and the kernel stubs have no scope. For user-space payloads the real link was not performable here; a synthetic aarch64 link resolves the seven scope symbols from the C runtime, and which runtime owns arrays and the scope is unsettled (design §10).

## Changed 2026-12-23 (review fixes)

- The root must be a class object holding the `EventReclaim`; the first event runs unscoped while that is proven. Wrong root or a scope ended inside the event: the process stops (`event_reclaim: ...`, exit 1).
- `healthy()` is false after any unscoped event and while a scope is open longer than `max_open_ms`. Read it between events.
- `SIMPLE_TRANSIENT_PTRMAP=enforce|1`: `functional == false`.
- `ByteFifo` wipes what it removes and moves bytes in bulk (about 400 MB/s on rc.78).
- Traps: `[fn]` element calls crash on rc.78; an allocation failure in a constructor is SIGSEGV at address 0 (clean stop, not a use after free); `text.to_int()` as an index misbehaved natively, parse bytes instead.
- Native checks: `sh test/03_system/native_reclaim/pump_reclaim_native_test.shs <simple>` (component `event-reclaim-native`, skipped in CI until an x86_64 compiler qualifies); cases in `reclaim_misuse_main.spl`.
