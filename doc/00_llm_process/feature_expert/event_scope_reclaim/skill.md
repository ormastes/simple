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

## ServicePump integration (2026-12-23)

`std.nogc_async_mut.net_service.pump.ServicePump.run_once` is one event with
the pump as root; no other code ends or checkpoints that scope (exit list item
10 in `test/03_system/net_service/net_service_exit.shs` pins it, because a
generic root has no identity `event_end` could compare natively).

- A scope that ends in the middle of a round keeps everything the driver still
  holds. Results that nobody has read yet must leave the driver first
  (`_stash_unread`), or their blocks are never freed. Proof:
  `test/03_system/net_service/net_service_budget.shs`.
- `val kept = self.block` and then freeing `kept` leaves the block: give the field
  itself to `heap_release_sole_u8_array`, then assign `[]`.
- The wait for readiness runs before `event_begin` (`IoDriver.wait_ready`,
  allocates nothing); inside the scope the driver is polled with timeout 0.
- Connections are slots that are reused: queues are `ByteFifo`, peer and
  principal are byte buffers rewritten in place, sessions are created once per
  slot and reset in `on_open`.
- Measured natively on rc.78 (default build): 10002 connections with resets,
  RSS 5100 -> 5168 kB; 64 MiB mirror x5 and one million one-byte reads, RSS
  3504 kB throughout; before the scope a 64 MiB transfer added 135 MB each time.
- Traps met: a guard `marker` matched by its last path segment (`pump`) hit
  unrelated programs, it now matches by module path; a wait placed before the
  scope must return at once when the core has queued requests, or a drain keeps
  its listeners open while every peer is slow; a test that runs longer than the
  pre-login deadline is closed by it.
- Cost: `Send` copies into the slot queue, the write slices the span out of it,
  and sent bytes are wiped: 264 MiB/s download instead of about 500.

## Selective keep at the end of an event (2026-12-23)

`event_end(meter, began, root)` walks everything the root reaches, old
objects too: per echo 3.6 ms beside 250 idle connections (rc.78 default).
A server with many long-lived parts ends its scope in three steps instead:

```simple
if event_end_start(meter, began, root):      # pauses; proves the root once
    event_end_keep(meter, part)              # one call per part that changed
    event_end_finish(meter)
```

Rules, each one found the hard way:

- `event_end_keep` takes a class object or an array. For a number, a text or
  a closure the runtime answers success and keeps nothing: put such a value
  in a field of a kept object, never keep it alone.
- Every part an event may have changed must be kept: mark at the one place
  where the part is looked up for writing (`PumpCore.slot_of`), clear the
  marks after the keeps, and keep everything in an event that created a part.
- Nothing may be allocated between start and finish.
- A part must not reach the whole (a session closure that captures the pump
  makes every slot reach every other slot).
- What is long-lived and grows with the number of connections is a byte
  table changed in place (`[u8]` is not scanned by the keep) or numbers in
  the part itself: `AuthThrottle`, `WaitRows`, the socket numbers of a slot.
- A table that a poll scans grows the cost per event even when nobody walks
  it: `IoDriver` looks only at the rows of ready descriptors.
  The due times of the connections are such a table: `PumpCore.due_floor` is
  a time before which none is due, touched slots fold in earlier times only,
  and all are looked at when it is reached. rc.78 `--release`, median of 3,
  per echo beside 250 / 1,000 / 5,000 idle connections: 28 / 40 / 52 us
  (fresh 44 / 49 / 50); before: 93 / 233 / 784. A method that changes a due
  time must take its slot from `slot_of`, or the deadline comes late.
- Data of a kept object that is REPLACED stays allocated for ever (21.9 KB per
  event for 20 arrays of 1 KB; `test/03_system/net_service/replace_cost_main.spl`).
  Change in place, or use the table of fixed bytes
  `std.nogc_async_mut.net_service.kept_table` (proof: `net_service/kept_table.shs`).
- Measure with `test/03_system/net_service/net_service_cost.shs` (server CPU
  per echo: fresh, beside N idle connections, after they left; limit 1.5).

## Password workers (2026-12-23)

`net_service/password_pool.spl` is a field of the pump and is kept as one part.
It must not know the pump or a session. It is walked only in batches that set its
`used` flag (an idle pool cost 60 us per event before). A worker process has one
event scope per check, with a root of its own. What the service's function for late
answers changes is kept through `core.late`, in the batches that called it. In the interpreter an array inside an
enum payload is a copy, so only the native proof
(`test/03_system/net_service/password_pool.shs`) shows that the session's
password buffer is wiped.

### What a connection slot costs, and the check that is still missing (2026-12-23)

- A slot and its session live as long as the server: what a session
  constructor allocates is paid `max_connections` times and never returned.
  The echo test server builds a 512 KB block per slot (40 ms CPU per new slot
  in the default build, 2.5 GB at 5,000 slots): fine for a test, a fault in a
  service. Large buffers belong to a small shared set that is lent for the
  time of a transfer, not to each slot; a slot holds its queues
  (`max_send_queue_bytes` and the receive buffer, both allocated once) and
  numbers.
- A zeroed byte block without a loop: `bytes_zeroed(n)` in
  `std.nogc_sync_mut.sffi.dynamic` (one runtime call; the push loop costs
  about 80 ns per byte in the default build).
- Present state of the rule "no session reaches the pump, every changed part
  is kept": it is tested from outside only, by
  `test/03_system/net_service/net_service_cost.shs` per service (ratio at
  most 1.5 beside idle connections and after them) and by runs with
  `MALLOC_PERTURB_` and `SIMPLE_NET_SERVICE_FULL_KEEP=1` as the comparison.
  The keep list in `ServicePump._end_scope` is by hand: a new array field of
  the pump that is not added there is freed silently. The check that would
  catch it (the full walk after the selective keeps, counting what the scope
  still owns) needs the runtime function `rt_transient_heap_promote_count_v1`,
  which is written but waits for the compiler rebuild after the next one.
