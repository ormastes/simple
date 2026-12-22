# Event-scoped reclaim for long-running native servers

Status: interim mechanism, in use until the compiler frees uniquely owned
values itself (section 9). Module: `std.nogc_async_mut.service.event_reclaim`
and `std.nogc_async_mut.service.byte_fifo`. All figures: rc.78 pure-Simple
`native-build`, aarch64 Linux host, 2026-12-22/23, `MALLOC_PERTURB_=165`
unless noted.

## 1. Problem

Native code frees nothing it drops. Dropping 1000 values of 64 KB leaves
about 65 MB resident (baseline 1.5 MB) for every kind tried: pushed `[u8]`,
slice, text built by concatenation and interpolation, `[[u8]]`, `Dict`, class
object, closure capture, `Option` payload
(`test/03_system/native_reclaim/reclaim_probe_main.spl <kind> plain`). A
pump-like server loop (section 6) reaches 70 MB after 100000 events and
660 MB after 1000000.

## 2. Decision

Three parts, in this order of importance.

1. **One scope per event batch, with the pump root kept automatically.** The
   loop calls `event_begin` before and `event_end(meter, began, root)` after.
   Everything allocated in between is freed, except what `root` reaches;
   `event_end` keeps that itself by one trace from that one object. Services
   never call a "promote" function, so a retained value cannot be forgotten:
   if the root reaches it, it lives.
2. **Retained data is mutated in place.** A root-reachable value that is
   *replaced* is not freed (the old value stays for the life of the process),
   so queues and line buffers are `ByteFifo`s of fixed capacity and
   per-connection objects are reused slots.
3. **A meter.** `EventReclaim` counts what still accumulates, checks at start
   that the runtime's scope really frees, and reports `healthy() == false`
   when it does not, when a step failed, or when a budget is exceeded.

Rejected for now: explicit promotion per retained value (a miss is a
use-after-free on hostile input: the probe without promotion dies with
SIGBUS); explicit free at connection close (`rt_free_deep` refuses class
objects and closures, and a wrong free corrupts every other holder);
compiler drops alone (needs a compiler rebuild; section 9).

The automatic keep is a trace from one explicit root at one program point.
It must stay confined to this module and must not become a general collector.

## 3. API

```
class EventReclaim
    static fn new(budget_bytes: i64) -> EventReclaim   # outside any scope; <= 0: no budget
    me rebase()                    # restart the measurement (after pools are filled)
    fn retained_bytes() -> i64     # container buffer bytes kept since new/rebase
    fn retained_objects() -> i64   # heap objects kept since new/rebase
    fn over_budget() -> bool
    fn healthy() -> bool           # functional, not poisoned, unscoped == 0, within budget,
                                   # and no scope open longer than max_open_ms
    fields: functional, poisoned, events, unscoped, max_open_ms (60000), root_proven

fn event_begin(meter: EventReclaim) -> bool
fn event_end<T>(meter: EventReclaim, began: bool, root: T) -> bool
fn event_checkpoint<T>(meter: EventReclaim, began: bool, root: T, high_water_bytes: i64) -> bool

class ByteFifo
    static fn with_capacity(capacity: i64) -> ByteFifo
    fn len() / capacity() / free_space() -> i64
    me append(data: [u8]) -> bool                      # all or nothing
    me append_range(data: [u8], from: i64, n: i64) -> bool
    fn at(i: i64) -> u8
    fn index_of(byte: u8) -> i64
    fn peek(n: i64) -> [u8]
    me take(n: i64) -> [u8]
    me discard(n: i64) -> i64
    me clear()
```

Read `retained_*` and `healthy()` between events; inside an event the
counters include its garbage.

The first event of a meter runs without a scope. Its `event_end` (or first
`event_checkpoint`) proves, in a scope of its own and by heap counter only,
that the root reaches the meter; from then on events are scoped. That first
event is not counted in `unscoped`.

`ByteFifo` moves bytes in bulk (`write_span`, `fill_span`, slice) and
overwrites with zero whatever `take`, `discard` and `clear` remove: every
position outside the live range is zero at all times (it never compacts, so
there is no stale tail). `peek` and `take` return copies the caller owns and
must wipe if they hold a secret. rc.78 native, 64 MB through a 64 KB queue in
4 KB blocks, wipe included: append+discard 407 MB/s, append+take 390 MB/s
(per-byte loops: 12 and 7 MB/s; without the wipe they were 20 and 10 MB/s).
`at` and `index_of` are still per byte. A faster path would need one runtime
function that copies between two byte arrays with wrap-around; not added.

## 4. Safety argument and its limits

Every failure the module can see either leaves memory allocated or stops the
process. It frees memory that is still in use only through the five holes
listed after the table, none of which it can see, and never when: the root
is a class object holding the meter, nothing inside the event ends the
scope, and `SIMPLE_TRANSIENT_PTRMAP` is not `enforce`.

| Situation | Result |
|---|---|
| root is an int, a text, a closure, or an object that does not reach the meter | process stops at the first `event_end`, before any scope of that meter has freed anything |
| the scope open at `event_end`/`event_checkpoint` is not the one `event_begin` opened (a callee ended or replaced it) | process stops: values of the event may already be freed and nothing can be trusted |
| `SIMPLE_TRANSIENT_PTRMAP=enforce` or `1` in the environment (a mode set later through `spl_transient_ptrmap_mode_v1` is not seen) | `functional == false`: the keep walk would skip words declared scalar, which the runtime says may hold allocations (`rt_ptrmap.h`). No wrong free was observed with it (pump, shapes, u64, kdf, closure field), so this is a refusal on the runtime's own statement, not on a reproduced fault |
| any event ran unscoped | `healthy() == false` from then on |
| a scope open longer than `max_open_ms` | `healthy() == false` until it ends |
| scope already open on this thread (nested), or held by another thread | event runs unscoped, `unscoped` + 1: leak |
| pause, keep or end fails | meter poisoned, scope left as it is, all later events unscoped: leak |
| `event_end` called without a scope | poisoned, nothing freed |
| runtime scope is a stub or cannot be measured | `functional == false`, no scope is ever opened, `healthy() == false` |
| `event_end` skipped | scope stays open: everything since is kept: leak |

A library that opens its own scope inside an event gets `false` from its
`begin` and must then not call `end`. `sha256_text` does this today.
Argon2id opens a scope only once PR 19702 lands; until then it is not a
scope user, and what follows was measured with a model of its shape, not
with the library. Measured with the Argon2id shape (tag allocated before the inner scope, 74
blocks inside): inner begin false in 12 of 12 nested logins, outer scope
still open afterwards, 0 wrong tag bytes, and peak RSS equal to the
un-nested run (615 MB in both, because `[0u8; n]` costs 8 bytes per element,
section 10), so the working memory is released at each event's end, not
accumulated.

What this does NOT protect, and how each hole is covered:

1. **Module-level state.** A module `var`, or a module `val` holding an
   array, dict or object, is not reachable from the root. Storing an
   event-allocated value in it leaves a dangling pointer. Example:
   `audit_chain_append` ended with `_audit_chain_last_hash = hash`
   (`test/03_system/native_reclaim/audit_chain_scope_main.spl`: 200 appends
   verify as 200 without a scope and as a chain break with one, while the
   file still has 200 lines).
   Guard: `scripts/check/check-event-scope-module-state.shs --entry <service
   entry> --build-log <its native-build log>` lists every such declaration in
   the binary's units and fails on any not in the entry's reviewed list
   (`<entry>.module_state_reviewed.txt`, one reason per line). A declaration
   may be reviewed only when events of that service never store
   event-allocated memory in it. It flags `_audit_chain_last_hash`.
   Wiring: `--registered` scans every entry of
   `config/check/event_scope_entries.txt` from source (no build log; the
   textual closure was a superset of the native unit list in three builds:
   89/79, 127/97, 153/125 files). A program with `fn main` that imports a
   `marker` module directly and is not registered fails; a server that
   reaches this module only through a pump is not seen until the pump's
   module is added as a marker (do that when the pump integrates). The
   audit_chain program is registered as `negative` and must keep failing. It runs in the extended CI job
   (`code-idiom-gates.yml`, every push to main and release, and `ci:full`
   PRs) and as advisory push row `push-event-scope-module-state`
   (`MUST_CHECK_ADVISORY=1`). Both report and neither blocks a merge: the
   extended job is not a required check. It cannot run in the required `fast-gates` job,
   whose sparse checkout has no `src/lib`, and takes ~20 s, over the push
   budget. No lane keeps native build logs, so `--build-log` stays a manual
   cross-check. A new server adds one `entry` line and its reviewed list.
2. **Values returned past `event_end`.** The bracketed function returns an
   `i64`; error text goes into a field of the root.
3. **Values handed to another thread** or stored behind an extern handle.
   Not detectable here. Do not do it from inside an event.
4. **A different root later.** The root is proven once. Passing another
   object to a later `event_end` is not detected. A closure as the root is
   refused: its captures are not followed when it is passed as a generic
   argument (measured: a closure over the pump fails the proof, cases
   `closure_whole`, `closure_part`), while a closure stored in a field of the
   root keeps its captures (`closure_field`, 200 events, 0 wrong). Measured,
   not explained: the lowering of a closure passed as a generic argument was
   not examined. The proof stops the process either way.
5. **Caches inside the C runtime.** Not checked statically. Evidence only:
   1000000 events with `MALLOC_PERTURB_=165` (freed memory is overwritten)
   ran with no wrong byte.

Native specs for services run with `MALLOC_PERTURB_=165`: the escape case
(`pump_reclaim_main escape`, a value kept by an object the root does not
reach) then loses its data in most of 200 events (168 and 180 in two runs)
instead of appearing to work.

6. **Other code on the event loop's thread.** A timer callback, a task or a
   signal-driven handler that runs on that thread between `event_begin` and
   `event_end` allocates into the event's scope. Whatever it keeps must hang
   off the root too.
7. **`event_checkpoint`.** It frees like `event_end`, in the middle of a
   batch. No heap-valued local may be live across it; the function that calls
   it holds scalars only.
8. **The I/O driver's native side.** If a driver hands an event-allocated
   buffer to native code that keeps the pointer past the event, it dangles.
   The Simple-side tables of `IoDriver` hang off the pump; its native side was
   not inspected here. Lane L1's acceptance is its own pump test under
   `MALLOC_PERTURB_=165`.

A panic inside a scope (`pump_reclaim_main panic`) prints `PANIC: ...`,
writes a crash report and exits with status 1: the process ends, nothing is
left half-freed. On rc.78 an out-of-range WRITE stops the program the same
way (`array index out of bounds`), but an out-of-range READ returns 0 and the
program continues (`pump_reclaim_main oob`): servers must check lengths of
hostile input themselves.

Runtime caches, by reading `src/runtime/runtime_native.c`: the short-string
cache allocates its entries with the persistent allocator, and the codepoint
count cache lives in the string's own header, so neither can point at freed
event memory. The rc.78 binary's runtime was not diffed against that source.

## 5. Rules for service authors

1. One event loop per process owns the `EventReclaim`. `event_begin` is the
   first and `event_end` the last statement of one wrapper function; the
   function between them returns `i64`.
2. Everything that outlives an event hangs off the root object passed to
   `event_end`. No module-level `var` is written during an event.
3. Long-lived containers are mutated in place: `push`, `pop`, index
   assignment, swap-remove, `ByteFifo`. Never `q = q[1:]`, never a rebuilt
   filtered list, never `field = new_array`.
4. Per-connection objects (connection record, session object, its closures,
   its buffers) are created once per slot and reset on open.
   Anything that crosses even one `event_end` and is dropped later stays
   allocated: a list of pending actions or blocks carried to the next event
   leaks every element (measured: 71 objects and 5.2 KB per connection cycle
   when three actions per session were queued across one event). Finish an
   event's actions inside the event; copy bytes that must wait into a
   `ByteFifo`.
5. A text field of retained state leaks its old value on every assignment
   (about 67 bytes for a 40 byte text). Keep per-request text out of retained
   state; store names as bytes in a fixed buffer.
6. A `[u64]` that outlives the event leaks one heap box for every store of a
   value >= 2^60 (8 boxes per event in the test, 340 bytes per event). Keep
   hash and cipher state in event-local arrays, or split words into halves.
7. Build byte buffers by `push`, not `[0u8; n]` (8 bytes per element, and
   `event_end` then visits every element: 7.5 ms per event instead of 0.1 ms
   with 64 connections of 8 KB).
8. Do not bind an inner array to a local (`val x = obj.rows[i]` copies it:
   2.3 s and 517 MB for 1000 x 64 KB, measured by lane L1). Pass it as an
   argument or slice it.
9. No array of closures (`[fn(..) -> ..]`): calling an element crashes on
   rc.78, with or without a scope
   (`native_fn_array_element_call_crashes_rc78_2026-12-23`). A closure in a
   class field works.
10. Nothing inside an event ends or replaces the scope, blocks on a peer, or
   runs longer than `max_open_ms`. Set `max_open_ms` above the poll timeout
   if the pump polls inside a batch scope.
11. If `not meter.healthy()` at start: refuse to run as a long-lived server.
   Later: stop accepting, drain, exit for the supervisor to restart. State
   that must survive the restart (login throttle, audit chain position) is on
   disk before the exit.

### Pump integration (lane L1)

The root passed to `event_end` is the pump itself and must hold the meter in
a field, or the process stops at the first `event_end`. The first
`run_once` runs unscoped while that is proven.

`ServicePump` gains `reclaim: EventReclaim` (created in `ServicePump.new`,
before any scope; `rebase()` once the slots are filled), `run_error: text`
and `batch_began: bool`.

```
me run_once(max_events: i64, timeout_ms: i64) -> Result<i64, text>:
    self.batch_began = event_begin(self.reclaim)
    val code = self._run_once_scoped(max_events, timeout_ms)   # i64; < 0: text is in self.run_error
    event_end(self.reclaim, self.batch_began, self)
    if code < 0:
        return Err(self.run_error)       # built after event_end, from a root field
    Ok(code)

# inside _run_once_scoped, the completion loop holds scalars only:
    var i = 0
    while i < count:
        self._complete(i, now)
        self._perform(now)
        self.batch_began = event_checkpoint(self.reclaim, self.batch_began, self, 8388608)
        i = i + 1
```

`_complete`/`_perform` must not leave a heap value in a local of
`_run_once_scoped` across the checkpoint (index into `self` again instead).
The 8 MB mark ends the scope after a key derivation, so a batch never holds
more than one. `run_until_drained` checks `self.reclaim.healthy()` each turn
and calls `begin_drain()` when it is false; `ServicePump.new` refuses to
serve when it is false from the start.

To bring the per-connection leak to zero the pump keeps slots, not objects:

- `PumpConn`, `PumpSocket` and the `SvcSession` (its closures and session
  object) are created once per slot index, up to `max_connections`, and
  reused; `new_session` becomes `fn(slot: i64) -> SvcSession` and `on_open`
  resets the session's state. A free list of slot indexes is an `[i64]` used
  with `push`/`pop`.
- `chunks: [[u8]]` and `held: [u8]` become `ByteFifo`s owned by the slot
  (send queue sized by the service limit; a full queue is backpressure).
- `peer_addr`, `host`, `principal`, `close_reason` are bytes in fixed slot
  buffers (or are passed to the handlers as event-local text and not kept).
- `[PumpOp]`/`[SvcAction]` lists are consumed in the event that produced
  them.

## 6. Measurements

Proof program: `test/03_system/native_reclaim/pump_reclaim_main.spl`
(open, receive in pieces, parse with text/split/Dict, queue, send, close;
every byte of every stream verified; names and closures checked at close).
The `shapes` case keeps lane L1's shapes instead (a struct of function values
per session, an enum with array and text payloads, `[text]`, optional
fields, a `me` wrapper passing `self`): 400056 scoped events, 0 errors.
64 connection slots, 8 KB send queue each, 5 % closes.

| events | no scope: RSS | scope per event: RSS | scope per 64 events: RSS |
|---|---|---|---|
| 10000 | 8.2 MB | 1884 KB | - |
| 100000 | 69.6 MB | 1912 KB | 2060 KB |
| 1000000 | 659.5 MB | 1912 KB | 2060 KB |

0 errors, 0 unscoped events, meter not poisoned, 0 retained container bytes
and 1 retained object in every scoped run (47757 closes, 120252 requests in
the 1000000 run).

Cost: `event_end` walks everything the root reaches (byte buffers are not
entered). 20000 events, each connection holding a 64 KB queue:

| live connections | no scope | scope per event | scope per 64 events |
|---|---|---|---|
| 1 | 31 us/event | 58 us | 42 us |
| 100 | 31 us | 174 us | 34 us |
| 1000 | 29 us | 1735 us | 55 us |

About 1.7 us per live connection per `event_end`. So the pump scopes a whole
`run_once` batch and uses `event_checkpoint` to bound what one batch holds;
one `event_end` at 1000 connections is a 1.7 ms pause.

## 7. What still leaks, and the budget

| Cause | Rate |
|---|---|
| retained state per the rules above | 0 (1 object over 1000000 events) |
| connection objects created per accept instead of reused | buffer capacity + about 0.6 KB per connection (8.9 KB with an 8 KB queue, 1.15 KB with 256 byte queues) |
| text field replaced per request | about 67 bytes per request |
| `[u64]` store >= 2^60 into retained state | about 42 bytes per store |
| replaced result stored in the root (a 32 byte tag) | about 260 bytes per event |
| session struct of closures, state object and two texts created per accept (lane L1's shape today) | about 0.6 KB per connection, plus its buffers |
| actions or blocks queued across an event and then dropped | their full size, per request |
| event run unscoped (nested, other thread, poisoned) | everything it allocates |

Without slot reuse, 1000 connections per second with 64 KB buffers is 65 MB
per second (a 256 MB budget lasts 4 seconds); with no per-connection buffers
about 0.6 MB per second (7 minutes); with slot reuse and the rules above, 0. An attacker can open and close connections
cheaply, so the budget is a safety net only: slot reuse is required, and the
budget should sit far above anything rule-following code retains.

### Can a client make the meter unhealthy?

`healthy()` stays false after one unscoped event, so every cause matters.

| Cause of an unscoped event or a poisoned meter | Reachable by a client? |
|---|---|
| another thread holds the scope when `event_begin` runs (a password check, hash or any scope user on a worker thread) | yes, at will, if such a thread exists. Avoid: section 8, one thread |
| a scope left open on the pump thread between events (a library that returns on an error path without ending the scope it opened) | only during the first, unscoped event, or in code that runs between events; later events own the scope and libraries get `false`. Avoid: no scope users outside events after start |
| `event_end` skipped (early return, `?`, or a panic caught above the wrapper) | yes, if any input makes the wrapper leave early. Avoid: rule 1, one wrapper, body returns `i64` |
| keep step fails for lack of memory (poisoned) | only by exhausting memory, which the budget and connection limits bound |
| budget exceeded | yes, by design, at the rates of section 7 |
| a scope open longer than `max_open_ms` | not permanent. Yes if a handler blocks on a peer inside an event. Read `healthy()` between events, where this term is always false |
| a library on a request path calls scope `end` after its own `begin` returned false, or opens and ends a second scope | yes, at will: the process STOPS at the next `event_end` (rule 4). Audit every scope user a request can reach (`sha256_text` today; Argon2id once PR 19702 lands): `end` only when its own `begin` returned true, on every path |
| handler opens its own scope inside an event; nested Argon2id; timers | no: the inner `begin` returns false and the meter is untouched; timers run as events |

On a single-threaded pump that follows rule 1, no request content makes an
event unscoped.

### Memory running out

A failed allocation never frees anything in use, but it does not always
stop the process. Two sweeps under an address-space limit (58 runs by the
reviewer, 262 by this lane, freed memory overwritten with 0xA5) ended as
follows: correct data; `PANIC: text concat: allocation failed` or
`registration failed`; SIGSEGV at address 0 (19 runs); `array index out of
bounds: index is 0 but length is 0` (22 runs); the loader unable to map
libc (4 runs).

- SIGSEGV: 19 further crashes caught under a debugger all stop on the first
  field store after `rt_alloc` returned null in a constructor
  (`native_rt_alloc_null_unchecked_before_field_store_rc78_2026-12-23`,
  reproducer `rc78_array_repro_main oom`). A stale pointer would fault at
  0xa5a5..., and none did.
- Index trap: a failed `[0u8; n]` returns an EMPTY array and a failed growth
  DROPS the pushed element, both silently
  (`native_array_alloc_failure_silent_short_array_rc78_2026-12-23`,
  reproducers `oomzeros`, `oomgrow`). A store by index then traps; code that
  only pushes continues with truncated data. This is wrong data without a
  stop, independent of the scope, and a server near its memory limit is
  exposed to it until the runtime stops on these paths. Keep the process
  well under its limit (budget, connection cap) and check the length of
  security-relevant buffers after building them.
- If the keep step itself fails, the meter is poisoned and the scope is
  never ended, so a partly kept graph is not freed. This is by construction;
  no sweep run reached that state.

## 8. Threads

The runtime has one scope per process, owned by one thread. While another
thread holds it, `begin` fails everywhere else and that work leaks; a key
derivation on a worker thread then keeps its whole working memory. Objects
allocated by other threads while a scope is open are not part of it.

Rule: one reclaiming event loop per process. A threaded server (HttpServer
workers) gets no reclaim on its workers today; run such services as one
event loop, or one process per worker. Never open a scope on a worker
"to help": it disables the main loop's reclaim while it is held.

## 9. Language-level fix (compiler)

The scope is a substitute for drops. The plan is
`doc/03_plan/language/memory_safety/nogc_ownership_recovery_plan_2026-10-19.md`
(AC-DROP-01..03, AC-CONT-02): unique owner by default, cleaned exactly once
at reassignment, scope end and error paths.

Tracked (each `doc/08_tracking/bug/db/<id>.sdn`, reproducer
`test/03_system/native_reclaim/rc78_array_repro_main.spl <case>`):
`native_dropped_array_never_freed_rc78_2026-12-23` (drop),
`native_array_element_bind_copies_and_leaks_2026-12-23` (bind),
`native_u8_array_repeat_literal_word_per_element_2026-12-23` (zeros),
`native_u64_array_store_ge_2pow60_leaks_box_2026-12-23` (u64box),
`native_if_expr_u8_array_widens_and_copies_2026-12-23` (ifexpr),
`native_u8_array_oob_read_returns_zero_2026-12-23` (oob: the read stays
inside the array and yields 0; no neighbouring byte in 139991 probes).

First step, same shape as the existing text pass
`src/compiler/50.mir/array_move/text_accum_release_v1.spl` (per function, on
finished MIR, proves a local is the only holder of each value it holds):

- New pass `src/compiler/50.mir/array_move/array_local_release_v1.spl`:
  a `LocalKind.Var`/temp local of array type whose every value comes from a
  fresh-allocation call (`rt_array_new*`, `rt_byte_array_new`, `rt_slice`, a
  callee proven to return a fresh array) and that never escapes (not stored,
  captured, returned, or passed to a callee that keeps it) gets
  `rt_array_free` before each overwrite and at each function exit.
- Then: fields (`self.line = []` releases the old value when the object is
  the sole holder), container element removal (AC-CONT-02), objects and
  closures, and the known copy in
  `doc/08_tracking/bug/2026-11-24_native_struct_array_field_read_leaks_copy.md`
  (binding an inner array copies it).
- First failing spec: `test/01_unit/compiler/50.mir/array_local_release_spec.spl`
  asserting the release call in the MIR of
  `fn f(n: i64) -> i64: pushed(n).len()` and of a loop-local slice; native
  acceptance: `array_free_main local` and `slice` at baseline RSS (today
  65 MB against 1.5 MB).
- Also for the compiler lane: `[0u8; n]` builds a word-per-element array; a
  store of a u64 >= 2^60 into `[u64]` allocates a box; an out-of-range read
  returns 0.

When drops exist, `event_begin`/`event_end` become no-ops behind the same API
and the trace disappears; the rules of section 5 stay valid.

## 10. SimpleOS

This section stands on its own: it is the brief for a lane in `simple-os`.

**What a service needs.** A long-running service wraps each event in
`std.nogc_async_mut.service.event_reclaim` (section 3). That module calls
seven runtime symbols: `rt_transient_array_scope_begin`, `_pause`, `_end`,
`_state_v1`, `rt_transient_heap_promote`, `rt_heap_aux_live_bytes` and
`rt_heap_registry_count`. `EventReclaim.new` proves at start-up that a scope
really frees (allocate 64 KB inside a scope, end it, read the counters) and
sets `functional`; a service must refuse to run long-lived when
`healthy()` is false.

**Two link environments.** Today's sshd is in the second one: it is imported
by the kernel entries `arch/x86_64/ssh_live_entry.spl`,
`ssh_ring3_entry.spl` and the riscv64 `ssh_live_entry.spl` (simple-os
26466c0), so the services this design is for have no scope at all today.

*User-space payloads* (`scripts/os/build_simpleos_servers_payload.shs`: Simple
objects + `libsimpleos_all.a` = SimpleOS libc + the hosted C runtime
`src/runtime/runtime_native.c` cross-compiled + the pure-Simple simple-core
objects). **The real link could not be performed on this host**: no
simple-core archive exists here, and the sysroot script fails (below). A
synthetic link was done instead, aarch64, simple release/1.0.0 at
c8350b708a6, 2026-12-23: `test/03_system/native_reclaim/simpleos_link_probe_main.spl`
compiled by rc.78 `native-build --backend llvm --target
aarch64-unknown-simpleos` (5 objects), linked with `ld.lld` against `crt0.o`,
`libsimpleos_c.a` and the sysroot script's C runtime object list, **without
simple-core**, with `--allow-multiple-definition` (`spl_bits_to_f64` is in
both libc and `runtime_memory.o`). It shows:

- the seven symbols resolve from `runtime_native.o`;
- (measured before the 2026-12-23 fixes; the module now also imports a monotonic clock and `env_get_nilable`, whose SimpleOS linkage was not re-measured) nine symbols of the module's import closure do not resolve:
  `rt_thread_free`, `rt_thread_id`, `rt_thread_is_done`,
  `rt_thread_local_get/new/set`, `rt_thread_spawn_isolated`,
  `rt_thread_spawn_isolated_with_args` (through
  `std.nogc_sync_mut.sffi.concurrent`, which `sffi/transient.spl` imports for
  two atomics) and `rt_is_interpreter_runtime` (through `sffi/host_heap.spl`).
  By source grep, not link, simple-core defines them (`core_thread.spl`,
  `core_process.spl`);
- 33 more are undefined from the C runtime objects themselves, whatever the
  service imports: sockets (`send`, `sendto`, `recv`, `recvfrom`,
  `getaddrinfo`, `freeaddrinfo`, `getpeername`, `getsockname`, `getsockopt`,
  `inet_ntop`, `inet_pton`), nine `rt_process_*`, four `rt_simd_has_*`,
  `sscanf`, `fchmod`, `main`, `_exit`, and the five `*at` file calls that the
  shim below declared (`openat`, `mkdirat`, `fstatat`, `renameat`,
  `unlinkat`).

**Not established, and the first thing to settle:** which runtime owns the
scope in a real payload. `libsimpleos_all.a` holds both `runtime_native.o` and
the simple-core objects; the payload script requires exactly one owner of
`rt_array_data_ptr` in the simple-core archive, so arrays are likely
simple-core's. simple-core has its own `rt_transient_*`
(`src/runtime/simple_core/core_memory.spl:838`) and no
`rt_heap_aux_live_bytes` (grep). A C scope over simple-core arrays would tag
nothing; duplicate definitions may fail the link or resolve by archive order.
If the scope and the arrays have different owners, the start-up probe reports
`functional == false` and the service refuses long-lived mode, which is the
safe outcome, but nothing here has run.

Before the link, the build stops twice on this host: cranelift is refused for
the target (`BUILD-MODE-E-CAPABILITY ... pass --backend=llvm`), and
`scripts/os/simpleos-sysroot-aarch64.shs` fails because `runtime_native.c`
does not compile against the SimpleOS libc (15 errors: `openat`, `mkdirat`,
`fstatat`, `renameat`, `unlinkat`, `O_DIRECTORY`, `AT_SYMLINK_NOFOLLOW`,
lines 22621-22934) and `runtime_pool.c` does not either (`Dl_info`; left out
of the synthetic link). Neither is about this module; both block every
aarch64 user-space payload at this base.

*Kernel-linked code* links per-architecture stubs and has no working scope
(simple-os 26466c0, read from source, not linked): x86_64
`examples/simple_os/arch/x86_64/boot/baremetal_stubs.c:11025` and arm64
`kernel/arch/arm64/text_runtime_shims.spl:239` return false from begin;
riscv64 `examples/simple_os/arch/riscv64/boot/baremetal_runtime_core.inc.c:2177`
returns true from every call and frees nothing (bump allocator). None defines
the two heap counters; x86_64 and arm64 define neither pause nor promote, so
a kernel-linked service importing this module should fail to link there.

**Work, in order.**

0. Decide where sshd/ftpd/ssod run long-lived: as a user-space payload
   (steps 1-3) or kernel-linked (step 4). Then settle one owner for arrays
   and the scope in that environment (C runtime or simple-core, not both),
   with the two counters in the same owner.
1. Make the aarch64 sysroot build again (the `*at` file calls and `Dl_info`
   for `__simpleos__`), build simple-core for the target, and link
   `simpleos_link_probe_main.spl` with the real payload recipe. Acceptance:
   zero undefined symbols and one definition of each of the seven, on all
   three architectures.
2. First failing test: boot that probe under the real-firmware lane
   (`.claude/rules/board-runnable.md`) and require exit 0, i.e.
   `EventReclaim.new(...).healthy()`. Then `reclaim_probe_main` cases
   `bytes`, `text`, `dict`, `obj`, `closure` with a flat heap high-water mark,
   and `queue` with correct data.
3. If the probe reports non-functional: fix the allocator or thread-local
   path under the hosted scope, not the wrapper. Pick one owner for the scope
   symbols (C or the simple-core twin) and give the twin the two counters.
4. Kernel-linked services, only if one must run long-lived in the kernel:
   honest stubs for all seven symbols first (begin false, counters 0), so the
   code links and the meter reports non-functional, including on riscv64
   where "always true" currently lies. A real kernel scope needs a heap that
   can free and this contract, per thread of the owning task:
   - `begin`: false if a scope is open on this thread or owned by another;
     afterwards this thread's allocations are tagged with the scope;
   - `pause`: allocations are permanent again; `state_v1`: 0/1/2;
   - `promote(value)`: clears the tag on every tagged object reachable from
     `value` (arrays, dicts, enum payloads, closure captures, struct blocks),
     walking through untagged objects too since there is no write barrier;
     false, changing nothing, on an object it cannot classify;
   - `end`: frees every object still tagged; false if no scope is open here;
   - allocations of other threads and of interrupt context are never tagged.
   The hosted version is about 600 lines of `runtime_native.c`; one shared
   file for the three architectures, with a Simple twin per
   `doc/07_guide/os/hal/pure_simple_hal.md`.

## 11. Reproducing

```
SIMPLE_CACHE_SCOPE=<lane> SIMPLE_BOOTSTRAP=1 systemd-run --user --scope -q -p MemoryMax=10G \
  <rc.78>/bin/simple native-build --source src/lib --entry-closure \
  --entry test/03_system/native_reclaim/pump_reclaim_main.spl -o <out> > <out>.log 2>&1
MALLOC_PERTURB_=165 /usr/bin/time -v <out> pump 100000 64 8192 5 1 0 1 1    # scope per event
MALLOC_PERTURB_=165 /usr/bin/time -v <out> pump 1000000 64 8192 5 1 0 1 64  # scope per 64 events
/usr/bin/time -v <out> pump 100000 64 8192 5 1 0 0 1                        # no scope
<out> kdf 12 1 ; <out> kdf 12 2 ; <out> misuse ; <out> u64 20000 1          # exit 0
<out> escape                                                               # exit 3: data lost
sh scripts/check/check-event-scope-module-state.shs --registered
sh scripts/check/check-event-scope-module-state.shs \
  --entry test/03_system/native_reclaim/pump_reclaim_main.spl --build-log <out>.log
<rc78_array_repro_main binary> drop|bind|zeros|ifexpr|u64box|oob|fnarray field   # bug records of 2026-12-23
(ulimit -v 65536; <rc78_array_repro_main binary> oom)                      # SIGSEGV at address 0
<reclaim_misuse_main binary> <case>                                        # cases in its header
```

Seed (interim): `simple test test/01_unit/lib/nogc_async_mut/service/event_reclaim_spec.spl`.
On the seed the start-up probe reports `functional == false` (its heap counter
does not move), so the spec exercises the unscoped path there; the reclaiming
path, the nesting behaviour and every figure above are proven only by the
native programs. `sh test/03_system/native_reclaim/pump_reclaim_native_test.shs
<simple>` builds and runs them (100000 events inside 32 MB of address space,
a control without a scope that must not fit, every misuse case). It is the
component `event-reclaim-native` in `config/ci/components.sdn`; that
workflow reports "skipped, not passed" until a proven x86_64 compiler
qualifies, so today it runs only by hand (rc.78 aarch64: PASS).
