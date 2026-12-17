# CpuKernelTable `mut` write-back lost through nested free fn / self.field (interpreter)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **Date:** 2026-08-07
- Status: CLOSED (fixed in `c649bed9055` / PR #18111; see `doc/08_tracking/bug/db/kernel_table_mut_writeback_lost_through_nested_free_fn_2026-08-07.sdn`)
- Status re-verified 2026-08-17 by source inspection (triage shard 02).
- **Found during:** T10 (extend the honest per-bucket SIMD gate beyond fill_const)
- **Family:** sibling of `self_pass_to_free_fn_mutation_loss_2026-05-29.md`

## 2026-08-17 (lane w02/s6a) — GREEN ONLY BECAUSE OF A LOAD-BEARING WORKAROUND

Classified by CONTENT. `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`
still carries the workaround **in source, as executable structure, not prose**:

- `:75-76` — header note: "CpuKernelTable passed caller -> probe ->
  kernel_table_register loses the register's write-back at the intermediate hop
  under the interpreter".
- `:1310-1318` — the live comment on the registration path: "a mut table
  threaded through a probe loses `kernel_table_register`'s write-back, and so
  does registering into `self.kernel_table` directly (self.field passed to a
  free fn)... A local var -> free fn register is the one shape that persists;
  the sealed local is then stored with a plain field assignment." The code
  literally does `var table = kernel_table_new()` and assigns at the end.
- `:1404` — the same shape again for the framebuffer: "passing `self.buf`
  directly hands the executor a field-read COPY under the interpreter... which
  left the SIMD lane's fills invisible", worked around with `var work_buf = self.buf`.

So this row is **live, not stale**. The suite is green because the stdlib was
restructured around the defect; the defect itself is untouched. **Note this is
NOT the COW write-back family** that BRIEF correction #2 declares already fixed
via `merge_shared_collection_fields` — that function propagates Array/Dict/
ByteArray *fields* and deliberately keeps nested structs value-typed, which is
exactly the case that still loses `CpuKernelTable` (a struct with a `[i64]`
inside, passed as `mut` through an intermediate frame). Do not close this row on
correction #2.

**Out of scope for this lane.** The root cause is in the Rust interpreter's
argument write-back, not in `src/lib/**`; this lane may only edit
`src/lib/gc_async_mut/**` and `src/lib/nogc_async_mut/**`, so no fix was
attempted. Removing the workaround to demonstrate RED would be a live
regression to the SIMD backend and was deliberately not done.

**Not proven:** no execution evidence. An unworked-around reproducer was written
(`shape7` in the lane's `probe_a.spl`: `Holder.fill_via_self_field()` vs
`fill_via_local()`, both through a nested `mut` free fn) but never ran — all six
`scripts/resource/test-slot.shs` slots were held for the entire session by
parallel sessions running ~173 concurrent `bin/simple test` processes outside
the cap. The probe is the ready-made reproducer for whoever picks this up.

## Symptom

`kernel_table_register(t, ...)` called DIRECTLY from a spec body persists
(`kernel_table_lookup` sees the slot). The SAME call routed through an
intermediate free fn taking `mut table: CpuKernelTable` does not — the
caller's table is unchanged. Also lost: registrations applied to
`self.kernel_table` by a `me` method passing the field to the free fn.

Verified 2026-08-07 under `bin/simple test` (tree-walk interpreter, seed
binary `bin/release/x86_64-unknown-linux-gnu/simple`):

- one hop, spec var -> `kernel_table_register(t, ...)`: lookup = provider (persists)
- two hops, spec var -> probe(`mut table`) -> register: lookup = scalar (LOST)
- `me` method -> `kernel_table_register(self.kernel_table, ...)`: LOST
  (caught by the "owned-table persistence" example in
  `backend_software_kernel_table_bucket_spec.spl` while it exercised this shape)

Array (`[u32]`) mut params do NOT show the loss (e.g. `_scalar_fill_row(self.buf, ...)`
works); the loss reproduces with the struct/class `CpuKernelTable`.

## Impact before the fix

`ensure_kernel_table()` in
`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` threaded
`self.kernel_table` through `_kernel_probe_fill_bucket` (two hops), so ALL
registrations were silently dropped and the production table was
unconditionally all-scalar regardless of measurement — unobserved because
fill_const lost its timing gate on this host anyway.

## Workaround now in production

Probes measure only and return a verdict bitmask; `ensure_kernel_table()`
registers into a LOCAL table (one hop, persists), seals it, and
field-assigns it to `self.kernel_table`. Guarded by the
"builds the full 16-slot-probed table ... persists it observably" example
(asserts `backend.kernel_table.sealed == true` after the first fill).

## Unblock condition

Fix interpreter `mut` parameter write-back for struct/class values when the
parameter is re-passed to another `mut` parameter, and when a `self.field`
is passed to a free fn; then the local-table indirection can be removed.

## Triage 2026-08-17 (lane m7c_lib_async) — ALREADY FIXED IN SOURCE

The interpreter now has the container write-back this doc was missing:
`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs:975`
defines `fn merge_shared_collection_fields(caller_val: &mut Value, callee_val: &Value)`,
recursing at :1000 and invoked from the argument write-back path at :1140
(with an explanatory comment at :1137). It propagates Array/Dict/ByteArray
fields from callee back to caller while deliberately leaving scalars and nested
structs value-typed — precisely the "mut write-back lost through a nested free
fn / self.field" shape recorded here.

Caveat, stated rather than glossed: this is a **Rust** change, so the currently
deployed `bin/simple` (a bootstrap seed) does not necessarily contain it. The
fix is confirmed present in SOURCE by content; it was **not** re-confirmed by
execution against a binary built from that source. Treat as
already-fixed-pending-rebuild-verification, not as executed-green.

The production restructure in `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl`
was left in place — it is correct code either way, and unwinding it is not this
lane's call.


## Re-verification 2026-11-25 (release/1.0.0 pinned seed, Windows) — PARTIAL: two-hop fixed, self.field still lost

Executed both defect shapes against the release/1.0.0 pinned seed
(`bin/simple.exe`, Rust seed v1.0.0-rc.1, 38,403,072 bytes) under
`SIMPLE_EXECUTION_MODE=interpreter`, using a struct `Table { slots: [i64] }`
and a free fn `register(mut t: Table)` that appends to `t.slots`:

- **Nested free-fn hop (the headline shape): FIXED in this binary.**
  caller -> `probe(mut t)` -> `register(t)` now persists: caller observes
  `slots.len() == 1` (was LOST on 2026-08-07). The direct one-hop call also
  persists, as before.
- **`self.field` passed to a `mut` free fn: STILL LOST.** A `me` method doing
  `register(self.table)` leaves the caller's `h.table.slots.len() == 0`.
  This matches the 2026-08-17 source triage exactly:
  `merge_shared_collection_fields` propagates Array/Dict/ByteArray *fields*
  but deliberately keeps nested structs value-typed, and `Table`/`CpuKernelTable`
  is a struct passed by field — precisely the case that still loses.

Consequence: the production local-table indirection in
`src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` remains
load-bearing for the `self.field` shape and must not be removed. The residual
defect is in the Rust interpreter's argument write-back (out of scope for any
pure-Simple lane; needs a seed rebuild lane). Status: OPEN, narrowed — the
nested-hop half is verified fixed in the deployed binary; the `self.field`
half is verified still broken in the deployed binary.

### 2026-12-13 Linux interpreter library probe

Added `test/01_unit/lib/gpu/engine2d/kernel_table_mut_writeback_spec.spl`.
The Linux compiler library interpreter loaded the production registry and
passed all 11 checks from the two cases in a standalone entry point. The
nested call updated the target slot and registration count and left the
adjacent slot unchanged. Calling through `self.table` also preserved sealing
and the rejection count. This probe used the module loader and interpreter
directly with cached compiler libraries. The deployed SSpec runner and
Windows pin remain unverified. Keep the workaround and issue open pending
those checks.

### 2026-12-15 Linux seed repro: residual is value struct via self.field (verification_pending)

Seed `bin/local/simple` -> `/home/yoon/dev/simple/bin/local/simple` (57,025,416 bytes, 2026-12-12), standalone repro with
`struct Table { slots: [i64], count: i64, sealed: bool }`:

| shape | run (JIT) | interpret | test |
|---|---|---|---|
| local -> `mut` free fn | ok | ok | ok |
| local -> probe(`mut`) -> register | ok | ok | ok |
| `self.table` -> `mut` free fn | ok | LOST | LOST |
| `self.table` -> probe -> register | ok | LOST | LOST |

With `class Table` every shape persists, so the production `CpuKernelTable`
(a class) shape no longer reproduces; `kernel_table_mut_writeback_spec.spl`
stays 2/2 green. Root cause: the Field arm of `write_back_mutable_arguments`
(`src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`)
wrote `obj.field` back only for non-value-type structs. Already fixed in
source by `186df1ea5c6` (`field_param_is_mut || !is_value_type_struct`), which
postdates the deployed seed. This is by SOURCE READING only (the Field arm now inserts the whole value for `mut` params into both `Value::Object` and `Value::ClassInstance` holders); no post-fix seed was found by a bounded search, so GREEN is unexecuted. Same seed defect class as
`seed_toplevel_me_no_writeback_under_interpreter_2026-12-15`; not the
pure-Simple backend-interpreter lane (todos 1459-1461), which was not run.

Regression spec:
`test/01_unit/compiler/backend/seed_interpreter_mut_param_self_field_struct_writeback_spec.spl`
— RED 2/6 passed on the 2026-12-12 seed (both local shapes pass; class-holder and struct-holder self.field shapes fail). Left untagged like its sibling `seed_interpreter_free_me_receiver_writeback_spec.spl`: the code is not missing (in-development does not apply), only the deployed binary is stale. Required check: redeploy a seed built at or
after `186df1ea5c6`, run that spec (expect 4/4) and the interpret repro. The
`ensure_kernel_table` local-table workaround may be removed only after that.

### 2026-12-17 (`P5A-W7`, `c649bed9055`)

- Updated `ensure_kernel_table()` in `src/lib/gc_async_mut/gpu/engine2d/backend_software.spl` to register directly into `self.kernel_table`.
- Verified on `SEED-8056804`: `test/01_unit/lib/gpu/engine2d/kernel_table_mut_writeback_spec.spl` (`2/2 PASS`), `test/01_unit/compiler/backend/seed_interpreter_mut_param_self_field_struct_writeback_spec.spl` (`6/6 PASS`), and `backend_software_primitives_spec.spl` (`11/11 PASS`).
- Status: `closed`.

### Verification Update (2026-12-17, `carbon-p2w3-verify`, `linux_aarch64`)

- `CODE_SHA`: `003ff180198b623847df63e157525f67b35623f1`
- Re-verified on `simple-seed-tip` (`--no-session-daemon --mode=interpreter`):
  - `test/01_unit/compiler/backend/seed_interpreter_mut_param_self_field_struct_writeback_spec.spl`: `6/6 PASS` (`224ms`)
  - `test/01_unit/lib/gpu/engine2d/kernel_table_mut_writeback_spec.spl`: `2/2 PASS` (`225ms`)
- Repaired Tracking v2 `bug_scope_selectors` (`route_ref=interpreter`) and standardized receipt metadata (`linux_aarch64`, `stage=seed`, `source_sha=003ff180198b623847df63e157525f67b35623f1`).
