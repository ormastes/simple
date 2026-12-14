# File-worker slot 1 starts mid deps-first order: importers lowered before providers are sealed

- **Status:** fix-implemented-verification-pending
- **Found:** 2026-12-14, Stage 2 compiler-test matrix at release/1.0.0 `3fcfaa2`
- **Component:** `src/compiler/80.driver/driver_worker_surface_closure_v1.spl`
  (`_worker_unit_pick_cursor_read_slot_v1`, `worker_unit_pick_v1`)

## Symptom

The matrix's file-worker build of the full compiler (2-slot pool, batch 64)
never finished:

- Owner `1/2@0` ran 4 units in the time owner `0/2` ran about 40. Its first
  unit's MIR started 48 min in, against about 11 min for owner 0.
- Its fifth unit passed the 7,200 s unit cap and was killed
  (`unit exit=-2 crash=true hir_claimed=46`), then `status=BLOCKED claimed=256`.
- 1,335 interface-HIR misses in the run, all `reason=no-sidecar`.
- 142 of the 255 `80.driver` files were lowered inline 2 to 8 times, at up to
  about 74 s per file.

## Cause

`worker_unit_pick_order_v1` orders rows deps-first, so a row is picked only
after the rows it imports. But each pool slot began its first pick at
`(slot * total) / workers`. Slot 1 therefore started in the middle of the
order and picked importers whose providers, the first half of the order, had
not been picked or sealed. With no `.hirkey` sidecar, each of its units lowered
that deep provider closure inline. A unit waits at most 60 s in total for
providers (`SIMPLE_UNIT_IMPORT_IFACE_WAIT_MS`); here the providers had not even
been picked, so the wait could not help.

The disjoint stride (`e0aea49c8e9`) existed to avoid pick contention. It did
that, but it gave up the deps-first property the pick order exists for.

## Fix

The fix changes pick order only; what each file compiles to is unchanged.

- Slot `s` now starts at batch window `s` (`slot * batch`), so the pool's first
  picks are the first `workers * batch` rows of the deps-first order.
- After a pick, a slot's cursor skips its peers' windows of the same band
  (`+ (workers - 1) * batch`). In lockstep, picks stay disjoint (no
  collisions); out of lockstep, the existing noreplace pick and contention
  leapfrog still apply.
- Completeness is unchanged: pass 1 still wraps the whole order and pass 2
  sweeps skipped rows.
- The probe count of the 512-row, 4-worker spec is unchanged (`5 * N`).

## Evidence

Seed runs (`pinned-ff342f3001e9`):

| Spec | With fix | Without fix |
|---|---|---|
| `worker_unit_pick_spec` | 6/6 | 5/6: new case "starts every pool slot at the deps-first front" fails, slot 1 picks rows 4-5 |
| `lockfree_parallel_pipeline_spec` | 5/5 | 4/5: 512-row case fails on the old mid-order first pick |
| `native_file_unit_loop_spec` | 11/11 | — |
| `unit_order_index_spec` | 9/9 | — |

Pending: a full Stage 2 matrix run on a tip that contains this change.
Success there means no unit hits the cap and the `no-sidecar` miss count drops.
