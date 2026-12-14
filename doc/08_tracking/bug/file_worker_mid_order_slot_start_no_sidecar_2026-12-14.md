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
- Later picks continue from the slot's own cursor. A peer's live window
  (`.pick` held) is passed by the existing contention leapfrog, so no slot
  jumps ahead of unpicked rows.
- The cursor deliberately does NOT skip peer windows. A first version did
  (`+ (workers - 1) * batch`), and a review traced that a fast slot with a
  stalled peer then took every other window ahead of the deps-first front,
  bringing this bug back. The spec case "keeps a fast slot on the deps-first
  front while its peer stalls" pins this.
- Completeness is unchanged: pass 1 still wraps the whole order and pass 2
  sweeps skipped rows.

### Cost: probes

The old stride was claim-disjoint by construction: 5N pick probes for the
512-row, 4-worker spec. Now each non-first pick first steps over its peers'
already-claimed windows. The exact count is
`N(W+1) + (N/batch - W)(W-1)·batch` = 2,560 + 1,344 = 3,904 for N=512, W=4,
batch=16. That is still linear in N, and each probe is a `file_exists`.

When slots fall out of lockstep, a slot steps over whatever its peers claimed
since its last pick. That is bounded by about N for the whole run per slot,
so probes stay O(N·W).

## Evidence

Seed runs (`pinned-ff342f3001e9`):

| Spec | Result | Notes |
|---|---|---|
| `worker_unit_pick_spec` | 7/7 | Both new cases fail on the old mid-order start. "Stalled peer" fails on the first PR version: `expected [m8, m9] to equal [m6, m7]`. |
| `lockfree_parallel_pipeline_spec` | 5/5 | Probe assertion updated to the closed form above. |
| `native_file_unit_loop_spec` | 11/11 | |
| `unit_order_index_spec` | 9/9 | |

Pending: a full Stage 2 matrix run on a tip that contains this change.
Success there means no unit hits the cap and the `no-sidecar` miss count drops.
