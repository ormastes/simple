# Publish-time inventory sweep deletes a generation a running build still reads (2026-12-22)

- **Status:** open. **Severity:** P1.
- **Tree:** `release/1.0.0` @ `f5de7b0a3bb`. Seed interpreter only; no native build was run.

## Symptom

```
Error: native-build closure selection rejected: entry-closure-inventory-generation-invalid
```

Two local builds on 2026-12-21 failed this way, in one shared checkout:

- `simple_test_runner`, at 14:26 after 2 h 46 min;
- `simple_build_runner` (isolated attempt), at 14:49 after about 44 min. That is under an hour, so only
  the 600 s / newest-3 sweep below could have removed its generation.

A separate `simple_build_runner` attempt failed on ``no field `index` `` in
`src/app/compiler_entrypoint/inventory_events.spl`. That is a different defect, already fixed by
`6c791d0b176`.

- Raised at `src/compiler/80.driver/driver_build/native_entry_closure_owner.spl:173-176`, when the
  inventory generation named by the closure request cannot be read back or does not match.
- Printed by `src/app/io/_CliCompile/compile_targets.spl` (`native-build closure selection rejected`).

## Cause

The closure request binds one inventory digest for the whole build, and every file worker reads
`build/scv/source-inventory/generations/<digest>.inventory` again, from the checkout's shared store
(`compile_source_inventory_snapshot_cache_root_v1`). Each inventory publish
(`compile_source_inventory.spl:868-872`) also sweeps that directory:

| Sweep | Deletes |
|---|---|
| `compile_source_inventory_gc_generations_v1` | every non-`CURRENT` generation older than 3600 s |
| `compile_source_inventory_prune_generations_v1` | non-`CURRENT` generations older than 600 s, beyond the newest 3 |

Neither checks whether a live build uses the generation. This contradicts the stated contract:

- the comment on `compile_source_inventory_gc_generations_v1`: "callers pass a day-scale age";
- `COMPILER_INVENTORY_GC_MIN_AGE_S = 86400` in `src/app/compiler_entrypoint/inventory_events.spl`;
- invariant 5 of `doc/05_design/compiler/scv/lockless_refresh.md`.

## Reproduction

Interpreted, using the functions in `compile_source_inventory.spl`:

1. Publish generation A; `compile_source_inventory_read_admitted_digest_v1` accepts it.
2. `touch -d "2 hours ago"` A's `.inventory` file.
3. Publish generation B, which adds one file.
4. Result: A's file no longer exists and the read of A is invalid (`exists=false readable=false`).

## Confirmed and inferred

- **Confirmed:** the raise site, both sweeps, and the reproduction above.
- **Inferred:** that this caused the 2026-12-21 failures. Their requests and generations were gone before
  they could be inspected, and the same error also covers a digest or generation mismatch.
  Consistent with a mid-build change: earlier workers of the test-runner build got past this check, and other
  builds were publishing to the same `build/scv`.

## Options (owner decision)

1. **Pin (recommended):** the coordinator writes a pid-named pin for its generation before its final
   admission, and both sweeps skip generations pinned by a live pid. Snapshots already do this with
   `scv_compile_snapshot_lease_acquire_v1`. It is lock-free. Older deployed compilers that share the
   checkout would still sweep.
2. **24 h floor:** a constant change, but a generation is about 18.6 MB and a busy checkout publishes
   many per hour, so storage would regress.

**Workaround:** run long native builds in a checkout with its own `build/scv`.
