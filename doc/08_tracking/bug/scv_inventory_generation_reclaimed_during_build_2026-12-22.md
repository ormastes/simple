# Publish-time inventory sweep deletes a generation a running build still reads (2026-12-22)

- **Status:** closed. **Severity:** P1.
- **Tree:** `release/1.0.0` @ `1a499dcb9c9` (originally filed at `f5de7b0a3bb`).

## Symptom

```
Error: native-build closure selection rejected: entry-closure-inventory-generation-invalid
```

Every inventory publish (`compile_source_inventory.spl:868-872`) swept `build/scv/source-inventory/generations/` via:

| Sweep | Deletes |
|---|---|
| `compile_source_inventory_gc_generations_v1` | every non-`CURRENT` generation older than 3600 s |
| `compile_source_inventory_prune_generations_v1` | non-`CURRENT` generations older than 600 s, beyond the newest 3 |

Neither checked whether a live build still held that generation.

## Resolution (Option 1 — lock-free PID-named pins)

1. Added `compile_source_inventory_generation_pin_acquire_v1`, `compile_source_inventory_generation_pin_release_v1`, and `compile_source_inventory_generation_has_live_pin_v1` in `src/compiler/80.driver/scv/compile_source_inventory.spl`, storing owner-PID files at `<root>/pins/<digest>.pin.<pid>` and automatically reaping dead-PID pins (mirroring `scv_compile_snapshot_lease_acquire_v1`).
2. Updated both `compile_source_inventory_gc_generations_v1` and `compile_source_inventory_prune_generations_v1` to skip live-pinned digests during candidate selection and re-check live pins immediately before `file_delete` to close the concurrent acquire-vs-sweep TOCTOU window.
3. Updated `compile_source_inventory_recover_v1` to reap stale dead-PID `.pin.<pid>` files under `<root>/pins`.
4. Wired coordinator pin acquisition before final admission (with release on every early error return) in `src/app/cli/native_build_parse_closure_owner.spl` and `src/app/compiler_entrypoint/entry_closure_selection.spl`.

## Verification (`linux_aarch64`)

- `test/01_unit/lib/scv/inventory_generation_pin_repro_spec.spl`: 1/1 PASS
- `test/01_unit/lib/scv/inventory_generation_pin_prevention_spec.spl`: 4/4 PASS
- `test/01_unit/lib/scv/scv_retention_and_inventory_gc_spec.spl`: 3/3 PASS

Note: older deployed compilers sharing a checkout do not yet write or honor `.pin.<pid>` files until rebuilt from this commit.
