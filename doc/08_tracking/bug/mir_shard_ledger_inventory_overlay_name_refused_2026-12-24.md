# Phase 2: a worker that holds a composition overlay is refused by the MIR ledger ("inventory refused for this worker")

- **Status:** verification_pending (fixed in source; needs a hosted Phase 2 run built from the fix)
- **Severity:** P1 (blocks the hosted Linux phase ladder)
- **Found:** 2026-12-24, run 51473090368, linux-x86_64, source `d55e108d5c0d`
- **Area:** compiler driver, per-file units, MIR ledger row names
- **Related:** `per_file_lane_unit_mir_physical_ownership_missing_hir_2026-11-12.md` (introduced the
  path-derived name for unheld rows), `p3a_k1_composition_symbols_keep_composition_path_prefix_2026-11-30.md`
  (introduced the overlay rename)

## Symptom

```
[first-compile-error] MIR shard ledger inventory refused for this worker
[mir-shard] done owner=0/1@0+fork-m14 claimed=0 passed=0 ...
```

| rung | job | units passed | refused unit | modules left |
|---|---|---|---|---|
| 3 | 159388816954 | m0-m13 | m14 | 342 |
| 4 (resumed, adopted=1358) | 159489220324 | m0-m5 | m6 | 338 |

A retry repeats it: rung 4 ran on a fresh machine with a new queue and stopped at the same module.

## Cause

Every unit publishes the row names of the whole schedule, and they must be byte-equal
(`hir_shard_recovery_inventory`). `driver_mir_schedule_name_v1` names a row two ways:

- the unit holds the module's HIR: canonical `HirModule.name`
- it does not: the canonical name of the row's file path

The comment there said the two always agree. They do not for a selected composition overlay. Since
`eb3708cdb75e0` (2026-12-23), `driver_overlay_select_rows_v1` names such a file after the module it stands in
for, and the frontend stores that name in `HirModule.name`. For
`src/compositions/kernel_llvm_cranelift/compiler/driver/bootstrap_k1_selected.spl`:

- unheld: `compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected`
- held: `compiler.driver.bootstrap_k1_selected`

The first units hold no overlay and publish the first spelling. The first unit that loads this file's HIR is
refused. Seven overlay files were still unbuilt in both rungs; each would have been refused in turn.

Evidence from the logs: in both rungs the refused unit is the only one that processed the HIR of this module,
it is the only module there whose name differs from its folded path, and the published inventory (the
`failed module: BLOCKED` lines) has the `compositions.` spelling. The log does not print the differing row
itself, so the link from this mechanism to these two runs is inferred; the mechanism is reproduced by the spec.

## Fix

- `driver_mir_schedule_name_v1` folds `driver_module_owner_filename_v1(logical, row_path)` for an unheld row:
  the module name for a selected overlay, the path for every other row. The held spelling is the one to keep,
  because the claim, the terminal and the object are published under canonical `HirModule.name`. The exclusion
  record uses the same function.
- Both refusals now end with their reason (`hir_shard_recovery_refusal_reason_v1`), for example
  `row 1 differs: published=... worker=...`.

A ledger written before the fix is not adopted by a fixed compiler: the resume key contains the compiler identity.

## Tests

- `test/01_unit/compiler/driver/mir_physical_owners_spec.spl`
- `test/01_unit/compiler/driver/composition_overlay_selected_identity_spec.spl`: lowers overlays, compares held
  and unheld names, publishes both to one ledger, and does the same for the exclusion record; checks the seven
  overlays of the phase builds
- `test/01_unit/compiler/driver/hir_shard_inventory_publication_spec.spl`: refusal reasons

Run with a seed in interpreter mode on Windows x86_64. On Windows the second spec has two older failures
(`records function attributes...`, `names both files...`): they compare a `C:\` path with its `C:/` spelling and
fail the same way without this change.

## Open

- No native build has run with the fix.
