# P4 native builds fail sanity: `Stage4 fork provider has unexpected runtime dependency 'rt_child_set_pdeathsig'`

- **Date:** 2026-12-08
- **Status:** fixed (PR follow-up; see git history for the merge commit)
- **Blocks:** every Stage-4 (P4) native build of the compiler at release/1.0.0
  tip — the P4a dyn-spy sanity (`G-P4A-DYN-SPY-SANITY`) rejects the freshly
  built cli-debug binary, blocking P4b. First observed in the p4rel rel7e
  build (2026-12-08); the same gate presumably failed rel7c silently.

## Symptom

`sh scripts/bootstrap/build-phase3-phase4.shs --phase=p4` compiles all 1672
modules and 1545 objects cleanly, then fails at the P4a sanity link:

```
error: LLVM native linking failed: Stage4 fork provider failed:
  Stage4 fork provider has unexpected runtime dependency 'rt_child_set_pdeathsig'
```

## Root cause

`stage4_validate_fork_provider_symbol_contract`
(`src/compiler/70.backend/backend/stage4_symbol_closure.spl`) admits only the
memtrack dependencies (`g_memtrack_enabled`, `spl_memtrack_record`,
`spl_memtrack_unrecord`) as undefined-symbol dependencies of the fork-isolation
provider archive. The provider is a single object compiled from
`src/runtime/runtime_fork.c`, which at tip references two more runtime-family
symbols:

- `rt_child_set_pdeathsig` — strong call (parent-death signal for the fork
  child, `runtime_fork.c:698`), defined by `runtime_process_tree.c`;
- `spl_immortal_registry_freeze_for_fork_child_v1` — weak extern hook
  (`runtime_fork.c:687`), defined by `runtime_native.c`.

Neither is in the validator's `required`/`optional` dependency lists and
`allow_other_runtime_dependencies` is `false`, so the exact-ABI scan rejects
the first one it encounters. The drift dates to the session-owned process-tree
runtime work (`e2e83308682`, 2026-10-30); the gate only fires when the fork
provider archive is rebuilt during a full P4 build, so it surfaced months
later in the p4rel clean-build lane.

## Fix

Both symbols added to the fork validator's `optional_runtime_dependencies`
(mirroring the process provider, which already admits
`rt_child_set_pdeathsig` as optional). The weak freeze hook is optional by
construction (guarded by a null check at runtime).

## Tests

- New `test/02_integration/compiler/stage4_fork_provider_archive_spec.spl`:
  compiles the real `src/runtime/runtime_fork.c`, archives it exactly like the
  production provider build, and runs the symbol contract. Red before the fix
  with the verbatim production error (`unexpected runtime dependency
  'rt_child_set_pdeathsig'`), green after.
- Sibling `stage4_sqlite_demand_archive_spec.spl` fails identically with and
  without this change (pre-existing Rust-seed limitation: `process_run` there
  reports "(not implemented)"; re-confirmed on clean tip 2026-12-08). The new
  fork spec passes under the same seed runner, so it is the live regression
  vehicle for this gate.

## Follow-up

The validator's dependency lists are hand-maintained copies of the runtime's
evolving reference surface. Consider deriving them from the same manifest the
provider archive builder already scans, or adding a CI gate that runs the
fork-provider contract against every runtime_fork.c change.
