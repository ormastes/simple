# SCV reclamation specs require native heap registry (Stage 2 native-build blocked)

Date: 2026-12-19
Status: OPEN (P3) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)

## Summary

`test/01_unit/lib/scv/compile_snapshot_reclamation_spec.spl` and
`test/01_unit/lib/scv/compile_source_inventory_reclamation_spec.spl` assert
`rt_heap_registry_count()` deltas that remain `0` under the Rust seed
interpreter (`SEED_TIP --mode=interpreter`), so they require a native runner.

## Blocker Evidence (2026-12-19)

Attempting `STAGE2_TIP native-build` of
`test/01_unit/lib/scv/compile_source_inventory_reclamation_spec.spl` (H2
`task-410`, duration 13m32s) failed during parallel file-worker HIR/MIR
compilation with `exit=1` and `failed_modules=314`:

- First error: `owner=0/8@0 worker-entry-exit: hir-shard owner=0/8@0 exit=1 without recorded aggregate failure reason`
- Worker state: `owner=2/8@0 exit=1 claimed=0 sealed=0 finished=false; link blocked`
- Resulting binary `build/test-artifacts/scv-native/compile_source_inventory_reclamation_spec` was not produced (`NATIVE_RUN_EXIT=127`).
- Both specs remain blocked pending a working Stage 2 `native-build` of test specs on `linux_aarch64`.
