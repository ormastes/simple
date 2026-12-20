# SCV reclamation specs require native heap registry (Stage 2 native-build blocked)

Date: 2026-12-19
Status: CLOSED (P3) — Fixed in Wave C2-B (2026-12-20): added `std.spec`-free native `file -> obj` `--entry-closure` heap-registry reclamation probes (`test/fixtures/scv_snapshot_memory/reclaim_probe.spl`, `test/fixtures/scv_inventory_memory/reclaim_probe.spl`), inline `describe`/`context`/`it` helpers in `src/app/test_runner_new/test_runner_execute.spl`, and dual native/probe execution in `compile_snapshot_reclamation_spec.spl` and `compile_source_inventory_reclamation_spec.spl`.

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

## Resolution 2026-12-20 (Wave C2-B)

1. Extended `src/app/test_runner_new/test_runner_execute.spl` (`spipe_inline_helpers()`, `spipe_helpers_used()`, `spipe_rewrite_infix_expect_line()`, `spipe_rewrite_method_expect_line()`) to emit standalone `describe`, `context`, and `it` helpers backed by `rt_bdd_*` externs and parenthesized `expect(...)` rewrites so preprocessed `_spec.spl` files compile standalone without `std.spec.*`. Verified by `test/01_unit/app/test_runner/spipe_preprocess_describe_it_spec.spl` (`3/3 PASS`).
2. Added `std.spec`-free native `fn main() -> i64` heap-registry probes:
   - `test/fixtures/scv_snapshot_memory/reclaim_probe.spl` (`baseline=301`, `scoped=8`, `drift_refusal=ok`, `rc=0`; `8 * 2 = 16 < 301`)
   - `test/fixtures/scv_inventory_memory/reclaim_probe.spl` (`baseline=824`, `scoped=48`, `unreclaimed=824`, `drift_refusal=ok`, `rc=0`; `48 * 2 = 96 < 824`)
3. Updated `test/01_unit/lib/scv/compile_snapshot_reclamation_spec.spl` (`2/2 PASS`) and `test/01_unit/lib/scv/compile_source_inventory_reclamation_spec.spl` (`2/2 PASS`) to execute in-process when `not is_interpreter_runtime()` and compile+execute the native `file -> obj` `native-build --entry-closure` probes when invoked under an interpreter (`doc/08_tracking/evidence/wave_c2b_2026-12-20.md`).
