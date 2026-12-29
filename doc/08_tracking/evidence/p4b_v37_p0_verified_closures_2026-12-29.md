# Phase 4b (`0cab0412b8886e9c`) Verified P0 & P2 Bug Closures — Batch V37 (2026-12-29)

## Verification Environment & Artifacts

- **Host:** `linux_x86_64` (`x86_64-unknown-linux-gnu`)
- **Source SHA (bootstrap P4a/P4b):** `903f4d0145` (containing `43bdb49edb`, `7f44d1bd78`, `2c4cee8277`)
- **Source SHA (fresh Rust seed):** `fa5bf25201`
- **P4a Debug CLI (`simple-debug`):** `114,781,744` bytes, `sha256=39d35631a6334059c68cd28314a25c418d5d27da346c01d123d975e3c702f561` (`G-P4A-DYN-SPY-SANITY` PASS) + 9/9 debug backend dynlibs
- **P4b Release CLI (`simple`):** `54,234,432` bytes, `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1` (`Simple v1.0.0-rc.1`, Hello ELF PASS, `check-simple-core-runtime-smoke.shs` 8/8 PASS) + 9/9 release backend dynlibs, built in canonical `--compile-mode=file` without `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`
- **Fresh Rust Seed (`simple`, `--features llvm`):** `sha256=b98193d7bddbb3a1f789f33fb84ad66a84993aef6e1d8039a38a49ba3d811916`

## Verified Closures (5 Bugs: 3 P0, 2 P2)

1. **`stage3_hir_contract_model_partial_integration_2026_08_14` (P0)**
   - Replayed all three required Stage 3/4 probes on fresh `P4b` (`0cab0412b8886e9c`):
     - `bootstrap_hello_world.spl` native ELF build + run: `PASS`.
     - Cross-module `LayoutPayload` / `LayoutMaker` field-layout probe (`native-build --backend=llvm --entry-closure`): printed `84` (`LAYOUT_P4B_PASS`, `rc=0`).
     - `HirContractClauseKind` probe (`hir_contract_probe`): printed `HC_P4B_PASS` (`rc=0`).
   - All 4 contract model unit specs (`18/18 PASS`) already recorded.
2. **`stage3_bootstrap_closure_mir_lowering_retention_2026_10_20` (P0)**
   - `test/01_unit/compiler/driver/bootstrap_fixed_closure_scoped_lowering_spec.spl`: `6/6 PASS`.
   - `test/01_unit/compiler/50.mir/bootstrap_closure_provider_retention_spec.spl`: `5/5 PASS`.
   - Full Linux `x86_64` `P3b -> P4a -> P4b` bootstrap (`simple-debug` + 9 debug dynlibs + `simple` release + 9 release dynlibs) completed cleanly in canonical `--compile-mode=file` under bounded RAM (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=120000000`, 0 OOM).
3. **`stage3_current_source_hir_rss_termination_2026_08_14` (P0)**
   - `test/01_unit/compiler/driver/driver_memory_lifecycle_family_spec.spl`: `5/5 PASS`.
   - `test/01_unit/compiler/driver/stage3_hir_lowerer_reuse_contract_spec.spl`: `7/7 PASS`.
   - `bootstrap_hello_world.spl` native smoke PASS on `P4b` + full `P3b -> P4a -> P4b` bootstrap HIR phase completed cleanly under bounded RAM (0 OOM).
4. **`seed_unwrapped_optional_dict_index_field_type_any_2026-12-16` (P2)**
   - `src/app/compiler_entrypoint/inventory_events.spl` compiled cleanly into `P4b` (`aot-ef4f9627d8444625865c76feca7ab45ff301768f8f8ae677a9669238480eb54a.o`) alongside 631/631 Rust HIR unit tests PASS.
5. **`selfhosted_interp_generic_struct_field_store_keeps_wide_2026-12-24` (P2)**
   - `test/01_unit/compiler/backend/interpreter_generic_narrow_prevention_spec.spl`: `6/6 PASS`.
   - `P4b run` generic struct field store (`Box<i64>` write `b.v = 42`) printed `val=42` (`rc=0`).
