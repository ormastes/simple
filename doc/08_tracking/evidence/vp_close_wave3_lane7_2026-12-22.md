# Wave 3 Lane 7 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `56763984e4378acde9c9017025c0f87b957cc787` (post-`#19640`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `native_spec_core_c_bootstrap_bundle_lacks_rt_bdd_symbols_2026-11-12` | P2 | **closed** | `runtime_bdd_native_exports_contract_test.shs` PASS (`CONTRACT_RC=0`); `rc.78` `bin/simple-runtime` exports all 22 `rt_bdd_*` symbols including `rt_bdd_record_result`, `rt_bdd_executed_total`, `rt_bdd_failed_total`, `rt_bdd_clear_state`, `rt_bdd_expect_eq_rv`; `rc.78` Cranelift ARM64 ELF `bdd_3sym_probe.spl` links & runs cleanly (`B3_COMPILE_RC=0`, `BDD_3SYM_PASS exec=2 fail=1`, `B3_RUN_RC=0`); `src/app/compile/native.spl` `find_c_compiler()` uses `clang`/`clang-cl` only. Specs: `test/01_unit/lib/spec_bdd_abi_prevention_spec.spl` 1/1 PASS, `test/01_unit/runtime/runtime_bdd_native_exports_prevention_spec.spl` 2/2 PASS. |
| `native_theme_package_aggregate_return_nil_2026-07-24` | P2 | held (`verification_pending`) | Major progress: `rc.78` Cranelift ARM64 ELF **PASS** on 1-module `test/03_system/native/theme_package_aggregate_return.spl` (`THEME_1MOD_RC=42`, `0.33s`) AND 2-module `test/fixtures/native_theme_pkg/cross_module_entry.spl` with default `SIMPLE_UNIT_TLDR_IMPORTS=1` (`cross_module_theme_pkg_status=pass`, `cross_module_theme_pkg_forwarded_id=aetheric_dark`, `tokens=2`, `widget_css=2`, `RUN_RC=42`, `3.55s`); `aggregate_return_call_dest_type_spec.spl` 5/5 PASS; `theme_package_cross_module_return_spec.spl` 4/4 PASS. Held because `src/app/cli/theme_sync.spl` timed out at 90s (`THEME_SYNC_RC=124`) and historical Dec-18 `fail` receipt remains. |
| `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20` | P1 | held (`verification_pending`) | `rc.78` Cranelift ARM64 ELF `test/fixtures/repro/verify_sweep/b5_placeholder_lambda.spl` PASS (`R=5`, `R2=5`, `RUN_RC=0`). Still held on `blk_p1c_ph_untyped_native_20261217`. |
| `test_runner_native_producer_failure_reported_as_exit_minus_one_empty_output_2026-11-12` | P2 | held (`verification_pending`) | `native_owned_process_classification_spec.spl` 7/7 PASS. Held pending rebuilt toolchain + Stage-2 native producer recheck. |
| `trace_case_events_mode_unconditionally_refused_blocks_bug_closure_2026_12_12` | P1 | held (`verification_pending`) | `rc.78` Cranelift compile of `test/fixtures/scv_frozen_diagnostic/main.spl` timed out at 90s (`COMPILE_RC=124`, 471/1563 files in parse). |
| `seed_rust_build_not_reproducible_2026-11-02` | P3 | held (`verification_pending`) | Held pending two-build seed digest comparison and Stage-3 verification. |
| `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18` | P1 | held (`verification_pending`) | Held on `blk_w3_l2_stage2_rebuilt_row11`. |
| `BUG-INT-POW-NEGATIVE-EXPONENT-LANES-DIFFER-20261209` | P3 | held (`verification_pending`) | Held on `blk_c21fa_selfhosted_native_neg_exp`. |

## Exact Commands Run

- `sh test/01_unit/runtime/runtime_bdd_native_exports_contract_test.shs`: `PASS: runtime_native.c owns rt_bdd_* exports across core-c, memowner, standalone, and legacy profiles` (`CONTRACT_RC=0`)
- `rc.78` Cranelift probes (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 $RC78 compile <src> --format=native --backend=cranelift -o <out> && <out>`):
  - `bdd_3sym_probe.spl` (`rt_bdd_clear_state`, `rt_bdd_record_result`, `rt_bdd_executed_total`, `rt_bdd_failed_total`): `B3_COMPILE_RC=0`, `B3_RUN_RC=0`, stdout `BDD_3SYM_PASS exec=2 fail=1`
  - `bdd_extern_probe.spl` (calling non-existent `rt_bdd_expect_eq` instead of `rt_bdd_expect_eq_rv`): `EXT_COMPILE_RC=1` (undefined `rt_bdd_expect_eq`; owner ABI is `rt_bdd_expect_eq_rv`)
  - `bdd_link_probe.spl` (full `std.nogc_sync_mut.spec` 107-module closure): `BDD_COMPILE_RC=124` (90s timeout)
  - `test/03_system/native/theme_package_aggregate_return.spl`: `COMPILE_RC=0`, `THEME_1MOD_RC=42` (`0.33s`)
  - `test/fixtures/native_theme_pkg/cross_module_entry.spl`: `COMPILE_RC=0`, `RUN_RC=42` (`3.55s`), stdout `cross_module_theme_pkg_status=pass\ncross_module_theme_pkg_forwarded_id=aetheric_dark\ncross_module_theme_pkg_tokens=2\ncross_module_theme_pkg_widget_css=2`
  - `src/app/cli/theme_sync.spl`: `THEME_SYNC_RC=124` (90s timeout)
  - `test/fixtures/repro/verify_sweep/b5_placeholder_lambda.spl`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `R=5\nR2=5`
  - `test/fixtures/scv_frozen_diagnostic/main.spl`: `COMPILE_RC=124` (90s timeout at 471/1563 files in parse)
- Seed interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/lib/spec_bdd_abi_prevention_spec.spl`: 1/1 PASS
  - `test/01_unit/runtime/runtime_bdd_native_exports_prevention_spec.spl`: 2/2 PASS
  - `test/01_unit/compiler/50.mir/aggregate_return_call_dest_type_spec.spl`: 5/5 PASS
  - `test/03_system/native/theme_package_cross_module_return_spec.spl`: 4/4 PASS
  - `test/01_unit/lib/nogc_sync_mut/test_runner/native_owned_process_classification_spec.spl`: 7/7 PASS
