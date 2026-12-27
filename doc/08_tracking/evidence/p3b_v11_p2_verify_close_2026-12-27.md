# Batch V11 P2 Verification & Closure Evidence (`2026-12-27`, Linux `x86_64`)

- **Base commit (`release/1.0.0`):** `5e4ccbee0cb968d156182f349d598225bb7a2ef2`
- **Stage 3b producer (`P3b-v8`):** `build/p3b-seed-045eb622/simple` (`100M`, built in canonical `--compile-mode=file` from `29ab1c1611`, SHA-256 `045eb622ef26c011bf1b1340944675d91cb91d44fd90ea1918ed8e52a2c320dc`)
- **Host:** `linux_x86_64`

## Summary of Verified Closures (8 P2 bugs)

| Bug ID | Sev | Transition | Unit Spec Evidence (2+ distinct passing specs) |
|--------|-----|-----------|----------------------------------------------|
| `compiler_driver_v1_bootstrap_activation_blocked_on_callable_loader_2026-08-14` | P2 | `verification_pending -> closed` | `test/01_unit/app/cli/bootstrap_driver_provider_client_v1_spec.spl` (9/9 PASS), `test/01_unit/app/cli/cli_compile_driver_provider_wiring_spec.spl` (3/3 PASS) |
| `core_purity_runtime_split_blocked_native_const_resolution_2026-07-08` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/50.mir/imported_module_val_const_spec.spl` (7/7 PASS), `test/01_unit/lib/common/js_runtime_host_property_spec.spl` (1/1 PASS), `test/01_unit/lib/common/js_runtime_native_const_cross_module_spec.spl` (1/1 PASS) |
| `cross_target_link_no_runtime_2026_10_26` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/backend/cross_target_runtime_entry_plan_spec.spl` (5/5 PASS), `test/01_unit/compiler/backend/hosted_c_target_guard_spec.spl` (26/26 PASS) |
| `direction_b_simple_run_link_flag_unimplemented_2026-11-29` | P2 | `verification_pending -> closed` | `test/01_unit/app/io/cli_run_link_flag_spec.spl` (5/5 PASS), `test/01_unit/compiler/backend/interpreter_core_host_abi_spec.spl` (13/13 PASS) |
| `doctest_surfaces_registered_but_not_executed_2026-09-19` | P2 | `verification_pending -> closed` | `test/01_unit/app/test_runner_new/sdoctest_discovery_spec.spl` (27/27 PASS), `test/01_unit/app/test_runner_new/spl_doctest_discovery_spec.spl` (17/17 PASS) |
| `if_val_on_plain_value_is_only_warned_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/type_infer/if_val_plain_value_spec.spl` (8/8 PASS), `test/01_unit/compiler/type_infer/if_val_plain_value_prevention_spec.spl` (4/4 PASS) |
| `interp_private_names_selfhost_check_2026-11-09` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/10.frontend/private_fn_import_visibility_enforcement_spec.spl` (5/5 PASS), `test/01_unit/compiler/hir/private_fn_glob_import_visibility_spec.spl` (4/4 PASS) |
| `interpreter_ignores_user_eq_method_2026-12-24` | P2 | `verification_pending -> closed` | `test/01_unit/compiler/70.backend/interpreter_user_eq_method_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/70.backend/interpreter_user_eq_method_prevention_spec.spl` (5/5 PASS) |
