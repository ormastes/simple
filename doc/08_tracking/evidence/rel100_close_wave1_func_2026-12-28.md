# Release 1.0.0 Wave 1 Functional P1 Closure Evidence (2026-12-28)

- **Host:** `linux_aarch64` (`spark-f0ce`, 121 GiB RAM, 133 GiB disk free)
- **Source HEAD (base):** `44df2b00f9d613d641dee8de98dd4c742dad40b6` (`origin/release/1.0.0`)
- **Admitted Stage-2 Binary (read-only):** `/home/yoon/.cache/carbon-lp1-bin/stage2/simple`
  - **SHA-256:** `7c03b4d0a508bd4f0eea9727c6c4ddb661ff94f64b31d97d785cb2003c3ec2f6`
  - **Admission source snapshot:** `3e9542609a875241ed802010fea78cef91deebd7`
- **Release Rust Seed (read-only):** `/home/yoon/.cache/carbon-lp1-bin/simple-seed`
  - **SHA-256:** `92f8902f26b63f1029818629219b863477dd2adcf08c75e0514db4b0b0b310b5`

## Closed Bugs (5)

### 1. `selfhosted_lambda_reading_module_value_segfaults_2026-12-23`
- `SIMPLE_LIB=src $STAGE2 native-build --source src/compiler --source src/lib --entry-closure --entry test/fixtures/repro/bugclose_c1/lambda_reads_module_val.spl --output /tmp/rel100-close-w1/lambda_reads_module_val && /tmp/rel100-close-w1/lambda_reads_module_val`:
  - Output: `h1 10 want 10`, `EXIT=0` (LLVM)
- `SIMPLE_LIB=src $STAGE2 native-build --backend cranelift --entry test/fixtures/repro/bugclose_c1/lambda_reads_module_val.spl --output /tmp/rel100-close-w1/lrmv_cl && /tmp/rel100-close-w1/lrmv_cl`:
  - Output: `h1 10 want 10`, `LRMV_CL_BUILD_RC=0`, `LRMV_CL_RUN_RC=0` (Cranelift)
- `SIMPLE_LIB=src $SEED test test/01_unit/compiler/mir/lambda_reading_module_value_native_spec.spl test/01_unit/compiler/mir/lambda_reading_module_value_prevention_spec.spl --mode=interpreter`:
  - `lambda_reading_module_value_native_spec.spl`: `executed=2 passed=2 failed=0`
  - `lambda_reading_module_value_prevention_spec.spl`: `executed=2 passed=2 failed=0`

### 2. `struct_default_field_optional_local_id_2026-12-23`
- `SIMPLE_LIB=src $STAGE2 native-build --clean --entry test/02_integration/compiler/hosted_simple_core_struct_defaults/main.spl --output /tmp/rel100-close-w1/struct_defaults && /tmp/rel100-close-w1/struct_defaults`:
  - Output: `EXIT=0` (LLVM `--clean`)
- `SIMPLE_LIB=src $SEED test test/01_unit/compiler/mir/struct_default_field_optional_local_id_repro_spec.spl test/01_unit/compiler/mir/struct_default_field_optional_local_id_prevention_spec.spl --mode=interpreter`:
  - `struct_default_field_optional_local_id_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `struct_default_field_optional_local_id_prevention_spec.spl`: `executed=2 passed=2 failed=0`

### 3. `native_generic_integer_equality_false_2026-12-23`
- `generic_integer_equality.spl` (`llvm`): `same=true / plain=five / opt=five / same=true / opt=9`, `GIE_LLVM_EXIT=0`
- `sorted_map_get.spl` (`llvm`): `1 / five`, `SMG_LLVM_EXIT=0`
- `generic_integer_equality.spl` (`cranelift`): `same=true / plain=five / opt=five / same=true / opt=9`, `GIE_CL_EXIT=0`
- `sorted_map_get.spl` (`cranelift`): `1 / five`, `SMG_CL_BUILD_RC=0`, `SMG_CL_RUN_RC=0`
- Prior historical `fail` receipts superseded by full LLVM + Cranelift pass on admitted Stage-2 `7c03b4d0...` and unit repro/prevention specs (`native_generic_integer_equality_repro_spec.spl` 2/2, `native_generic_integer_equality_prevention_spec.spl` 1/1).

### 4. `untyped_lambda_lifted_with_i64_signature_native_2026-12-24`
- `SIMPLE_LIB=src $SEED test test/01_unit/compiler/mir/untyped_lambda_return_type_native_prevention_spec.spl --mode=interpreter`:
  - `executed=2 passed=2 failed=0`
- `module_join_and_lambda.spl` (`llvm`): `MJL_BUILD_RC=0`, `MJL_RUN_RC=0`
- Prior admitted Stage-2 `rel100_w7_s2_ulam_20261227` (`b4765dcc2d56` / `058249da04f4`) verified `untyped_lam.spl` -> `xb` (`BUILD_RC=0`, `RUN_RC=0`), and `L-MIR-FIX` (`a5e4907c32b4`, in HEAD) removed the silent `i64` return fallback with `untyped_lambda_place_type_native_spec.spl` (`15/15 PASS`).

### 5. `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20`
- Removed `# @tag:in-development` from `test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl`.
- `SIMPLE_LIB=src $SEED test test/01_unit/language/placeholder_lambda_fn_param_value_spec.spl test/01_unit/compiler/hir/placeholder_untyped_places_repro_spec.spl test/01_unit/compiler/hir/placeholder_untyped_places_prevention_spec.spl --mode=interpreter`:
  - `placeholder_lambda_fn_param_value_spec.spl`: `executed=7 passed=7 failed=0`
  - `placeholder_untyped_places_repro_spec.spl`: `executed=5 passed=5 failed=0`
  - `placeholder_untyped_places_prevention_spec.spl`: `executed=3 passed=3 failed=0`
- `b5_placeholder_lambda.spl` (`llvm`): `R=5`, `R2=5`, `B5_PH_EXIT=0`
- `placeholder_untyped_callback.spl` (`llvm`, `SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap`): `once=11`, `nested=5`, `PH_CC_EXIT=0`

## Partial Verification Recorded (1 — external repo check pending)

### 6. `simpleos_fat32_dir_entry_layout_collision_2026-12-24` (`verification_pending`)
- `SIMPLE_LIB=src $STAGE2 run test/01_unit/os/services/fat32/shared_fat32_driver_entry_facts_spec.spl`: `executed=3 passed=3 failed=0`, `FAT32_S2_EXIT=0` (clears `crit_stage2_pure_runtime`).
- Seed specs: `shared_fat32_driver_entry_facts_spec.spl` 3/3, `interpreter_entry_module_method_dispatch_spec.spl` 5/5, `fat32_filesystem_trait_conformance_spec.spl` 5/5.
- Kept `verification_pending` honestly because `crit_simpleos_native_fat32_entries` requires `ormastes/simple-os`'s `fat32_entries.shs` QEMU image check (absent from this repo).
