# Wave 5G-1: Fast Seed and Stage-2 rc.86 verification_pending Bug Verification and Closure Sweep (2026-12-29)

## Environment and Binaries

- Host: `linux_x86_64` (LLVM 23.1.9 on PATH: `/usr/lib/llvm-23/bin/llc`, `clang`, `lld`)
- Worktree: `/home/yoon/dev/wt-wave5g1-vp-seed-rc86-close`
- Branch: `work/close-vp-seed-rc86-batch1-20261229`
- Base HEAD: `414bab6fd07ab0d10c039f1ca1e0dda1b56c310b`
- Execution policy: sequential execution (1 Simple command at a time), every invocation wrapped in `systemd-run --user --scope -p MemoryMax=5G -- ...`
- Fresh local Rust bootstrap seed:
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - Version: `Simple Language v1.0.0-rc.1` (`build-commit: 7ceca7d5543f57c0c3ddada936494fdb983cd3fe`)
  - SHA-256: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- Admitted Stage-2 `rc.86` runtime:
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/rc-compiler/unpacked/simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime`
  - Version: `Simple v1.0.0-rc.1` (tag `rc-1.0.0-rc.86`, source commit `4c7b648b53d18a2c19e631a76b28204191ebf08c`)
  - SHA-256: `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`

## Ancestry Checks

All required repair commits are ancestors of `rc-1.0.0-rc.86` (`4c7b648b53d18a2c19e631a76b28204191ebf08c`) and/or fresh seed (`7ceca7d5543f57c0c3ddada936494fdb983cd3fe`):

- `8acb645bd47`: ancestor of `rc.86` (YES), fresh seed (YES)
- `b0dde0cb20e`: ancestor of `rc.86` (YES), fresh seed (YES)
- `57199f0e2c`: ancestor of `rc.86` (YES), fresh seed (YES)
- `71c8c77602c50c25098112037c829ab27db22530`: ancestor of `rc.86` (YES)
- `b7eaf84b4228b19d431fc2741d0ba48501ac40df`: ancestor of `rc.86` (YES)
- `d8cee1b341` (`rt_cli_get_args` and `rt_exit`): ancestor of `rc.86` (YES)
- `8e11cb8cf8b`: ancestor of `rc.86` (YES)
- `fe03864a98` (`plain_method_return_type`): ancestor of `rc.86` (YES)
- `7305e2bede` (comprehension over text): ancestor of `rc.86` (YES)
- `3573fbb790f` (`expect(x).not` -> `not_()`): ancestor of `rc.86` (YES)

## Summary Verdict (14 Candidates: 11 Closed, 3 Held)

| # | Bug ID | Group | Decision | Reason |
|---|---|---|---|---|
| 1 | `interp_empty_array_pop_stops_tested_bindings_2026-12-23` | A | **CLOSED (fixed)** | Seed specs 4/4 + 2/2 PASS; `rc.86` passes `tested.spl` & `empty_accessor_tested.spl` (all 20 lines, rc=0) and 12/12 `stop_*.spl` (rc=1 with exact empty-array message). |
| 2 | `seed_dotq_in_bool_place_reads_payload_2026-12-24` | A | **CLOSED (fixed)** | Fresh seed: `exists_bool_places.spl` rc=0 (interp + strict JIT); repro 2/2 PASS and prevention 5/5 PASS in both explicit interpreter and strict Cranelift JIT. |
| 3 | `seed_int_in_float_container_reads_zero_2026-12-23` | A | **CLOSED (fixed)** | Fresh seed: repro 1/1 PASS and prevention 2/2 PASS in both explicit interpreter and strict Cranelift JIT. |
| 4 | `seed_jit_if_val_over_optional_dict_binds_the_option_2026-12-24` | A | **CLOSED (fixed)** | Fresh seed: `if_val_over_optional_dict.spl` prints `dict 1` and `coalesce 1` (rc=0) in interp + strict JIT; repro 1/1 PASS and prevention 1/1 PASS in both interp and strict JIT. |
| 5 | `seed_jit_spec_entry_loses_failures_before_a_nested_group_2026-12-24` | A | **CLOSED (fixed)** | Fresh seed: fixture reports `2 examples, 1 failures` (1 passed, 1 failed, rc=1) on strict Cranelift JIT; repro 1/1 PASS and prevention 3/3 PASS in both interp and strict JIT. |
| 6 | `jit_spec_below_lib_family_cannot_import_compiler_2026-12-24` | A | **CLOSED (fixed)** | Fresh seed (`7ceca7d5543f`, contains `b0dde0cb20e`): `backend_vulkan_font_perf_evidence_spec.spl` (below `gc_async_mut/` with `src/`) 9/9 PASS on strict Cranelift JIT; `io_driver_jit_spec.spl` (below `nogc_async_mut/` with `src/`) 3/3 PASS on strict Cranelift JIT. |
| 7 | `hir_interpreter_reports_waiting_val_not_root_error_2026-12-23` | B | **HELD (`verification_pending`)** | `rc.86` passes both fixtures (`root_init_error.spl` & `root_init_error_same_module.spl`, rc=1 with exact root error), **but** reproducer spec `hir_interpreter_root_init_error_spec.spl` fails 3/4 (example 4 expected `err: cyc_miss.a: undefined variable`, got `hir error in cyc_miss: the module values 'a' and 'b' need each other for their first value`). |
| 8 | `interpreter_import_cycle_binding_reads_as_function_2026-12-23` | B | **CLOSED (fixed)** | `rc.86` passes `mutual_cycle.spl` (`seen 9 echo 9`, rc=0) and `import_cycle/main.spl` (`seen 9`, rc=0); fresh seed passes `interpreter_import_cycle_spec.spl` (4/4) and `interpreter_backend_cross_module_spec.spl` (28/28). |
| 9 | `interpreter_program_args_and_exit_unbound_2026-12-25` | B | **CLOSED (fixed)** | `rc.86` runs `rt_cli_get_args` + `rt_exit(3)` probe (`argc=3 w1=alpha w2=beta`, rc=3); fresh seed passes `interpreter_program_args_and_exit_spec.spl` (10/10), `interpreted_program_exit_status_spec.spl` (4/4), and `cli_run_spec_verdict_line_spec.spl` (8/8). |
| 10 | `legacy_interpreter_index_error_texts_2026-12-23` | B | **HELD (`verification_pending`)** | Fresh seed passes `legacy_interp_index_error_spec.spl` (4/4) and `attr_eval_order_parity_spec.spl` (5/5), **but** Stage-2 blocker `$RC86 run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` timed out at 300s (`rc=124`) and exited `143` (SIGTERM under 5G scope) on 480s retry after 242s HIR lowering of 277 modules. |
| 11 | `selfhosted_array_literal_of_instances_untyped_2026-12-23` | B | **HELD (`verification_pending`)** | `rc.86` passes `array_literal_of_instances_u64.spl` (`declared 15`, `inferred 15`, `field 15`, `loop 15`, rc=0), **but** reproducer spec `array_literal_of_instances_type_spec.spl` fails 2/3 (example 3 expected `Infer`, got `Array(Box)`). |
| 12 | `selfhosted_constructor_receiver_method_result_untyped_2026-12-23` | B | **CLOSED (fixed)** | `rc.86` passes `constructor_receiver_u64.spl` (`local 15`, `direct 15`, rc=0) and `unnamed_receiver_shapes_u64.spl` (13/13 lines print `15`, rc=0); fresh seed passes `foreign_impl_return_type_spec.spl` (21/21) and `declared_call_binding_type_spec.spl` (3/3). |
| 13 | `selfhosted_interp_comprehension_over_text_refused_2026-12-23` | B | **CLOSED (fixed)** | `rc.86` passes `comprehension_over_text.spl` with output identical to fresh seed (8/8 lines, rc=0); fresh seed passes `interpreter_for_in_text_spec.spl` (7/7) and `for_in_text_elements_spec.spl` (2/2). |
| 14 | `selfhosted_run_expect_not_chain_field_access_2026-12-23` | B | **CLOSED (fixed)** | `rc.86` runs `expect_not_step.spl` with exact blocker result (`passes when different` ok, `fails when equal` FAILED `Expected 3 to NOT equal 3`, 2 examples, 1 failure, rc=1); fresh seed passes `expect_not_step_spec.spl` (4/4) and `spec_expect_bool_shortcut_spec.spl` (3/3). |

---

## Detailed Command Transcripts and Observed Outputs

### Group A

#### A1. `interp_empty_array_pop_stops_tested_bindings_2026-12-23`

1. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_empty_accessor_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/compiler/backend/interpreter_empty_accessor_spec.spl outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
2. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_array_at_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/compiler/backend/interpreter_array_at_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
3. `env SIMPLE_LIB=src $RC86 run test/fixtures/compiler/seed_group2/empty_accessor/tested.spl`
   - Exit code: `0`
   - Observed (all 20 expected lines):
     `i64 3 8`, `i64 none 9 true`, `u8 3`, `u8 none 9`, `f64 0.1 1.1`, `f64 none 9.5`, `text q`, `text none`, `match 0`, `if val 0`, `match none`, `closure 4`, `closure 9`, `annotated some 4`, `annotated none 9`, `return 9 9 4 4`, `argument none some`, `field 9`, `call 9 false true true true`, `expect 3`
4. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/vpclean_r2d/empty_accessor_tested.spl`
   - Exit code: `0`
   - Observed: identical 20 expected lines (`i64 3 8` .. `expect 3`).
5. `for f in test/fixtures/compiler/seed_group2/empty_accessor/stop_*.spl; do env SIMPLE_LIB=src $RC86 run "$f"; done` (12 fixtures)
   - Exit codes: all `12/12` exited `1`
   - Observed:
     - `stop_first_annotated.spl`: `Interpret error ... first on empty array` (`rc=1`)
     - `stop_first_f64.spl`: `Interpret error ... first on empty array` (`rc=1`)
     - `stop_last_closure.spl`: `Interpret error ... last on empty array` (`rc=1`)
     - `stop_last_text.spl`: `Interpret error ... last on empty array` (`rc=1`)
     - `stop_pop_annotated.spl`: `Interpret error ... pop on empty array` (`rc=1`)
     - `stop_pop_argument.spl`: `Interpret error ... pop on empty array` (`rc=1`)
     - `stop_pop_field.spl`: `Interpret error ... pop on empty array` (`rc=1`)
     - `stop_pop_i64.spl`: `Interpret error ... pop on empty array` (`rc=1`)
     - `stop_pop_u8.spl`: `Interpret error ... pop on empty array` (`rc=1`)
     - `stop_slice_first.spl`: `Interpret error ... first on empty array` (`rc=1`)
     - `stop_slice_last.spl`: `Interpret error ... last on empty array` (`rc=1`)
     - `stop_slice_pop.spl`: `Interpret error ... pop on empty array` (`rc=1`)

#### A2. `seed_dotq_in_bool_place_reads_payload_2026-12-24`

1. `env SIMPLE_LIB=src $SEED run test/fixtures/repro/rel100_c21f/exists_bool_places.spl`
   - Exit code: `0`
2. `env SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/fixtures/repro/rel100_c21f/exists_bool_places.spl`
   - Exit code: `0`
3. `env SIMPLE_EXECUTION_MODE=interpret SIMPLE_JIT_SPEC_ENTRY=0 SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_dotq_in_bool_place_repro_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/bugs/seed_dotq_in_bool_place_repro_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_dotq_in_bool_place_repro_spec.spl`
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 2 passed, 0 failed, 0 skipped` / `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0`
5. `env SIMPLE_EXECUTION_MODE=interpret SIMPLE_JIT_SPEC_ENTRY=0 SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_dotq_in_bool_place_prevention_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/bugs/seed_dotq_in_bool_place_prevention_spec.spl outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0`
6. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_dotq_in_bool_place_prevention_spec.spl`
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 5 passed, 0 failed, 0 skipped` / `outcome=OK declared>=5 executed=5 passed=5 failed=0 skipped=0`

#### A3. `seed_int_in_float_container_reads_zero_2026-12-23`

1. `env SIMPLE_EXECUTION_MODE=interpret SIMPLE_JIT_SPEC_ENTRY=0 SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_int_in_float_container_repro_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/bugs/seed_int_in_float_container_repro_spec.spl outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0`
2. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_int_in_float_container_repro_spec.spl`
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 1 passed, 0 failed, 0 skipped` / `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0`
3. `env SIMPLE_EXECUTION_MODE=interpret SIMPLE_JIT_SPEC_ENTRY=0 SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_int_in_float_container_prevention_spec.spl`
   - Exit code: `0`
   - Observed: `SPEC FILE VERDICT: test/01_unit/bugs/seed_int_in_float_container_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_int_in_float_container_prevention_spec.spl`
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 2 passed, 0 failed, 0 skipped` / `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0`

#### A4. `seed_jit_if_val_over_optional_dict_binds_the_option_2026-12-24`

1. `env SIMPLE_LIB=src $SEED run test/fixtures/repro/boot_seed/if_val_over_optional_dict.spl`
   - Exit code: `0`, output: `dict 1` / `coalesce 1`
2. `env SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/fixtures/repro/boot_seed/if_val_over_optional_dict.spl`
   - Exit code: `0`, output: `dict 1` / `coalesce 1`
3. `env SIMPLE_LIB=src $SEED test test/01_unit/bugs/seed_jit_optional_dict_if_val_repro_spec.spl`
   - Exit code: `0`, `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0`
4. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_jit_optional_dict_if_val_repro_spec.spl`
   - Exit code: `0`, `[jit-spec-entry] ... executed on cranelift-jit: 1 passed, 0 failed, 0 skipped`
5. `env SIMPLE_LIB=src $SEED test test/01_unit/bugs/seed_jit_optional_dict_if_val_prevention_spec.spl`
   - Exit code: `0`, `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0`
6. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_jit_optional_dict_if_val_prevention_spec.spl`
   - Exit code: `0`, `[jit-spec-entry] ... executed on cranelift-jit: 1 passed, 0 failed, 0 skipped`

#### A5. `seed_jit_spec_entry_loses_failures_before_a_nested_group_2026-12-24`

1. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/fixtures/repro/boot_seed/jit_spec_entry_loses_failure_before_nested_group.spl`
   - Exit code: `1` (expected!)
   - Observed: `2 examples, 1 failures`, `[jit-spec-entry] ... executed on cranelift-jit: 1 passed, 1 failed, 0 skipped`, `SPEC FILE VERDICT: ... outcome=ERROR declared>=2 executed=2 passed=1 failed=1 skipped=0`
2. `env SIMPLE_LIB=src $SEED test test/01_unit/bugs/seed_jit_spec_entry_nested_group_repro_spec.spl`
   - Exit code: `0`, `outcome=OK declared>=1 executed=1 passed=1 failed=0 skipped=0`
3. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_jit_spec_entry_nested_group_repro_spec.spl`
   - Exit code: `0`, `[jit-spec-entry] ... executed on cranelift-jit: 1 passed, 0 failed, 0 skipped`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/bugs/seed_jit_spec_entry_nested_group_prevention_spec.spl`
   - Exit code: `0`, `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0`
5. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_EXECUTION_MODE=jit SIMPLE_LIB=src $SEED run test/01_unit/bugs/seed_jit_spec_entry_nested_group_prevention_spec.spl`
   - Exit code: `0`, `[jit-spec-entry] ... executed on cranelift-jit: 3 passed, 0 failed, 0 skipped`

#### A6. `jit_spec_below_lib_family_cannot_import_compiler_2026-12-24`

1. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_LIB=src $SEED run test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font_perf_evidence_spec.spl`
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 9 passed, 0 failed, 0 skipped` / `SPEC FILE VERDICT: test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font_perf_evidence_spec.spl outcome=OK declared>=9 executed=9 passed=9 failed=0 skipped=0 blocked=0 dropped=0`
2. `env SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1 SIMPLE_LIB=src $SEED run test/01_unit/lib/nogc_async_mut/io/io_driver_jit_spec.spl` (distinct family below `test/01_unit/lib/nogc_async_mut/` which also has its own `src/` folder)
   - Exit code: `0`
   - Observed: `[jit-spec-entry] ... executed on cranelift-jit: 3 passed, 0 failed, 0 skipped` / `SPEC FILE VERDICT: test/01_unit/lib/nogc_async_mut/io/io_driver_jit_spec.spl outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`

---

### Group B

#### B7. `hir_interpreter_reports_waiting_val_not_root_error_2026-12-23` — HELD (`verification_pending`)

1. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/vpclean_r2c/root_init_error.spl`
   - Exit code: `1` (expected)
   - Observed: `Interpret error in test.fixtures.repro.vpclean_r2c.root_init_error: test.fixtures.repro.vpclean_r2c.root_init_error_bad.bad: division by zero at test/fixtures/repro/vpclean_r2c/root_init_error_bad.spl:4:11`
2. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/vpclean_r2c/root_init_error_same_module.spl`
   - Exit code: `1` (expected)
   - Observed: `Interpret error in test.fixtures.repro.vpclean_r2c.root_init_error_same_module: test.fixtures.repro.vpclean_r2c.root_init_error_same_module.bad: division by zero at test/fixtures/repro/vpclean_r2c/root_init_error_same_module.spl:6:11`
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/hir_interpreter_root_init_error_spec.spl`
   - Exit code: `1` (**FAILED**)
   - Observed: `4 examples, 1 failure`: example 4 (`labels the first missing-binding error when no other root error exists`) failed with `expected hir error in cyc_miss: the module values 'a' and 'b' need each other for their first value to equal err: cyc_miss.a: undefined variable`.
4. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/imported_module_statements_run_spec.spl`
   - Exit code: `0`, `17 examples, 0 failures`
- **Disposition**: Left `verification_pending` (unmodified) because reproducer spec failed 1/4 examples.

#### B8. `interpreter_import_cycle_binding_reads_as_function_2026-12-23`

1. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/vpclean_r2c/mutual_cycle.spl`
   - Exit code: `0`, output: `seen 9 echo 9`
2. `env SIMPLE_LIB=src $RC86 run test/fixtures/compiler/import_cycle/main.spl`
   - Exit code: `0`, output: `seen 9`
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_import_cycle_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_backend_cross_module_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=28 executed=28 passed=28 failed=0 skipped=0 blocked=0 dropped=0`

#### B9. `interpreter_program_args_and_exit_unbound_2026-12-25`

1. `env SIMPLE_LIB=src $RC86 run <scratch>/probe_args_exit.spl alpha beta` (probe calling `rt_cli_get_args()` and `rt_exit(3)` when `words.len() == 3 and words[1] == "alpha" and words[2] == "beta"`)
   - Exit code: `3` (exact expected status)
   - Observed: `argc=3 w1=alpha w2=beta`
2. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_program_args_and_exit_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=10 executed=10 passed=10 failed=0 skipped=0 blocked=0 dropped=0`
3. `env SIMPLE_LIB=src $SEED test test/02_integration/app/cli/interpreted_program_exit_status_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/app/io/cli_run_spec_verdict_line_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=8 executed=8 passed=8 failed=0 skipped=0 blocked=0 dropped=0`

#### B10. `legacy_interpreter_index_error_texts_2026-12-23` — HELD (`verification_pending`)

1. `env SIMPLE_LIB=src $RC86 run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` (timeout 300s)
   - Exit code: `124` (**TIMED OUT** after finishing HIR lowering of 277 modules at 242.8s)
2. Retry `env SIMPLE_LIB=src $RC86 run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` (timeout 480s, `MemoryMax=5G`)
   - Exit code: `143` (**TERMINATED** during execution after printing group header `legacy core interpreter index errors and negative indices`)
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl`
   - Exit code: `0`, `4 examples, 0 failures`
4. `env SIMPLE_LIB=src $SEED test test/02_integration/compiler/data/attr_eval_order_parity_spec.spl`
   - Exit code: `0`, `5 examples, 0 failures`
- **Disposition**: Left `verification_pending` (unmodified) because the Stage-2 blocker command timed out / was terminated under the 5G memory scope.

#### B11. `selfhosted_array_literal_of_instances_untyped_2026-12-23` — HELD (`verification_pending`)

1. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/bugclose_r1/array_literal_of_instances_u64.spl`
   - Exit code: `0`, output: `declared 15`, `inferred 15`, `field 15`, `loop 15`
2. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/hir/array_literal_of_instances_type_spec.spl`
   - Exit code: `1` (**FAILED**)
   - Observed: `3 examples, 1 failure`: example 3 (`preserves narrow cast arrays and leaves empty, mixed, generic, and int arrays untyped`) failed with `expected Array(Box) to equal Infer`.
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/hir/if_arm_tuple_empty_array_prevention_spec.spl`
   - Exit code: `0`, `2 examples, 0 failures`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/hir/declared_call_binding_type_spec.spl`
   - Exit code: `0`, `3 examples, 0 failures`
- **Disposition**: Left `verification_pending` (unmodified) because reproducer spec failed 1/3 examples.

#### B12. `selfhosted_constructor_receiver_method_result_untyped_2026-12-23`

1. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/bugclose_r1/constructor_receiver_u64.spl`
   - Exit code: `0`, output: `local 15`, `direct 15`
2. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/bugclose_r1/unnamed_receiver_shapes_u64.spl`
   - Exit code: `0`, output (all 13/13 lines = `15`):
     `local 15`, `ctor 15`, `call 15`, `index 15`, `typedindex 15`, `paren 15`, `parenctor 15`, `chain 15`, `ctorchain 15`, `fieldlocal 15`, `fieldctor 15`, `fieldcall 15`, `fieldchain 15`
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/hir/foreign_impl_return_type_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=21 executed=21 passed=21 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/hir/declared_call_binding_type_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`

#### B13. `selfhosted_interp_comprehension_over_text_refused_2026-12-23`

1. `env SIMPLE_LIB=src $RC86 run test/fixtures/repro/bugclose_r1/comprehension_over_text.spl`
   - Exit code: `0`, output:
     `<a><é><한>`, `<x><y>`, `<a!><c!>`, `<F><I><E><L><D>`, `<a><+><b>`, `1 1`, `0`, `5`
2. `env SIMPLE_LIB=src $SEED run test/fixtures/repro/bugclose_r1/comprehension_over_text.spl`
   - Exit code: `0`, output identical to `rc.86` across all 8 lines.
3. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/backend/interpreter_for_in_text_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=7 executed=7 passed=7 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/interpreter/for_in_text_elements_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0`

#### B14. `selfhosted_run_expect_not_chain_field_access_2026-12-23`

1. `env SIMPLE_LIB=src SIMPLE_BINARY=$RC86 $RC86 run test/fixtures/repro/vpclean_r2b/expect_not_step.spl`
   - Exit code: `1` (exact expected blocker contract)
   - Observed:
     `not chain`
     `    it passes when different ... ok`
     `    it fails when equal ... FAILED`
     `      Error: Expected 3 to NOT equal 3`
     `SPEC FILE VERDICT: test/fixtures/repro/vpclean_r2b/expect_not_step.spl outcome=ERROR declared>=2 executed=2 passed=1 failed=1 in_development=0 blocked=0 dropped=0`
2. `env SIMPLE_LIB=src $SEED test test/01_unit/compiler/parser/expect_not_step_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0`
3. `env SIMPLE_LIB=src $SEED test test/01_unit/std/spec_expect_bool_shortcut_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0`
4. `env SIMPLE_LIB=src $SEED test test/01_unit/bugs/spec_expect_inline_comparison_argument_spec.spl`
   - Exit code: `0`, `SPEC FILE VERDICT: ... outcome=OK declared>=8 executed=8 passed=8 failed=0 skipped=0 blocked=0 dropped=0`
