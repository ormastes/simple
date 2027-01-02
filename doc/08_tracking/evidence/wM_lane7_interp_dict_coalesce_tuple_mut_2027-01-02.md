# Wave M Lane 7 Evidence: HIR Interpreter Dict Coalesce (`c[k] ?? default`) and `mut` Tuple-Element Copy-Back

Date: 2027-01-02
Branch: `work/rel100-wM-lane7-interp-dict-coalesce-and-tuple-mut`
Base: `origin/release/1.0.0`
Admitted Stage-2 LLVM Binary (`S2_WI`): `/home/yoon/dev/wt-rel100-wA-lane1/build/stage2_wI_all_out/stage2/x86_64-unknown-linux-gnu/simple` (`source_sha=6082bb045e`, `candidate_sha256=8174f449ba826051e0bb3e93dda59d7d8cf8f772115fd817c0d2053f2c7c4bda`)

## 1. Live Reproduction Before Fix

1. **`c[k] ?? default` missing dict key (`natural_forms_spec.spl` F6):**
   - Command: `TMPDIR="$PWD/build/tmp_gate" $S2_WI run test/01_unit/compiler/workaround_removal/natural_forms_spec.spl`
   - Observed: first 5 examples passed, 6th example failed with:
     `Runtime error in test/01_unit/compiler/workaround_removal/natural_forms_spec.spl: Interpret error in test.01_unit.compiler.workaround_removal.natural_forms_spec: dict key not found: kind at test/01_unit/compiler/workaround_removal/natural_forms_spec.spl:31:5`
   - Pre-fix in-process HIR interpreter reproducer `test/01_unit/compiler/backend/interp_dict_index_coalesce_repro_spec.spl`: **0/3 passed, 3/3 failed**.

2. **`mut` tuple-element copy-back (`list_param_write_without_mut_lost_under_run_2026-12-29.md:40`):**
   - Pre-fix in-process HIR interpreter reproducer `test/01_unit/compiler/backend/interp_mut_tuple_element_copyback_repro_spec.spl`: **0/3 passed, 3/3 failed** (`wipe(t.0)` / `wipe(t.1)` silently lost writes; `t.0.push(9)` and `t.0[0] = 99` failed with `index assignment target must be an array or dict`).

## 2. Root Causes & Fixes

### Bug 1: HIR interpreter `c[k] ?? default` missing dict key
- **Root cause:** `eval_null_coalesce` in `src/compiler/70.backend/backend/interpreter_optional.spl` evaluated `left` unconditionally through `self.eval_expr(left, ctx)?`, which dispatched `HirExprKind.Index` to `eval_index_expr` -> `read_index_value` (`src/compiler/70.backend/backend/interpreter_places.spl:910`), raising `BackendError.runtime_error("dict key not found: ...")` before `??` could coalesce the absent lookup to `right`.
- **Fix:**
  - Added `eval_index_expr_allow_dict_miss_v1` in `src/compiler/70.backend/backend/interpreter_places.spl`: evaluates dict index chains (`d[k]`, nested `d[k1][k2]`) returning `(Value.Nil, true)` on missing dict key while preserving Decision 32 (`dictionary key is absent` for `None`/`nil` keys), invalid key type errors, and non-dict indexing errors (array/tuple/string OOB, unopened optional indexing).
  - Added `eval_optional_probe_expr_v1` and `eval_null_coalesce_inner` in `src/compiler/70.backend/backend/interpreter_optional.spl`, wiring `eval_null_coalesce`, `eval_let_init` (`ExistsCheck`), `eval_exists`, `eval_exists_for_interp`, `eval_try`, and `eval_optional_chain` through optional dict-miss probing while leaving standalone `d[k]` on `eval_index_expr` (`dict key not found` contract intact).
  - Updated `test/01_unit/compiler/backend/stage4_contracts_provider_spec.spl` calibration step to verify both bare `counts["simple_contract_check"]` -> `error:dict key not found: simple_contract_check` and `counts["simple_contract_check"] ?? 0` -> `int:1`.

### Bug 2: HIR interpreter `mut` tuple-element copy-back gap
- **Root cause:** HIR lowers `t.0` to `HirExprKind.Index(t, IntLit(0))`. During `copyout_finish` -> `write_back` -> `store_place` -> `assign_compound_place`, `Value.Tuple` was unhandled in both the `Value.Object` field-index fast path and the general `HirExprKind.Index` container match, returning `BackendError.not_implemented("index assignment target must be an array or dict")`, which `copyout_finish` swallowed as best-effort. Direct `HirExprKind.TupleIndex` nodes were also unhandled in place/copyout helpers.
- **Fix:**
  - Added `Value.Tuple` element write-back (bounds-checked, compound assign op aware, recursively storing rebuilt `Value.Tuple` via `store_place` / `write_ref_value` / `ctx.env.store.set_field`) in both paths of `assign_compound_place` in `src/compiler/70.backend/backend/interpreter_places.spl`.
  - Added `HirExprKind.TupleIndex` support across `interpreter_places.spl` (`assign_compound_place`, `pin_place_root`, `eval_place_behind_call`, `interp_place_has_range`, `interp_place_root_runs_code`, `resolve_assign_slot_type`, plus `HirTypeKind.Tuple` under `HirExprKind.Index` in `resolve_assign_slot_type`), `interpreter_control.spl` (`copyout_pin_place`, `copyout_prepin_place`, `copyout_place_kind`, `write_back_place`), and `interpreter_calls.spl` (`interp_copyout_pin_candidate`, `interp_expr_rooted_at`, `interp_copyout_prepin_needed`).
  - Updated `c29` in `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl` from `"1"` to `"9"`.
  - Updated `doc/08_tracking/bug/list_param_write_without_mut_lost_under_run_2026-12-29.md` and `.sdn` investigation log (keeping bug `open` for remaining exported census items and compiler enforcement).

## 3. Verification Results (Post-Fix)

| Spec | Passed / Executed | Notes |
| --- | --- | --- |
| `test/01_unit/compiler/backend/interp_dict_index_coalesce_repro_spec.spl` | 3 / 3 | Failed 0/3 before fix |
| `test/01_unit/compiler/backend/interp_dict_index_coalesce_prevention_spec.spl` | 6 / 6 | Covers falsy/empty values, `Dict<text, text?>`, chained `??`, `if val`, `.?`, `?`, bare `d[missing]`, Decision 32, array OOB |
| `test/01_unit/compiler/backend/interp_mut_tuple_element_copyback_repro_spec.spl` | 3 / 3 | Failed 0/3 before fix |
| `test/01_unit/compiler/backend/interp_mut_tuple_element_copyback_prevention_spec.spl` | 3 / 3 | Covers `both(t.0, t.1)`, nested `t.0.1`, struct/class/array/`Result!` tuple containers, `me` method & dict in tuple, non-`mut` isolation |
| `test/01_unit/compiler/backend/stage4_contracts_provider_spec.spl` | 5 / 5 | Bare missing read + coalesced read + symbol closure |
| `test/01_unit/compiler/backend/interpreter_missing_dict_key_message_spec.spl` | 3 / 3 | Plain missing key error format preserved |
| `test/01_unit/compiler/backend/interpreter_dict_contains_spec.spl` | 5 / 5 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_dict_int_keys_repro_spec.spl` | 2 / 2 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_tuple_dict_key_spec.spl` | 8 / 8 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_option_tuple_index_spec.spl` | 4 / 4 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_option_equality_spec.spl` | 4 / 4 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_option_record_field_spec.spl` | 3 / 3 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_optional_result_payload_spec.spl` | 4 / 4 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_tier1_behavior_spec.spl` | 5 / 5 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_mut_param_copyout_direct_spec.spl` | 2 / 2 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_mut_field_place_arg_repro_spec.spl` | 2 / 2 | 0 regressions |
| `test/01_unit/compiler/backend/interpreter_mut_field_place_arg_prevention_spec.spl` | 3 / 3 | 0 regressions |
| `test/01_unit/compiler/backend/interp_absent_option_eq_nil_spec.spl` | 3 / 3 | 0 regressions |
| `test/01_unit/compiler/backend/interp_some_pattern_plain_optional_repro_spec.spl` | 3 / 3 | 0 regressions |
| `test/01_unit/compiler/backend/interp_some_pattern_plain_optional_prevention_spec.spl` | 2 / 2 | 0 regressions |

## 4. Carbon Pack Version & Mandatory Gates

- `config/build/carbon_lib_packs.sdn`: bumped `compiler_codegen` `2.143.1` -> `2.144.0` (`abi_minor` `143` -> `144`) for the additive `InterpreterBackendImpl` methods; resealed (`xxh3_5509bfa4fc8bb0b0`).
- `doc/08_tracking/bug/db/list_param_write_without_mut_lost_under_run_2026-12-29.sdn`: updated `updated_at` and appended investigation log entry `3`; resealed (`xxh3_a682c7e23a569b58`).
- All 8 mandatory gates run and verified green before push & merge.
