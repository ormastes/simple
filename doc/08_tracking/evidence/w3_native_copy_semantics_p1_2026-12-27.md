# Lane W3-NATIVE-COPY-SEMANTICS-P1 Evidence Receipt (2026-12-27)

- **Branch:** `work/rel100-w3-native-copy-p1-20261227` (base `origin/release/1.0.0`, commit `ac1db67ef9`)
- **Scope:** Audit, fix, and verify 3 P1 native value-semantics / copy bugs without editing canonical bug shards (`doc/08_tracking/bug/db/*.sdn` / `doc/08_tracking/bug/bug_db.sdn` — single-writer rule):
  1. `native_returned_struct_is_not_copied_2026-12-26`
  2. `native_record_element_binding_shares_2026-12-23`
  3. `native_returned_array_param_aliases_caller_2026-12-23`
- **Verification harness:**
  - Seed interpreter unit specs: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db`
  - Native AOT LLVM compilation + execution with glibc `mallopt(M_PERTURB, 165)` and full release passes (`driver_mir_release_passes`) via `test.helpers.native_program_run.native_program_output`

---

## Summary Table

| Bug ID | Root Cause / Audit Finding | Code Fixed in This PR | Remaining Blocker | Recommended Disposition |
|---|---|---|---|---|
| `native_returned_struct_is_not_copied_2026-12-26` | All 3 scalar return/match struct-copy paths (implicit tail return, explicit `return`, match-arm `var d = b`) and enum-payload return (`of(n)`) are already fixed on `release/1.0.0` (PR #21316). Added generic-struct return HIR type-arg propagation so returning a held `Gen<In>` also deep-copies `v: In`. Remaining failure on `returned_struct_is_a_copy.spl` is strictly the `[i64]` array field (`xs.len() == 1` on lines 1–6). | Yes (extended tail/explicit return & `I64`-cast match-arm paths to preserve generic type arguments for deep value-struct field copies) | Array-field copy/release in `copy_struct_value_recursive_tracked_v1` — blocked by `native_array_store_shares_source_2026-12-23` and `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` §6 (M6: copy must land together with release). | **STAYS BLOCKED** (on `native_array_store_shares_source_2026-12-23` / M6) |
| `native_record_element_binding_shares_2026-12-23` | Two distinct parts: **(A) Generic record field copy residual** (`generic_field.spl`, shard log 13) — `copy_struct_value_recursive_tracked_v1` ignored per-local generic field instantiations because `struct_field_type_name` intentionally leaves bare `T` slots empty (`50 50 140 70` vs expected `5 50 75 5`). **FIXED NOW.** **(B) Container element / store / opened-optional bindings** (`repro.spl`, `stores.spl`, `copied_record_contents.spl`) — governed by Decision 29 (counted `W-RECORD-ALIAS` advisory -> census -> store-back fixes in `src/compiler/99.loader/loader/module_loader.spl:706,:964` where `JitInstantiator` is a `struct` -> bound-copy release on method calls & non-LLVM lanes -> switch) and M6 array-field release. | Yes — fixed generic record field recursive copy (`copy_struct_value_recursive_tracked_v1`), `I64` cast metadata propagation (`maybe_copy_struct_value`), Site-F generic constructor snapshot (`switch_operators_calls.spl`), and generic return type-arg preservation (`function_lowering.spl`, `expr_dispatch.spl`). `generic_field.spl` now prints `5 50 75 5` natively. | Container-element / store / opened-optional binding switch blocked by Decision 29 prerequisites (census, `module_loader.spl:706,:964` store-back, bound-copy release after method calls & non-LLVM builds) + `W-RECORD-ALIAS` advisory contract (`record_alias_advisory_spec.spl`) + M6 array-field release. | **STAYS BLOCKED** (generic record field copy residual **RESOLVED**; main container-element/store switch remains blocked on Decision 29 & M6) |
| `native_returned_array_param_aliases_caller_2026-12-23` | `open_returned_param_alias.spl` still prints `99 3 99 3` natively (expected `99 3 10 2`). Callee-side copy was rejected (146 compiler return sites in hot loops would leak); caller-side copy (Fable decision 2026-12-23) requires cross-module parameter-return summary, assign-back elision (`acc = f(acc, x)`), unnamed call-result handling (`held().push(9)`), and coordinated `Drop`/release lowering per `unified_memory_model_plan.md` §6 (M6). | None (correctly held pending M6) | Cross-module returned-param summary + coordinated array `Drop`/release (M6 / `native_array_store_shares_source_2026-12-23`). | **STAYS BLOCKED** (on M6 / `native_array_store_shares_source_2026-12-23`) |

---

## Detailed Findings & Fixes

### 1. `native_returned_struct_is_not_copied_2026-12-26`

- **Live native probe (`test/fixtures/repro/struct_values/returned_struct_is_a_copy.spl`):**
  ```text
  plain variable      0 1
  optional, match     0 1
  optional, unwrap    0 1
  field of a class    0 1
  optional field      0 1
  result kept in var  0 1
  match, then var     0
  ```
- **Audit result:**
  - All 7 scalar field checks (`n == 0`) already pass natively via PR #21316 (`function_lowering.spl:1726-1755`, `expr_dispatch.spl:9141-9167`, `mir_lowering_stmts.spl:1503-1535`).
  - Enum payload match-arm return (`of(n)` in `test/fixtures/compiler/record_element_binding/copied_record_contents.spl`) also already passes natively (`enum changed 1 1 1 n 1 1 1`).
  - **Gap closed in this PR:** Returning a held generic value struct (`fn get_gen_tail() -> Gen<In>: held_gen`, `fn get_gen_exp() -> Gen<In>: return held_gen`) or match-binding `Gen<In>?` (`match held_opt: case Some(b): var d = b`) now preserves the concrete `HirType` arguments (`Gen<In>`) across `function_lowering.spl`, `expr_dispatch.spl`, and `maybe_copy_struct_value`'s `MirTypeKind.I64` cast so `copy_struct_value_recursive_tracked_v1` deep-copies `v: In`.
  - **Remaining blocker:** `Box.xs: [i64]` remains shared (`xs.len() == 1` on the first 6 lines) because `copy_struct_value_recursive_tracked_v1` does not copy `[T]` array fields. Copying array fields inside every struct copy without M6 coordinated array-field drop/release would leak every array field across Stage 2 bootstrap (`HirModule`, `MirFunction`, `MirBlock`, etc.) and violates `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` §6.
- **Passing existing/added `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/mir/native_returned_struct_tail_copy_spec.spl` — **10/10 PASS**
  - `test/01_unit/compiler/mir/native_returned_struct_explicit_copy_spec.spl` — **9/9 PASS** (includes native LLVM execution of `returned_struct_is_a_copy.spl`)
  - `test/01_unit/compiler/mir/native_generic_record_field_copy_prevention_spec.spl` — **1/1 PASS** (native LLVM execution covering tail/explicit/match-arm returns of held `Gen<In>`)
  - `test/01_unit/compiler/50.mir/returned_struct_free_spec.spl` — **14/14 PASS**
  - `test/01_unit/compiler/50.mir/returned_struct_nested_free_spec.spl` — **9/9 PASS**
- **Recommended disposition:** **STAYS BLOCKED** on `native_array_store_shares_source_2026-12-23` (M6).

---

### 2. `native_record_element_binding_shares_2026-12-23`

- **Live native probes before fix:**
  - `test/fixtures/compiler/record_element_binding/generic_field.spl`: `50 50 140 70` (expected `5 50 75 5`)
  - `test/fixtures/compiler/record_element_binding/repro.spl`: `literal 9`, `typed literal 9`, `call 9`, `param 9 typed 9`, `field 9 1`, `loop 9`, `dict 9`
  - `test/fixtures/compiler/record_element_binding/stores.spl`: `assign 5 5`, `assign field 6 6`, `store field 9 9`, `store element 10`, `push 11`
  - `test/fixtures/compiler/record_element_binding/copied_record_contents.spl`: `enum` line passes (`enum changed 1 1 1 n 1 1 1`); array-in-struct lines (`push`, `set`, `nest`, `local`) and `var x0 = xs[0]` (`list`) still alias.
- **Fix implemented in this PR (Generic Record Field Copy Residual — shard log 13):**
  1. `src/compiler/50.mir/mir_lowering_stmts.spl`:
     - In `copy_struct_value_recursive_tracked_v1`: when a field is declared as a bare type parameter (`hir_type_is_bare_type_param`), resolve the concrete per-local field `HirType` via `generic_instance_field_hir_arg(generic_owner_key, init_local, cfi)` (falling back to `generic_instance_field_types` + `generic_instance_field_struct_names` ONLY when the recorded MIR type is `MirTypeKind.Struct(_)`). Recursively copy value `Struct` instantiations (and trait objects via `copy_native_trait_value`), while strictly excluding `Class` (keeps reference identity), `Enum`, `Optional`, `Result`, `Array`, `Unit`/custom primitives, bare `TypeParam` (erased generic bodies), and cycles (`copy_chain.len() < 8` for nested generic specializations like `Gen<Gen<In>>`). Also propagate substituted `HirType` (`generic_instance_field_substituted`) onto nested generic struct fields like `Outer<In>.mid: Mid<In>`.
     - In `maybe_copy_struct_value` (`MirTypeKind.I64` cast arm): propagate `copy_local_hir_type_metadata`, `generic_instance_field_types`, and `generic_instance_field_struct_names` onto `copy_source` so match-arm bindings of `Gen<In>?` preserve generic instance metadata.
  2. `src/compiler/50.mir/_MirLowering/function_lowering.spl` & `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`:
     - Preserve concrete declared generic return `HirType` arguments on the returned local before `maybe_copy_struct_value` when copying held generic structs on implicit tail returns and explicit `return`s.
  3. `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`:
     - Extend constructor Site-F value-struct snapshot to resolve bare `TypeParam` fields through `construct_bindings` (guarded by `rsf_value_struct_layout_key_v1` and `not chosen_moves`) so `Gen(v: orig, n: 1)` isolates `orig` identically to non-generic structs.
- **Live native verification after fix:**
  - `test/fixtures/compiler/record_element_binding/generic_field.spl` prints **`5 50 75 5`** natively (matches interpreter!).
  - Full prevention matrix (`ctor`, `ret`, `opt`, `outer`, `double`, `int`, `text`, `class`, `enum`, `opt_in`, `unit`, `erased`) passes natively with AOT LLVM release passes + `M_PERTURB`.
- **Why the remaining container-element / store switch stays blocked:**
  - Decision 29 requires: counted `W-RECORD-ALIAS` / `W-RECORD-ALIAS-POSSIBLE` advisory -> census -> updating compiler sites that rely on in-place mutation through fetched structs (`src/compiler/99.loader/loader/module_loader.spl:706` and `:964`, where `JitInstantiator` in `src/compiler/99.loader/loader/jit_instantiator.spl:144` is a `struct` returned by `moduleloader_ensure_jit`) -> releasing bound copies after method calls and on non-AOT-LLVM builds -> switch.
  - `test/01_unit/compiler/50.mir/mir_verify/record_alias_advisory_spec.spl` (12/12 PASS) pins the active `W-RECORD-ALIAS` advisory contract prior to the switch.
- **Passing existing/added `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/mir/native_generic_record_field_copy_repro_spec.spl` — **2/2 PASS** (MIR + native LLVM `5 50 75 5`)
  - `test/01_unit/compiler/mir/native_generic_record_field_copy_prevention_spec.spl` — **1/1 PASS** (native LLVM 12-case matrix)
  - `test/01_unit/compiler/50.mir/mir_verify/record_alias_advisory_spec.spl` — **12/12 PASS**
  - `test/01_unit/compiler/mir/generic_field_text_default_native_repro_spec.spl` — **1/1 PASS**
  - `test/01_unit/compiler/mir/nogc_short_parameter_no_copy_spec.spl` — **3/3 PASS**
  - `test/01_unit/compiler/borrow/iso_move_return_spec.spl` — **7/7 PASS**
- **Recommended disposition:** **STAYS BLOCKED** (note in shard: generic record field copy residual `generic_field.spl` is now fixed & verified; remaining container-element / store / opened-optional switch remains blocked on Decision 29 & M6).

---

### 3. `native_returned_array_param_aliases_caller_2026-12-23`

- **Live native probe (`test/fixtures/compiler/native_elements/open_returned_param_alias.spl`):**
  ```text
  99 3 99 3
  ```
  (Expected interpreter result: `99 3 10 2`.)
- **Audit result:**
  - Confirmed NOT a stale/already-fixed bug: native lowering still treats call results as fresh (`mir_expr_kind_may_alias_place` returns `false` for ordinary `Call`), so `var m = same(c)` binds `m` directly to `c`'s `SplArray` handle without copying.
  - Confirmed genuinely blocked by M6 (`native_array_store_shares_source_2026-12-23`, `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md` §6):
    - Callee-side copy is rejected (146 return sites in `src/compiler` return their own array parameter in hot loops, leaking on every call).
    - Caller-side copy (Fable decision 2026-12-23) is on hold until cross-module returned-parameter summary, assign-back elision (`acc = f(acc, x)`), unnamed call-result handling (`held().push(9)`), and coordinated `Drop`/release lowering land together under M6 (`returned_struct_free_v1.spl`'s `array_release_syms` only handles non-escaping literals/fresh-array calls under AOT LLVM, not general escaped/returned array bindings).
- **Passing existing `_spec.spl` paths (`>= 2` distinct):**
  - `test/01_unit/compiler/50.mir/array_move_lowering_spec.spl` — **63/63 PASS** (array move/copy lowering baseline)
  - `test/01_unit/compiler/backend/interpreter_array_reverse_spec.spl` — **16/16 PASS** (interpreter oracle reference cited in shard log 3)
- **Recommended disposition:** **STAYS BLOCKED** (on M6 / `native_array_store_shares_source_2026-12-23`).

---

## Total Verification Summary

All **12 spec files** executed cleanly with **147/147 passed, 0 failed, 0 skipped**:
1. `test/01_unit/compiler/mir/native_generic_record_field_copy_repro_spec.spl`: 2/2 PASS
2. `test/01_unit/compiler/mir/native_generic_record_field_copy_prevention_spec.spl`: 1/1 PASS
3. `test/01_unit/compiler/mir/native_returned_struct_tail_copy_spec.spl`: 10/10 PASS
4. `test/01_unit/compiler/mir/native_returned_struct_explicit_copy_spec.spl`: 9/9 PASS
5. `test/01_unit/compiler/50.mir/mir_verify/record_alias_advisory_spec.spl`: 12/12 PASS
6. `test/01_unit/compiler/50.mir/returned_struct_free_spec.spl`: 14/14 PASS
7. `test/01_unit/compiler/50.mir/returned_struct_nested_free_spec.spl`: 9/9 PASS
8. `test/01_unit/compiler/mir/nogc_short_parameter_no_copy_spec.spl`: 3/3 PASS
9. `test/01_unit/compiler/borrow/iso_move_return_spec.spl`: 7/7 PASS
10. `test/01_unit/compiler/mir/generic_field_text_default_native_repro_spec.spl`: 1/1 PASS
11. `test/01_unit/compiler/50.mir/array_move_lowering_spec.spl`: 63/63 PASS
12. `test/01_unit/compiler/backend/interpreter_array_reverse_spec.spl`: 16/16 PASS
