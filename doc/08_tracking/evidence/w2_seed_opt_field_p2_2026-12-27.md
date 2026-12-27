# W2 Rust-Seed JIT/Interpreter Field-Mutation & Optional-Local-Method P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-JIT-OPT-FIELD-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `15f49db158`
**Work branch:** `work/rel100-w2-seed-opt-field-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Audit & Root Cause | Fix Applied | Recommended Disposition |
|--------|--------------------|-------------|-------------------------|
| `seed_jit_insert_into_field_array_lost_2026-12-23` | Canonical shard already `fixed` on `release/1.0.0` (`wave3a-p2p3-sweep`, 2026-12-27). Audited `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs`: `arr.insert(idx, item)` lowers to in-place `rt_array_insert` (preserving mutations on struct fields, class fields, nested fields, array elements, and locals) and returns a copy via `rt_array_copy` in expression position. Independently re-verified green in both interpreter and strict Cranelift JIT. | No compiler source change needed (already fixed on `release/1.0.0`). Added dual-engine audit regression `b1_field_and_element_array_insert_both_engines` in `src/compiler_rust/compiler/tests/seed_opt_field_p2.rs`. | **CLOSE** (already `fixed` in canonical shard; independently re-verified) |
| `seed_jit_optional_class_method_after_none_check_garbage_2026-12-23` | Canonical shard already `fixed` on `release/1.0.0` (`wave3a-p2p3-sweep`, 2026-12-27). Audited `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`is_nil_or_none` handles `None` alongside `nil`) and `src/compiler_rust/compiler/src/hir/lower/expr/mod.rs` (`optional_receiver_payload` unwraps optional struct/class/enum receivers via `rt_unwrap_or_self` for both locals and fields). Independently re-verified green in both interpreter and strict Cranelift JIT. | No compiler source change needed (already fixed on `release/1.0.0`). Added dual-engine audit regression `b2_optional_class_local_and_field_method_after_none_check_both_engines` in `src/compiler_rust/compiler/tests/seed_opt_field_p2.rs`. | **CLOSE** (already `fixed` in canonical shard; independently re-verified) |
| `seed_optional_struct_local_method_write_lost_2026-12-23` | Canonical shard was `open`. Verified pre-fix on `release/1.0.0`: strict Cranelift JIT already passed all 4 lanes (`bare 2 some 2 branch 2 annotated 2`), while the Rust seed **interpreter** dropped `me` writes (`1` instead of `2`) on `Point?` locals and places holding `Value::Enum { enum_name: "Option", variant: "Some", payload: Some(Object) }`. Root cause: (1) `evaluate_method_call_with_self_update` in `interpreter_method/mod.rs` only handled `Value::Object` directly and delegated `Value::Enum` to `evaluate_method_call_inner`; (2) `Option::Some` forwarding in `evaluate_method_call_inner` called `evaluate_method_call` instead of `evaluate_method_call_with_self_update`, discarding the updated inner receiver instead of re-wrapping it in `Option::Some(updated_inner)` into `ufcs_updated_recv`; (3) statement-level `handle_method_call_with_self_update_inner` in `interpreter_helpers/patterns.rs` had no `Expr::Identifier` arm for `Option::Some` receivers, so statement callers did not receive `(obj_name, new_self)` for frame/global write-back. | Updated `Option::Some` member-call forwarding in `src/compiler_rust/compiler/src/interpreter_method/mod.rs` to route through `evaluate_method_call_with_self_update` when `ufcs_updated_recv` is `Some(slot)`, restoring `__option_some_fwd_receiver__` even on error and re-wrapping any `updated_inner` into `Option::Some(new_inner)`. Added an `Expr::Identifier` `Option::Some` branch in `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs` so statement-level callers and module-global sync receive `(obj_name, new_self)`. Added Rust dual-engine tests in `src/compiler_rust/compiler/tests/seed_opt_field_p2.rs` and dedicated reproducer + prevention `_spec.spl` specs. | **CLOSE** |

---

## Bug 1: `seed_jit_insert_into_field_array_lost_2026-12-23`

### Audit & Findings
- Canonical shard status on `release/1.0.0` at `15f49db158`: `fixed`.
- Confirmed `src/compiler_rust/compiler/src/mir/lower/lowering_expr_method.rs` lowers `arr.insert(idx, item)` to in-place `rt_array_insert`, and copies only when the expression result is consumed (`rt_array_copy`).
- Confirmed all 3 reproducer/group2 fixtures match exactly in both `SIMPLE_EXECUTION_MODE=interpreter` and `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1`:
  - `test/fixtures/repro/rel100_p3p4_sdk/seed_jit_field_array_insert.spl`: `3 3` (`rc=0` in both modes)
  - `test/fixtures/compiler/seed_group2/insert_places.spl`: exact 6-line match (`rc=0` in both modes)
  - `test/fixtures/compiler/seed_group2/editor_lines.spl`: exact 3-line match (`true z,b,c`, `true z,n,b,c`, `true z,n,b,c,end 4`, `rc=0` in both modes)

### Verification Evidence
- **Rust unit/integration tests:**
  - `cargo test -p simple-compiler --test field_array_insert_jit`: `11 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_opt_field_p2 b1_`: `1 passed; 0 failed`
- **Distinct existing `_spec.spl` passing paths (rebuilt seed binary, `--mode=interpreter --no-db`):**
  - `test/01_unit/bugs/seed_result_default_none_guard_insert_spec.spl`: `executed=5 passed=5 failed=0` (exercises both `interpreter` and `jit` subprocesses)
  - `test/01_unit/bugs/seed_jit_field_array_insert_prevention_spec.spl`: `executed=2 passed=2 failed=0`

---

## Bug 2: `seed_jit_optional_class_method_after_none_check_garbage_2026-12-23`

### Audit & Findings
- Canonical shard status on `release/1.0.0` at `15f49db158`: `fixed`.
- Confirmed `is_nil_or_none` (`hir/lower/stmt_lowering.rs`) recognizes `None` in presence/absence guards (`!= None`, `== None`) and `optional_receiver_payload` (`hir/lower/expr/mod.rs`) unwraps optional class/struct/enum receivers via `rt_unwrap_or_self` for both locals and fields.
- Confirmed all 3 reproducer/group2 fixtures match exactly in both `SIMPLE_EXECUTION_MODE=interpreter` and `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1`:
  - `test/fixtures/repro/rel100_p3p4_sdk/seed_jit_optional_method.spl`: `opt_method 5` / `opt_var 8` (`rc=0` in both modes)
  - `test/fixtures/compiler/seed_group2/none_guard.spl`: `5 / 5 / 5 / 7 -1 / 8 5` (`rc=0` in both modes)
  - `test/fixtures/compiler/seed_group2/optional_receiver.spl`: exact 10-line match (`rc=0` in both modes)

### Verification Evidence
- **Rust unit/integration tests:**
  - `cargo test -p simple-compiler --test seed_opt_field_p2 b2_`: `1 passed; 0 failed`
  - `cargo test -p simple-compiler --test optional_call_argument`: `20 passed; 0 failed`
- **Distinct existing `_spec.spl` passing paths (rebuilt seed binary, `--mode=interpreter --no-db`):**
  - `test/01_unit/bugs/seed_result_default_none_guard_insert_spec.spl`: `executed=5 passed=5 failed=0` (exercises both `interpreter` and `jit` subprocesses)
  - `test/01_unit/bugs/seed_jit_optional_class_method_prevention_spec.spl`: `executed=2 passed=2 failed=0`

---

## Bug 3: `seed_optional_struct_local_method_write_lost_2026-12-23`

### Findings & Fix
- **Pre-fix reproduction:** Running `b3_optional_struct_local_me_method_write_lanes_both_engines` and `b3_optional_struct_places_expr_loop_nested_and_global_both_engines` against `origin/release/1.0.0` confirmed:
  - Strict Cranelift JIT already passed both tests (`0`).
  - Rust seed interpreter failed with `left: 1, right: 0` on `a.x != 2` (and `left: 2, right: 0` on `a.x != 15` in expression position), confirming the exact lost-write defect on `Option::Some(struct)` receivers.
- **Files modified:**
  - `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: in `evaluate_method_call_inner`, when `enum_name == "Option" && variant == "Some"` forwards a user method to its payload and `ufcs_updated_recv` is `Some(slot)` (called from `evaluate_method_call_with_self_update`), invoke `evaluate_method_call_with_self_update` on `__option_some_fwd_receiver__`, restore/remove the temporary binding before propagating any error, and re-wrap any `Some(new_inner)` update into `*slot = Some(Value::Enum { enum_name: "Option", variant: "Some", payload: Some(Box::new(new_inner)) })`.
  - `src/compiler_rust/compiler/src/interpreter_helpers/patterns.rs`: in `handle_method_call_with_self_update_inner`, added an `Expr::Identifier` arm for `Option::Some` local/module-global receivers that delegates to `evaluate_method_call_with_self_update` and returns `(result, updated_self.map(|v| (obj_name.clone(), v)))` so statement-level callers and module-global sync persist the updated option slot.
  - `src/compiler_rust/compiler/tests/seed_opt_field_p2.rs`: added `b3_optional_struct_local_me_method_write_lanes_both_engines` and `b3_optional_struct_places_expr_loop_nested_and_global_both_engines` covering all 4 lanes (`bare`, `some`, `branch`, `annotated`), expression-position return + write-back, nested optional calls in arguments, struct fields, class fields, array elements, loops, module globals, and `is_some`/`is_none`.
  - `test/01_unit/compiler/seed/seed_optional_struct_local_method_write_repro_spec.spl` and `test/01_unit/compiler/seed/seed_optional_struct_local_method_write_prevention_spec.spl`: added dedicated reproducer and prevention specs verifying both direct execution and rebuilt-seed interpreter + strict JIT parity on `local_write_lanes.spl`, `main.spl`, and `shapes.spl`.

### Verification Evidence
- **Reproducer & parity fixtures (rebuilt seed binary, both `interpreter` and strict `jit`):**
  - `test/fixtures/repro/optional_struct_method/local_write_lanes.spl`: `bare 2 some 2 branch 2 annotated 2` (`rc=0` in both modes)
  - `test/fixtures/repro/optional_struct_method/main.spl`: `struct 8 / shifted 9 9 / annotated 4 4` (`rc=0` in both modes)
  - `test/fixtures/compiler/optional_struct_method/shapes.spl`: exact 9-line match (`rc=0` in both modes)
- **Rust unit & integration tests:**
  - `cargo test -p simple-compiler --test seed_opt_field_p2`: `4 passed; 0 failed` (`b3_*`: `2 passed; 0 failed`)
  - `cargo test -p simple-compiler --test interpreter_me_nested_mutation`: `14 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_me_method_field_push_in_place`: `4 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_field_writeback_no_dead_alias_copy`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_frame_global_write_and_me_chain`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test interpreter_owned_global_method_match_writeback`: `4 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_param_ufcs_p2`: `6 passed; 0 failed`
  - `cargo test -p simple-compiler --test seed_jit_opt_list_p2`: `7 passed; 0 failed`
  - `cargo test -p simple-compiler --test value_struct_container_field_alias`: `7 passed; 0 failed`
  - `cargo test -p simple-compiler --test optional_aggregate_copy_jit`: `2 passed; 0 failed`
  - `cargo test -p simple-compiler --test option_payload_pattern_jit`: `1 passed; 0 failed`
- **Distinct `_spec.spl` passing paths (rebuilt seed binary, `--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` exercising both interpreter and strict JIT):**
  - Reproducer: `test/01_unit/compiler/seed/seed_optional_struct_local_method_write_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - Prevention: `test/01_unit/compiler/seed/seed_optional_struct_local_method_write_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - Existing regression: `test/01_unit/compiler/backend/seed_me_writeback_followups_spec.spl`: `executed=39 passed=39 failed=0`

---

## Tracker Close Evidence Mapping (for Single-Writer Closure)

- `seed_jit_insert_into_field_array_lost_2026-12-23` (**CLOSE** — already `fixed` in shard; re-verified):
  `close_evidence reproducer=test/01_unit/bugs/seed_result_default_none_guard_insert_spec.spl prevention=test/01_unit/bugs/seed_jit_field_array_insert_prevention_spec.spl`
- `seed_jit_optional_class_method_after_none_check_garbage_2026-12-23` (**CLOSE** — already `fixed` in shard; re-verified):
  `close_evidence reproducer=test/01_unit/bugs/seed_result_default_none_guard_insert_spec.spl prevention=test/01_unit/bugs/seed_jit_optional_class_method_prevention_spec.spl`
- `seed_optional_struct_local_method_write_lost_2026-12-23` (**CLOSE**):
  `close_evidence reproducer=test/01_unit/compiler/seed/seed_optional_struct_local_method_write_repro_spec.spl prevention=test/01_unit/compiler/seed/seed_optional_struct_local_method_write_prevention_spec.spl`
