# synthetic_merge_slot_param_offset_prevention_spec

> Prevention spec for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# synthetic_merge_slot_param_offset_prevention_spec

Prevention spec for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/synthetic_merge_slot_param_offset_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Prevention spec for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.
Guards that `alloc_merge_slot` in `stored_array_copy.rs` and `present_any_as_bool_arg`
in `lowering_expr_call.rs` offset `LocalAddr` indices by `func.params.len() +`,
retains both Rust regression tests, and verifies multi-parameter runtime execution.

## Scenarios

### Synthetic MIR merge slot parameter offset prevention

#### offsets alloc_merge_slot and present_any_as_bool_arg by func.params.len()

- Inspect stored_array_copy.rs and lowering_expr_call.rs for func.params.len() offset
   - Expected: copy_src contains `let local_index = func.params.len() + func.locals.len();`
   - Expected: call_src contains `let local_index = func.params.len() + func.locals.len();`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect stored_array_copy.rs and lowering_expr_call.rs for func.params.len() offset")
val copy_src = file_read("src/compiler_rust/compiler/src/mir/lower/stored_array_copy.rs")
val call_src = file_read("src/compiler_rust/compiler/src/mir/lower/lowering_expr_call.rs")
expect(copy_src.contains("let local_index = func.params.len() + func.locals.len();")).to_equal(true)
expect(call_src.contains("let local_index = func.params.len() + func.locals.len();")).to_equal(true)
```

</details>

#### retains Rust MIR/JIT regression tests for both merge-slot sites

- Inspect value_struct_container_field_alias.rs and bool_parameter_presence_jit.rs
   - Expected: alias_src contains `fn alloc_merge_slot_in_parameterized_for_loop_does_not_clobber_loop_index()`
   - Expected: bool_src contains `fn bool_arg_merge_slot_in_parameterized_for_loop_does_not_clobber_loop_index()`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect value_struct_container_field_alias.rs and bool_parameter_presence_jit.rs")
val alias_src = file_read("src/compiler_rust/compiler/tests/value_struct_container_field_alias.rs")
val bool_src = file_read("src/compiler_rust/compiler/tests/bool_parameter_presence_jit.rs")
expect(alias_src.contains("fn alloc_merge_slot_in_parameterized_for_loop_does_not_clobber_loop_index()")).to_equal(true)
expect(bool_src.contains("fn bool_arg_merge_slot_in_parameterized_for_loop_does_not_clobber_loop_index()")).to_equal(true)
```

</details>

<details>
<summary>Advanced: preserves parameters and locals in multi-parameter nested container and bool loops</summary>

#### preserves parameters and locals in multi-parameter nested container and bool loops

- Execute scan_multi_param with 4 params, nested container enum/optional structs, and any-to-bool calls
   - Expected: score equals `4103`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Execute scan_multi_param with 4 params, nested container enum/optional structs, and any-to-bool calls")
var recs: Dict<MultiParamKey, NestedRec> = {}
recs[MultiParamKey(id: 1)] = NestedRec(label: "fn_a", opt_vals: Some([1]), variant: NestedVariant.Pair(1, [10]))
recs[MultiParamKey(id: 2)] = NestedRec(label: "fn_b", opt_vals: nil, variant: NestedVariant.Pair(2, [20]))
recs[MultiParamKey(id: 3)] = NestedRec(label: "fn_c", opt_vals: Some([3]), variant: NestedVariant.Empty)
recs[MultiParamKey(id: 4)] = NestedRec(label: "fn_d", opt_vals: Some([4]), variant: NestedVariant.Pair(4, [40]))
val dyn_vals: [any] = [true, "present", false, nil, 7]
val score = scan_multi_param("fn", 2, recs, dyn_vals)
expect(score).to_equal(4103)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
