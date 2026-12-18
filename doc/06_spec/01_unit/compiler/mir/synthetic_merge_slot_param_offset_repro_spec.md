# synthetic_merge_slot_param_offset_repro_spec

> Regression reproducer for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# synthetic_merge_slot_param_offset_repro_spec

Regression reproducer for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/synthetic_merge_slot_param_offset_repro_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression reproducer for `seed_mir_synthetic_local_missing_params_offset_2026-12-18`.
Verifies that parameterized functions allocating synthetic MIR merge slots in
`alloc_merge_slot` (`stored_array_copy.rs`) or `present_any_as_bool_arg`
(`lowering_expr_call.rs`) include `func.params.len() +` so they do not alias
`__for_index_*` or earlier user locals.

## Scenarios

### Synthetic MIR merge slot parameter offset

#### completes all iterations over container-bearing struct dict values

- Populate 5 MockFn entries with MockPayload.List and collect names via parameterized loop
   - Expected: collected.len() equals `5`
   - Expected: collected contains `f0`
   - Expected: collected contains `f1`
   - Expected: collected contains `f2`
   - Expected: collected contains `f3`
   - Expected: collected contains `f4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Populate 5 MockFn entries with MockPayload.List and collect names via parameterized loop")
var fns: Dict<MockSym, MockFn> = {}
fns[MockSym(id: 1)] = MockFn(name: "f0", payload: MockPayload.List([1]))
fns[MockSym(id: 2)] = MockFn(name: "f1", payload: MockPayload.List([2]))
fns[MockSym(id: 3)] = MockFn(name: "f2", payload: MockPayload.List([3]))
fns[MockSym(id: 4)] = MockFn(name: "f3", payload: MockPayload.List([4]))
fns[MockSym(id: 5)] = MockFn(name: "f4", payload: MockPayload.List([5]))
val collected = collect_all_fns(MockModule(functions: fns))
expect(collected.len()).to_equal(5)
expect(collected.contains("f0")).to_equal(true)
expect(collected.contains("f1")).to_equal(true)
expect(collected.contains("f2")).to_equal(true)
expect(collected.contains("f3")).to_equal(true)
expect(collected.contains("f4")).to_equal(true)
```

</details>

<details>
<summary>Advanced: keeps locals and loop indices intact when passing any args to bool params</summary>

#### keeps locals and loop indices intact when passing any args to bool params

- Call takes_bool_repro inside a parameterized loop with sentinel local
   - Expected: hits equals `3`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Call takes_bool_repro inside a parameterized loop with sentinel local")
val items: [any] = [true, false, "ok", nil, 1]
val hits = count_bool_args(true, items)
expect(hits).to_equal(3)
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
