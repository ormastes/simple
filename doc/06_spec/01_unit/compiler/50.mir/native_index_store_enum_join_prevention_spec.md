# Native enum join unboxed guard and runtime container store prevention

> Prevention specification for `native_index_store_miscompile_rc71_2026-12-13`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Native enum join unboxed guard and runtime container store prevention

Prevention specification for `native_index_store_miscompile_rc71_2026-12-13`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/50.mir/native_index_store_enum_join_prevention_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

Prevention specification for `native_index_store_miscompile_rc71_2026-12-13`.
Verifies both:
1. `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` preserves the
   `box_runtime_value_local_is_native_enum(local)` bypass in
   `box_runtime_value_local` so untyped if/match joins over native enums are
   never int-boxed with `rt_value_int_wide`.
2. Runtime execution of an untyped if-join with a `?` arm over a native enum
   feeding conditional `push` and direct array index stores preserves all slots.

## Scenarios

### native enum join unboxed prevention (native_index_store_miscompile_rc71_2026-12-13)

#### preserves box_runtime_value_local_is_native_enum in MIR lowering

- Read expr_dispatch.spl and verify native enum unboxed guard


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read expr_dispatch.spl and verify native enum unboxed guard")
val src = (file_read("src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl") ?? "").replace("\r\n", "\n")
expect(src).to_contain("me box_runtime_value_local_is_native_enum(local: LocalId) -> bool:")
expect(src).to_contain("if self.box_runtime_value_local_is_record(local) or self.box_runtime_value_local_is_native_enum(local):")
```

</details>

#### preserves enum payloads across Try-arm if-joins and array index stores

- Verify direct array index store preserves siblings
   - Expected: arr[0] equals `1`
   - Expected: arr[1] equals `5`
   - Expected: arr[2] equals `3`
- Verify Try-arm and nil-arm enum joins in conditional push loops
   - Expected: some_desc equals `int:10|int:42|nil`
   - Expected: nil_desc equals `int:10|str:ok|nil`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify direct array index store preserves siblings")
var arr = [1, 2, 3]
arr[1] = 5
expect(arr[0]).to_equal(1)
expect(arr[1]).to_equal(5)
expect(arr[2]).to_equal(3)

step("Verify Try-arm and nil-arm enum joins in conditional push loops")
val some_res = store_try_join([Val.Int(10), Val.Str("x"), Val.Nil], 1, Some(1), Val.Int(41))
val some_desc = match some_res:
    case Ok(xs): "{describe_slot(xs[0])}|{describe_slot(xs[1])}|{describe_slot(xs[2])}"
    case Err(e): "err:{e}"
expect(some_desc).to_equal("int:10|int:42|nil")

val nil_res = store_try_join([Val.Int(10), Val.Str("x"), Val.Nil], 1, nil, Val.Str("ok"))
val nil_desc = match nil_res:
    case Ok(xs): "{describe_slot(xs[0])}|{describe_slot(xs[1])}|{describe_slot(xs[2])}"
    case Err(e): "err:{e}"
expect(nil_desc).to_equal("int:10|str:ok|nil")
```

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
