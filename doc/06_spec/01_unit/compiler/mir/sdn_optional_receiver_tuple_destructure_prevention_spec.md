# SDN Optional Receiver After Tuple Destructure Prevention

> Prevention spec for `stage2_mcp_mir_sdnvalue_optional_receiver_type_loss_2026-12-14` / `todo:1447`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# SDN Optional Receiver After Tuple Destructure Prevention

Prevention spec for `stage2_mcp_mir_sdnvalue_optional_receiver_type_loss_2026-12-14` / `todo:1447`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/sdn_optional_receiver_tuple_destructure_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Prevention spec for `stage2_mcp_mir_sdnvalue_optional_receiver_type_loss_2026-12-14` / `todo:1447`.
Verifies that imported `SdnValue` accessors (`as_i64`, `as_str`) preserve receiver enum typing
across tuple destructuring, `?` propagation, and optional coalescing `?? return`.

## Scenarios

### SDN optional receiver preservation across tuple destructuring

#### extracts both integer and string fields after tuple destructure

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val res = read_manifest_fields("version: 2\nname: simple_mcp\n")
expect(res.is_ok()).to_equal(true)
val pair = res.unwrap()
expect(pair.0).to_equal(2)
expect(pair.1).to_equal("simple_mcp")
```

</details>

#### preserves typed Err on missing or mistyped optional fields

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(read_manifest_fields("name: simple_mcp\n")).to_equal(Err("no version"))
expect(read_manifest_fields("version: 2\n")).to_equal(Err("no name"))
expect(read_manifest_fields("version: bad\nname: x\n")).to_equal(Err("bad version"))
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
