# GDB MI Strict Line Prefix Prevention

> Prevention spec for `mcpgdb_mi_result_substring_admission_2026-12-01`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# GDB MI Strict Line Prefix Prevention

Prevention spec for `mcpgdb_mi_result_substring_admission_2026-12-01`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/mcpgdb/gdb_mi_strict_line_prefix_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Prevention spec for `mcpgdb_mi_result_substring_admission_2026-12-01`.
Verifies that `mcpgdb_gdb_mi_receipts_valid_v1` rejects quoted/embedded substrings,
unrequested tokens, and out-of-order result headers while accepting ordered `1^done`, `2^done`, `3^exit`.

## Scenarios

### GDB MI strict line prefix prevention

#### rejects substring matches inside console, log, or async OOB records

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(mcpgdb_gdb_mi_receipts_valid_v1("&\"1^done\\n2^done\\n3^exit\\n\"\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1("*stopped,msg=\"1^done\",extra=\"2^done\"\n3^exit\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1("@\"1^done 2^done 3^exit\"\n")).to_equal(false)
```

</details>

#### accepts valid ordered result records surrounded by async/prompt output

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val valid_stream = "=thread-group-added,id=\"i1\"\n(gdb) \n1^done,bkpt={number=\"1\"}\n*running,thread-id=\"all\"\n2^done\n3^exit\n"
expect(mcpgdb_gdb_mi_receipts_valid_v1(valid_stream)).to_equal(true)
expect(mcpgdb_gdb_mi_receipts_valid_v1("1^done\n2^error,msg=\"fail\"\n3^exit\n")).to_equal(false)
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
