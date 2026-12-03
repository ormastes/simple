# gdb_mi_receipts_v1_spec

> Evidence class: host-fixture. These scenarios call the production receipt validator with transcript fixtures. They require an admitted self-hosted runtime for execution and do not start a GDB process.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# gdb_mi_receipts_v1_spec

Evidence class: host-fixture. These scenarios call the production receipt validator with transcript fixtures. They require an admitted self-hosted runtime for execution and do not start a GDB process.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/app/mcp/mcpgdb.md |
| Plan | doc/08_tracking/bug/mcpgdb_mi_result_substring_admission_2026-12-01.md |
| Design | doc/05_design/app/mcp/mcpgdb.md |
| Research | doc/01_research/app/mcp/mcpgdb_local.md |
| Source | `test/01_unit/app/mcpgdb/gdb_mi_receipts_v1_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: host-fixture. These scenarios call the production receipt
validator with transcript fixtures. They require an admitted self-hosted
runtime for execution and do not start a GDB process.

## Examples

The three expected result headers, in order, are `1^done`, `2^done`,
and `3^exit`. Ordinary stream output and asynchronous notifications may
appear between the receipts.

**Requirements:** doc/02_requirements/app/mcp/mcpgdb.md
**Plan:** doc/08_tracking/bug/mcpgdb_mi_result_substring_admission_2026-12-01.md
**Design:** doc/05_design/app/mcp/mcpgdb.md
**Research:** doc/01_research/app/mcp/mcpgdb_local.md

## Scenarios

### GDB MI command receipt admission

#### accepts exact LF and CRLF results with ordinary streams OOB and prompts

- Admit the three ordered command receipts with LF line endings
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("1^done\n2^done,features=[]\n3^exit\n") is true
- Admit CRLF results interleaved with ordinary streams and notifications
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("=thread-group-added,id=\"i1\"\r\n~\"GNU gdb markers1^error\"\r\n(gdb) \r\n1^done\r\n*stopped,reason=\"x\"\r\n2^done\r\n3^exit") is true
- Preserve Unicode stream content while admitting the real receipts
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("~\"GDB café 日本語 🐛 1^error\"\r\n1^done\r\n2^done\r\n3^exit\r\n") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Admit the three ordered command receipts with LF line endings")
expect(mcpgdb_gdb_mi_receipts_valid_v1("1^done\n2^done,features=[]\n3^exit\n")).to_equal(true)
step("Admit CRLF results interleaved with ordinary streams and notifications")
expect(mcpgdb_gdb_mi_receipts_valid_v1("=thread-group-added,id=\"i1\"\r\n~\"GNU gdb markers1^error\"\r\n(gdb) \r\n1^done\r\n*stopped,reason=\"x\"\r\n2^done\r\n3^exit")).to_equal(true)

step("Preserve Unicode stream content while admitting the real receipts")
expect(mcpgdb_gdb_mi_receipts_valid_v1("~\"GDB café 日本語 🐛 1^error\"\r\n1^done\r\n2^done\r\n3^exit\r\n")).to_equal(true)
```

</details>

#### rejects stream markers as receipts

- Refuse quoted marker text when the actual command receipts are missing
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("~\"1^done 2^done 3^exit\"\n") is false
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("1^done\n~\"2^done\"\n3^exit\n") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse quoted marker text when the actual command receipts are missing")
expect(mcpgdb_gdb_mi_receipts_valid_v1("~\"1^done 2^done 3^exit\"\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1("1^done\n~\"2^done\"\n3^exit\n")).to_equal(false)
```

</details>

#### rejects extra errors duplicates unrequested tokenless and reordered results

- Refuse extra results even when all expected receipts are present
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("1^error\n" + good) is false
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1(good + "1^done\n") is false
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1(good + "4^unknown\n") is false
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1(good + "^done\n") is false
- Refuse reordered or incomplete command receipts
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("2^done\n1^done\n3^exit\n") is false
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1("1^done\n2^done\n") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse extra results even when all expected receipts are present")
val good = "1^done\n2^done\n3^exit\n"
expect(mcpgdb_gdb_mi_receipts_valid_v1("1^error\n" + good)).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1(good + "1^done\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1(good + "4^unknown\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1(good + "^done\n")).to_equal(false)
step("Refuse reordered or incomplete command receipts")
expect(mcpgdb_gdb_mi_receipts_valid_v1("2^done\n1^done\n3^exit\n")).to_equal(false)
expect(mcpgdb_gdb_mi_receipts_valid_v1("1^done\n2^done\n")).to_equal(false)
```

</details>

#### rejects textual token aliases and malformed result headers

- Refuse each malformed result token or class
   - Expected: mcpgdb_gdb_mi_receipts_valid_v1(header + "\n2^done\n3^exit\n") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse each malformed result token or class")
for header in ["01^done", "11^done", "+1^done", "-1^done", " 1^done", "1^done_extra", "1^doneSuffix", "1^done ", "1^done;value", "1^done^error", "1^", "1^running", "１^done", "1^döne", "1^done🐛"]:
    expect(mcpgdb_gdb_mi_receipts_valid_v1(header + "\n2^done\n3^exit\n")).to_equal(false)
```

</details>

#### bounds the probe on a genuine nondecreasing monotonic clock

- Accept zero and samples strictly within the five-second window
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(0, 0, 0) is true
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(123, 222, 5122) is true
- Refuse expired, missing or backwards samples even before the poll limit
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(123, 222, 5123) is false
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(-1, 0, 0) is false
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(123, 222, 221) is false
   - Expected: mcpgdb_gdb_mi_deadline_open_v1(123, 122, 124) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept zero and samples strictly within the five-second window")
expect(mcpgdb_gdb_mi_deadline_open_v1(0, 0, 0)).to_equal(true)
expect(mcpgdb_gdb_mi_deadline_open_v1(123, 222, 5122)).to_equal(true)
step("Refuse expired, missing or backwards samples even before the poll limit")
expect(mcpgdb_gdb_mi_deadline_open_v1(123, 222, 5123)).to_equal(false)
expect(mcpgdb_gdb_mi_deadline_open_v1(-1, 0, 0)).to_equal(false)
expect(mcpgdb_gdb_mi_deadline_open_v1(123, 222, 221)).to_equal(false)
expect(mcpgdb_gdb_mi_deadline_open_v1(123, 122, 124)).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/app/mcp/mcpgdb.md`
- **Plan:** `doc/08_tracking/bug/mcpgdb_mi_result_substring_admission_2026-12-01.md`
- **Design:** `doc/05_design/app/mcp/mcpgdb.md`
- **Research:** `doc/01_research/app/mcp/mcpgdb_local.md`


</details>
