# stage4_tools_only_manifest_spec

> Exercises the real wrapper and matrix, with an explicitly synthetic linker and Stage3 inputs. It does not qualify compiler machine code or native tool help.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# stage4_tools_only_manifest_spec

Exercises the real wrapper and matrix, with an explicitly synthetic linker and Stage3 inputs. It does not qualify compiler machine code or native tool help.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A (existing Stage4 link receipt contract) |
| Plan | doc/03_plan/sys_test/package_qualification_fullcli.md |
| Design | N/A (existing Stage4 tool wrapper and matrix) |
| Research | N/A |
| Source | `test/02_integration/app/cli/stage4_tools_only_manifest_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Exercises the real wrapper and matrix, with an explicitly synthetic linker and
Stage3 inputs. It does not qualify compiler machine code or native tool help.

## Examples

On a qualified Stage4 scheduler host, run the focused integration spec with
`--mode=interpreter --assert-ran`. The direct shell fixture can separately
execute `--link-contract` and `--receipt-contract`; the latter requires the
real process-tree supervisor and its platform helper, not a mock supervisor.

**Requirements:** N/A (existing Stage4 link receipt contract)
**Plan:** doc/03_plan/sys_test/package_qualification_fullcli.md
**Design:** N/A (existing Stage4 tool wrapper and matrix)
**Research:** N/A

## Scenarios

### Stage4 tools-only wrapper fail-closed contract

#### links admitted journal inputs and refuses a mismatched journal

- Run the actual wrapper in an isolated synthetic Stage3 fixture
- Require a valid link receipt and no publication for mismatched provenance
   - Expected: observed.2 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the actual wrapper in an isolated synthetic Stage3 fixture")
val observed = process_run_bounded("sh", ["test/02_integration/bootstrap_stage4_tooling_matrix_test.shs", "--link-contract"], 90000, 131072)
step("Require a valid link receipt and no publication for mismatched provenance")
expect(observed.2).to_equal(0)
expect(observed.0).to_contain("STAGE4 LINK CONTRACT PASS")
```

</details>

#### rechecks exact journal entry and source/object inventories on resume

- Run the real link-only matrix and resume after stale receipt fields
- Require each stale receipt to be replaced by a single actual relink
   - Expected: observed.2 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run the real link-only matrix and resume after stale receipt fields")
val observed = process_run_bounded("sh", ["test/02_integration/bootstrap_stage4_tooling_matrix_test.shs", "--receipt-contract"], 240000, 262144)
step("Require each stale receipt to be replaced by a single actual relink")
expect(observed.2).to_equal(0)
expect(observed.0).to_contain("STAGE4 RECEIPT CONTRACT PASS")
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


## Related Documentation

- **Requirements:** `N/A (existing Stage4 link receipt contract)`
- **Plan:** `doc/03_plan/sys_test/package_qualification_fullcli.md`
- **Design:** `N/A (existing Stage4 tool wrapper and matrix)`


</details>
