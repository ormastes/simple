# mcpgdb_mi_lifecycle_spec

> Evidence class: host-fixture. This integration suite invokes the production lifecycle verdict with the real command transcript contract and observed-state inputs. It does not spawn GDB, fabricate a provider receipt or replace the native bundle acceptance. The native qualification plan separately requires actual provider execution, exit status, EOF and cleanup.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# mcpgdb_mi_lifecycle_spec

Evidence class: host-fixture. This integration suite invokes the production lifecycle verdict with the real command transcript contract and observed-state inputs. It does not spawn GDB, fabricate a provider receipt or replace the native bundle acceptance. The native qualification plan separately requires actual provider execution, exit status, EOF and cleanup.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/app/mcp/mcpgdb.md |
| Plan | doc/03_plan/sys_test/package_qualification_fullcli.md |
| Design | doc/05_design/app/mcp/mcpgdb.md |
| Research | doc/01_research/app/mcp/mcpgdb_local.md |
| Source | `test/02_integration/app/mcpgdb_mi_lifecycle_spec.spl` |
| Updated | 2026-12-03 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: host-fixture. This integration suite invokes the production
lifecycle verdict with the real command transcript contract and observed-state
inputs. It does not spawn GDB, fabricate a provider receipt or replace the native
bundle acceptance. The native qualification plan separately requires actual
provider execution, exit status, EOF and cleanup.

## Examples

Run the exact suite with the admitted FullCLI using `--mode=interpreter --assert-ran`.
A successful fixture verdict does not substitute for a native backend probe.

**Requirements:** doc/02_requirements/app/mcp/mcpgdb.md
**Plan:** doc/03_plan/sys_test/package_qualification_fullcli.md
**Design:** doc/05_design/app/mcp/mcpgdb.md
**Research:** doc/01_research/app/mcp/mcpgdb_local.md

## Scenarios

### Bounded GDB MI lifecycle evidence

#### accepts ordered version and configuration diagnostics with complete lifecycle observations

- Bind both diagnostic console records to their matching command receipt
   - Expected: verdict.unwrap() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Bind both diagnostic console records to their matching command receipt")
val verdict = mcpgdb_gdb_mi_lifecycle_verdict_v1(diagnostic_transcript(), true, true, true, 0, true)
expect(verdict.unwrap()).to_equal(true)
```

</details>

#### refuses missing or displaced diagnostic output even with valid token receipts

- Refuse version only and marker text from unrelated record kinds
- Refuse a configuration record emitted before the version result


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Refuse version only and marker text from unrelated record kinds")
val missing_config = "~\"GNU gdb (GDB) 18.1\"\n1^done\n2^done\n3^exit\n"
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(missing_config, true, true, true, 0, true))).to_contain("receipts missing")
val unrelated = "&\"GNU gdb (GDB) 18.1\"\n1^done\n@\"This GDB was configured as follows:\"\n2^done\n3^exit\n"
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(unrelated, true, true, true, 0, true))).to_contain("receipts missing")
step("Refuse a configuration record emitted before the version result")
val displaced = "~\"GNU gdb (GDB) 18.1\"\n~\"This GDB was configured as follows:\"\n1^done\n2^done\n3^exit\n"
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(displaced, true, true, true, 0, true))).to_contain("receipts missing")
```

</details>

#### refuses incomplete delivery, drain, exit or cleanup observations

- Require actual stdin delivery and stdout EOF
- Require actual exit status rather than treating cleanup as exit proof


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val output = diagnostic_transcript()
step("Require actual stdin delivery and stdout EOF")
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(output, false, true, true, 0, true))).to_contain("delivery incomplete")
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(output, true, false, true, 0, true))).to_contain("drain/exit")
step("Require actual exit status rather than treating cleanup as exit proof")
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(output, true, true, false, -1, true))).to_contain("drain/exit")
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(output, true, true, true, 2, true))).to_contain("exited nonzero")
expect(lifecycle_failure(mcpgdb_gdb_mi_lifecycle_verdict_v1(output, true, true, true, 0, false))).to_contain("cleanup failed")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/app/mcp/mcpgdb.md`
- **Plan:** `doc/03_plan/sys_test/package_qualification_fullcli.md`
- **Design:** `doc/05_design/app/mcp/mcpgdb.md`
- **Research:** `doc/01_research/app/mcp/mcpgdb_local.md`


</details>
