# duplicate_check_contract_spec

> Evidence class: host-fixture. Run with SIMPLE_BINARY set to the independently admitted source-matched full CLI. A source-script invocation or the Rust seed would exercise a different boundary and must not substitute for this check.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# duplicate_check_contract_spec

Evidence class: host-fixture. Run with SIMPLE_BINARY set to the independently admitted source-matched full CLI. A source-script invocation or the Rust seed would exercise a different boundary and must not substitute for this check.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/sys_test/package_qualification_fullcli.md |
| Design | doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md |
| Research | doc/01_research/domain/sspec_documentization_maintenance.md |
| Source | `test/03_system/app/cli/duplicate_check_contract_spec.spl` |
| Updated | 2026-12-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Evidence class: host-fixture. Run with SIMPLE_BINARY set to the independently
admitted source-matched full CLI. A source-script invocation or the Rust seed
would exercise a different boundary and must not substitute for this check.

## Examples

The checker receives explicit fixture paths and disables default exclusions
so the checked-in files under test/ are actually scanned. Child invocation is
bounded and preserves the real exit status.

**Requirements:** N/A
**Plan:** doc/03_plan/sys_test/package_qualification_fullcli.md
**Design:** doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md
**Research:** doc/01_research/domain/sspec_documentization_maintenance.md

## Scenarios

### duplicate-check full CLI contract

#### detects the duplicated pair in the checked-in fixture

- Invoke the admitted CLI duplicate-check command with the duplicated pair
- Require a duplicate finding and the actual nonzero duplicate result
   - Expected: code equals `1`
   - Expected: out does not contain `Found 0 duplicate groups`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke the admitted CLI duplicate-check command with the duplicated pair")
val (out, _, code) = run_duplicate_check("test/fixtures/duplication/dup_pair",
    ["--mode", "token", "--min-tokens", "10", "--min-lines", "5", "--max-allowed", "0"])
step("Require a duplicate finding and the actual nonzero duplicate result")
expect(code).to_equal(1)
expect(out).to_contain("duplicate groups")
expect(out.contains("Found 0 duplicate groups")).to_equal(false)
```

</details>

#### reports no duplicate groups for the clean pair

- Invoke the same CLI route and options with the clean pair
- Require successful execution and zero duplicate groups
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Invoke the same CLI route and options with the clean pair")
val (out, _, code) = run_duplicate_check("test/fixtures/duplication/clean_pair",
    ["--mode", "token", "--min-tokens", "10", "--min-lines", "5", "--max-allowed", "0"])
step("Require successful execution and zero duplicate groups")
expect(code).to_equal(0)
expect(out).to_contain("Found 0 duplicate groups")
```

</details>

#### rejects invalid mode and format values before scanning

- Send invalid enum values in separate and equals option spellings
   - Expected: code equals `2`
   - Expected: (out + err) does not contain `CORE-E-OPTIONAL-TOOL`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Send invalid enum values in separate and equals option spellings")
val invalid_args = [
    ["--mode", "tokne", "--format", "json"],
    ["--mode=tokne", "--format=json"],
    ["--mode", "token", "--format", "yaml"],
    ["--mode=token", "--format=yaml"]
]
for args in invalid_args:
    val (out, err, code) = run_duplicate_check("test/fixtures/duplication/clean_pair", args)
    expect(code).to_equal(2)
    expect(out).to_contain("Usage: simple duplicate-check")
    expect((out + err).contains("CORE-E-OPTIONAL-TOOL")).to_equal(false)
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

- **Plan:** `doc/03_plan/sys_test/package_qualification_fullcli.md`
- **Design:** `doc/05_design/infra/sspec/modern_sspec_typed_evidence_design.md`
- **Research:** `doc/01_research/domain/sspec_documentization_maintenance.md`


</details>
