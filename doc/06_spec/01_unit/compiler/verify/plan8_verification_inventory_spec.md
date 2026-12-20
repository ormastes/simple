# Plan 8 Verification Inventory Specification

> Verifies that the Plan 8 M0 inventory SDN (`plan8_verification_inventory_2026-12-14.sdn`) is well-formed, free of duplicate contract/Lean/TLA IDs, references real in-tree source owners, Lean verification directories, and existing specs, and distinguishes P3/P1/P4 producer capabilities truthfully.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Plan 8 Verification Inventory Specification

Verifies that the Plan 8 M0 inventory SDN (`plan8_verification_inventory_2026-12-14.sdn`) is well-formed, free of duplicate contract/Lean/TLA IDs, references real in-tree source owners, Lean verification directories, and existing specs, and distinguishes P3/P1/P4 producer capabilities truthfully.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PLAN8-W0 |
| Category | Tooling |
| Status | Active |
| Requirements | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md |
| Plan | doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md |
| Design | doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md |
| Research | N/A |
| Source | `test/01_unit/compiler/verify/plan8_verification_inventory_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies that the Plan 8 M0 inventory SDN (`plan8_verification_inventory_2026-12-14.sdn`)
is well-formed, free of duplicate contract/Lean/TLA IDs, references real in-tree source
owners, Lean verification directories, and existing specs, and distinguishes P3/P1/P4
producer capabilities truthfully.

## Examples
```simple
val content = file_read("doc/03_plan/release/1.0.0/plan8_verification_inventory_2026-12-14.sdn")
val producers = _parse_table_rows(content, "producers")
expect(producers[0][5]).to_equal("P3-llvm-aot")
```

## Scenarios

### Plan 8 M0 Verification Inventory
_## M0 Inventory & No-Duplication Audit_

#### parses producers, contract families, Lean packages, TLA models, and priority defects without duplicates

- Load plan8_verification_inventory_2026-12-14.sdn
   - Expected: file_exists(path) is true
- Verify producer truthfulness labels and distinctness
   - Expected: producers.len() equals `3`
   - Expected: producers[0][5] equals `P3-llvm-aot`
   - Expected: producers[1][5] equals `P1-seed-interpreter`
   - Expected: producers[2][5] equals `P4-artifact-pending`
- Verify contract families have unique keys and existing owners
   - Expected: contracts.len() equals `11`
   - Expected: seen_families does not contain `fam`
   - Expected: file_exists(owner_path) is true
   - Expected: file_exists(existing_spec) is true
- Verify all Lean packages map to existing directories under src/verification/
   - Expected: lean_rows.len() equals `11`
   - Expected: seen_lean does not contain `row[0]`
   - Expected: file_exists(row[2]) is true
- Verify all 12 TLA models have unique IDs and existing baseline files where already present
   - Expected: tla_rows.len() equals `12`
   - Expected: seen_tla does not contain `row[0]`
   - Expected: seen_tla does not contain `row[1]`
   - Expected: file_exists("spec/tla/ProviderLoader.tla") is true
   - Expected: file_exists("spec/tla/BuildRunnerProd.tla") is true
- Verify priority defect records point to real tracking artifacts
   - Expected: defects.len() equals `10`
   - Expected: file_exists(row[3]) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 52 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Load plan8_verification_inventory_2026-12-14.sdn")
val path = "doc/03_plan/release/1.0.0/plan8_verification_inventory_2026-12-14.sdn"
expect(file_exists(path)).to_equal(true)
val content = file_read(path)
expect(content).to_contain("schema: \"simple.plan8.inventory/v1\"")

step("Verify producer truthfulness labels and distinctness")
val producers = _parse_table_rows(content, "producers")
expect(producers.len()).to_equal(3)
expect(producers[0][5]).to_equal("P3-llvm-aot")
expect(producers[1][5]).to_equal("P1-seed-interpreter")
expect(producers[2][5]).to_equal("P4-artifact-pending")

step("Verify contract families have unique keys and existing owners")
val contracts = _parse_table_rows(content, "contract_matrix")
expect(contracts.len()).to_equal(11)
var seen_families: [text] = []
for row in contracts:
    val fam = row[0]
    expect(seen_families.contains(fam)).to_equal(false)
    seen_families.push(fam)
    val owner_path = row[2]
    expect(file_exists(owner_path)).to_equal(true)
    val existing_spec = row[4]
    expect(file_exists(existing_spec)).to_equal(true)

step("Verify all Lean packages map to existing directories under src/verification/")
val lean_rows = _parse_table_rows(content, "lean_mapping")
expect(lean_rows.len()).to_equal(11)
var seen_lean: [text] = []
for row in lean_rows:
    expect(seen_lean.contains(row[0])).to_equal(false)
    seen_lean.push(row[0])
    expect(file_exists(row[2])).to_equal(true)

step("Verify all 12 TLA models have unique IDs and existing baseline files where already present")
val tla_rows = _parse_table_rows(content, "tla_mapping")
expect(tla_rows.len()).to_equal(12)
var seen_tla: [text] = []
for row in tla_rows:
    expect(seen_tla.contains(row[0])).to_equal(false)
    seen_tla.push(row[0])
    expect(seen_tla.contains(row[1])).to_equal(false)
    seen_tla.push(row[1])
expect(file_exists("spec/tla/ProviderLoader.tla")).to_equal(true)
expect(file_exists("spec/tla/BuildRunnerProd.tla")).to_equal(true)

step("Verify priority defect records point to real tracking artifacts")
val defects = _parse_table_rows(content, "priority_defects")
expect(defects.len()).to_equal(10)
for row in defects:
    expect(file_exists(row[3])).to_equal(true)
```

</details>

#### fails closed when detecting duplicate contract IDs in a synthetic negative sample

- Verify duplicate detector catches duplicate keys
   - Expected: dup_found is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify duplicate detector catches duplicate keys")
val sample = "contract_matrix |family, id|\n    \"FE\", \"1\"\n    \"FE\", \"2\"\n"
val rows = _parse_table_rows(sample, "contract_matrix")
var seen: [text] = []
var dup_found = false
for row in rows:
    if seen.contains(row[0]):
        dup_found = true
    seen.push(row[0])
expect(dup_found).to_equal(true)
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

- **Requirements:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_completion_2026-12-14.md`
- **Plan:** `doc/03_plan/release/1.0.0/plan8_compiler_interpreter_verification_carbon_review_replan_2026-12-14.md`
- **Design:** `doc/05_design/compiler/compiler_interpreter_verification_completion_carbon_2026-12-14.md`


</details>
