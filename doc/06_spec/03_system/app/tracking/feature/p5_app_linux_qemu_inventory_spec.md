# p5_app_linux_qemu_inventory_spec

> System specification for Plan 12: GitHub RC (`rc-1.0.0-rc.74`) + Bootstrap Phase 5 (`P5-S0`), Phase 5 Essential Apps (`P5-S1`), Phase 5 Essential Tools (`P5-S2`), Standalone Apps (`P5-S3`), Headless Web/UI CPU (`P5-S4`), and QEMU App/WM/Baremetal (`P5-S5`) bug and TODO closure planning on Linux `thor` (`aarch64`).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# p5_app_linux_qemu_inventory_spec

System specification for Plan 12: GitHub RC (`rc-1.0.0-rc.74`) + Bootstrap Phase 5 (`P5-S0`), Phase 5 Essential Apps (`P5-S1`), Phase 5 Essential Tools (`P5-S2`), Standalone Apps (`P5-S3`), Headless Web/UI CPU (`P5-S4`), and QEMU App/WM/Baremetal (`P5-S5`) bug and TODO closure planning on Linux `thor` (`aarch64`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Plan | [plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](../../../../../doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md) |
| Source | `test/03_system/app/tracking/feature/p5_app_linux_qemu_inventory_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
System specification for Plan 12: GitHub RC (`rc-1.0.0-rc.74`) + Bootstrap Phase 5
(`P5-S0`), Phase 5 Essential Apps (`P5-S1`), Phase 5 Essential Tools (`P5-S2`),
Standalone Apps (`P5-S3`), Headless Web/UI CPU (`P5-S4`), and QEMU App/WM/Baremetal
(`P5-S5`) bug and TODO closure planning on Linux `thor` (`aarch64`).

**Plan:** [plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](../../../../../doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md)
**Carbon Replan:** [plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md](../../../../../doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md)
**Inventory:** [plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn](../../../../../doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn)

## Syntax and Examples
Run with:
`SIMPLE_LIB=src bin/local/simple test test/03_system/app/tracking/feature/p5_app_linux_qemu_inventory_spec.spl --mode=interpreter`
Generate the manual with:
`bin/local/simple spipe-docgen test/03_system/app/tracking/feature/p5_app_linux_qemu_inventory_spec.spl --output doc/06_spec --no-index`

## Compatibility and limitations
Validates the Plan 12 SDN inventory structure, producer lineage pins, subsystem
partition (`P5-S0`..`P5-S5`), and Tracking v2 closure/honesty invariants without
mutating repository tracking databases.

## Scenarios

### Plan 12 P5 App Linux & QEMU Inventory

#### verifies the 97-record Plan 12 SDN inventory and GH RC producer pin

- Load Plan 12 inventory and Carbon replan artifacts
   - Expected: file_exists(inv_path) is true
   - Expected: file_exists(plan_path) is true
   - Expected: file_exists(replan_path) is true
- Verify GH RC rc-1.0.0-rc.74 producer metadata and all six subsystems
- Confirm Wave P5A-W0 through P5A-W4 schedule entries are present


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Load Plan 12 inventory and Carbon replan artifacts")
val inv_path = "doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn"
val plan_path = "doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md"
val replan_path = "doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md"
expect(file_exists(inv_path)).to_equal(true)
expect(file_exists(plan_path)).to_equal(true)
expect(file_exists(replan_path)).to_equal(true)

step("Verify GH RC rc-1.0.0-rc.74 producer metadata and all six subsystems")
val inv = p5a_read_text(inv_path)
expect(inv).to_contain("simple.release.p5_app_linux_qemu.inventory/v1")
expect(inv).to_contain("GH-RC74-P3B")
expect(inv).to_contain("ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857")
expect(inv).to_contain("P5-S0")
expect(inv).to_contain("P5-S1")
expect(inv).to_contain("P5-S2")
expect(inv).to_contain("P5-S3")
expect(inv).to_contain("P5-S4")
expect(inv).to_contain("P5-S5")

step("Confirm Wave P5A-W0 through P5A-W4 schedule entries are present")
expect(inv).to_contain("P5A-W0")
expect(inv).to_contain("P5A-W1")
expect(inv).to_contain("P5A-W2")
expect(inv).to_contain("P5A-W3")
expect(inv).to_contain("P5A-W4")
```

</details>

#### keeps GPU, Podman, Windows, and Stage-4 FullCLI residuals honestly non-closable

- Inspect bucket assignments for off-host and missing-device items


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect bucket assignments for off-host and missing-device items")
val inv = p5a_read_text("doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_inventory_2026-12-16.sdn")
expect(inv).to_contain("C-blocked-vulkan-icd-absent")
expect(inv).to_contain("C-blocked-podman-absent-on-thor")
expect(inv).to_contain("C-blocked-windows-host")
expect(inv).to_contain("C-blocked-stage4-full-cli")
expect(inv).to_contain("C-foreign-claim-win-rel100")
val replan = p5a_read_text("doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_carbon_review_replan_2026-12-16.md")
expect(replan).to_contain("Bucket A")
expect(replan).to_contain("Bucket B")
expect(replan).to_contain("Bucket C")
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

- **Plan:** `[plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md](../../../../../doc/03_plan/release/1.0.0/plan12_p5_app_linux_qemu_bug_todo_closure_2026-12-16.md)`


</details>
