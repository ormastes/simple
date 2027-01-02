# Manual: a component rig checked against exact solutions

> The dry rig of the simulation reference kit, built in PhysicsWorld3D: a 2 kg carriage

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Manual: a component rig checked against exact solutions

The dry rig of the simulation reference kit, built in PhysicsWorld3D: a 2 kg carriage

## At a Glance

| Field | Value |
|-------|-------|
| Category | Engine \| Physics |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/reference_rig_manual_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

The dry rig of the simulation reference kit, built in PhysicsWorld3D: a 2 kg carriage
pushed by a force pulse, a shaft on a torsion spring under a constant torque, and a platen
that the program moves. Each has a formula to compare with.

| Part | Input | Exact motion |
|---|---|---|
| Carriage, 2 kg | 4 N from 0.35 s to 1.25 s | (t - 0.35)^2 - (t - 1.25)^2, each from its time on; 2.16 m at 2 s |
| Shaft, 0.5 kg m^2 | 2 N m against 8 N m/rad | 0.25 (1 - cos 4t) rad |
| Platen | moved 0.2 m in 0.8 s | as commanded |

The error halves when the substep is halved. Bodies have a damping of 0.01 unless it is set
to zero, as here. Forces and torques last for one fixed step, so a pulse is exact when it
starts and ends on a step.

## Scenarios

### Reference rig

#### follows the exact motion of carriage, shaft and platen

- Run the rig for 2 s at 200 steps per second with 4 substeps
   - Expected: result[0] < 0.0012 is true
   - Expected: result[1] < 0.0007 is true
   - Expected: math_abs(result[2] - 2.16) < 0.0012 is true
   - Expected: result[3] equals `0.2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-RIG-001
step("Run the rig for 2 s at 200 steps per second with 4 substeps")
val result = run_rig(200, 4)
# oracle: the formulas in the table above
expect(result[0] < 0.0012).to_equal(true)
expect(result[1] < 0.0007).to_equal(true)
expect(math_abs(result[2] - 2.16) < 0.0012).to_equal(true)
expect(result[3]).to_equal(0.2)
```

</details>

#### halves its error when the substep is halved

- Run at 100 steps per second with 1, 2 and 4 substeps and compare the errors
   - Expected: math_abs(one[k] / two[k] - 2.0) < 0.1 is true
   - Expected: math_abs(two[k] / four[k] - 2.0) < 0.1 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-RIG-002
step("Run at 100 steps per second with 1, 2 and 4 substeps and compare the errors")
val one = run_rig(100, 1)
val two = run_rig(100, 2)
val four = run_rig(100, 4)
for k in 0..2:
    expect(math_abs(one[k] / two[k] - 2.0) < 0.1).to_equal(true)
    expect(math_abs(two[k] / four[k] - 2.0) < 0.1).to_equal(true)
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
