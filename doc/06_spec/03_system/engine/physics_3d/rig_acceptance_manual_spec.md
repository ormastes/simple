# Manual: loads at a point, and looking at a running simulation

> Two rows of the acceptance table in the physical simulation plan.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Manual: loads at a point, and looking at a running simulation

Two rows of the acceptance table in the physical simulation plan.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Engine \| Physics |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/rig_acceptance_manual_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

Two rows of the acceptance table in the physical simulation plan.

**A load at another point.** `apply_force_at_point` takes a point in the world. The push along
the line is the same wherever the force acts; the turn is arm x force. A 2 kg body with
0.5 kg m^2, pushed with 4 N for half a second:

| Where the force acts | Speed | Turn |
|---|---|---|
| At the centre | 1 m/s | 0 rad/s |
| 0.25 m to the right | 1 m/s | 1 rad/s |
| 0.25 m to the left | 1 m/s | -1 rad/s |

A force at the centre together with the torque arm x force gives the same motion.

**Looking changes nothing.** The simulation does not know the camera. Drawing it from one
side, from another, with or without shading, or not at all gives the same places to the last bit.

## Scenarios

### A load at another point

#### pushes the same and turns with its arm

- Push at the centre, to the right and to the left of it
   - Expected: centre[1] equals `0.0`
   - Expected: math_abs(right[1] - 1.0) < 0.000001 is true
   - Expected: math_abs(left[1] + 1.0) < 0.000001 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-LOAD-001
step("Push at the centre, to the right and to the left of it")
val centre = push(0.0, 0.0)
val right = push(0.25, 0.0)
val left = push(-0.25, 0.0)
# oracle: speed = F t / m, turn = arm F t / I
for r in [centre, right, left]: expect(math_abs(r[0] - 1.0) < 0.000001).to_equal(true)
expect(centre[1]).to_equal(0.0)
expect(math_abs(right[1] - 1.0) < 0.000001).to_equal(true)
expect(math_abs(left[1] + 1.0) < 0.000001).to_equal(true)
```

</details>

#### equals the force at the centre with the torque of its arm

- Push with an arm of 0.25 m, then at the centre with 0.25 m x 4 N
- Leaving the torque out is another load
   - Expected: math_abs(push(0.0, 0.0)[1] - moved[1]) > 0.9 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-LOAD-002
step("Push with an arm of 0.25 m, then at the centre with 0.25 m x 4 N")
val moved = push(0.25, 0.0)
val split = push(0.0, 1.0)
for k in 0..4: expect(math_abs(moved[k] - split[k]) < 0.000000000001).to_equal(true)
step("Leaving the torque out is another load")
expect(math_abs(push(0.0, 0.0)[1] - moved[1]) > 0.9).to_equal(true)
```

</details>

### Looking at a simulation

#### leaves every place as it is without a picture

- Let three boxes fall: unseen, seen from the left, seen shaded from the right
- The pictures show the boxes and differ
   - Expected: left.1 > 0 is true
   - Expected: right.1 > 0 is true
   - Expected: left.1 != right.1 is true
- The boxes have moved, and to the same places
   - Expected: unseen.0[1] < 1.0 is true
   - Expected: left.0[k] equals `unseen.0[k]`
   - Expected: right.0[k] equals `unseen.0[k]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-VIEW-001
step("Let three boxes fall: unseen, seen from the left, seen shaded from the right")
val unseen = watched(None, false)
val left = watched(Some(-6.0), false)
val right = watched(Some(3.0), true)
step("The pictures show the boxes and differ")
expect(left.1 > 0).to_equal(true)
expect(right.1 > 0).to_equal(true)
expect(left.1 != right.1).to_equal(true)
step("The boxes have moved, and to the same places")
expect(unseen.0[1] < 1.0).to_equal(true)
for k in 0..9:
    expect(left.0[k]).to_equal(unseen.0[k])
    expect(right.0[k]).to_equal(unseen.0[k])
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


</details>
