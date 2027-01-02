# Sleeping bodies in PhysicsWorld3D

> A pile of crates in a level sleeps until the player kicks one of them, the floor below

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Sleeping bodies in PhysicsWorld3D

A pile of crates in a level sleeps until the player kicks one of them, the floor below

## At a Glance

| Field | Value |
|-------|-------|
| Category | Engine \| Physics |
| Status | Active |
| Source | `test/01_unit/lib/engine/physics/physics2/sleep3d_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Examples

A pile of crates in a level sleeps until the player kicks one of them, the floor below
moves, or a program pushes it with a force. Contact events go on while bodies sleep.

## Scenarios

### Sleeping bodies

#### fall asleep after half a second of rest and keep their place

- Let a stack and a single crate settle
   - Expected: asleep(world) equals `NONE`
   - Expected: asleep(world) equals `ALL`
- Wait ten seconds
   - Expected: world.get_position(node(3)).y equals `height`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-001
step("Let a stack and a single crate settle")
val world = scene(true)
run(world, 50)
expect(asleep(world)).to_equal(NONE)
run(world, 150)
expect(asleep(world)).to_equal(ALL)
step("Wait ten seconds")
val height = world.get_position(node(3)).y
run(world, 1200)
expect(world.get_position(node(3)).y).to_equal(height)
```

</details>

#### stay awake when sleeping is turned off

- Settle the scene without sleeping, then with it, then turn it off
   - Expected: asleep(never) equals `NONE`
   - Expected: asleep(world) equals `ALL`
   - Expected: asleep(world) equals `NONE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-002
step("Settle the scene without sleeping, then with it, then turn it off")
val never = scene(false)
run(never, SETTLE)
expect(asleep(never)).to_equal(NONE)
val world = scene(true)
run(world, SETTLE)
expect(asleep(world)).to_equal(ALL)
world.config.sleep_enabled = false
run(world, 1)
expect(asleep(world)).to_equal(NONE)
```

</details>

#### wake together and alone do not disturb others

- Push the top crate of the stack
   - Expected: asleep(pushed) equals `STACK_AWAKE`
   - Expected: pushed.get_velocity(node(3)).x > 1.0 is true
- Give the lowest crate a speed
   - Expected: asleep(struck) equals `STACK_AWAKE`
- Put the top crate somewhere else
   - Expected: asleep(placed) equals `STACK_AWAKE`
- Let a ball fall on the single crate from 38.5 metres above it
   - Expected: asleep(hit) equals `ALL`
   - Expected: asleep(hit) equals `[true, true, true, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-003
step("Push the top crate of the stack")
val pushed = scene(true)
run(pushed, SETTLE)
pushed.apply_force(node(3), 200.0, 0.0, 0.0)
run(pushed, 1)
expect(asleep(pushed)).to_equal(STACK_AWAKE)
expect(pushed.get_velocity(node(3)).x > 1.0).to_equal(true)
step("Give the lowest crate a speed")
val struck = scene(true)
run(struck, SETTLE)
struck.bodies.vel_x[1] = 2.0
run(struck, 1)
expect(asleep(struck)).to_equal(STACK_AWAKE)
step("Put the top crate somewhere else")
val placed = scene(true)
run(placed, SETTLE)
placed.set_body_position(node(3), 0.0, 8.0, 3.0)
run(placed, 1)
expect(asleep(placed)).to_equal(STACK_AWAKE)
step("Let a ball fall on the single crate from 38.5 metres above it")
val hit = scene(true)
val _ = hit.add_dynamic_body(node(5), 5.0, 40.0, 0.0, 1.0)
val _ = hit.add_sphere_collider(node(5), 0.5)
# oracle: it arrives after sqrt(2 * 38.5 / 9.81) = 2.80 s, step 336, a little later with damping
run(hit, 330)
expect(asleep(hit)).to_equal(ALL)
run(hit, 20)
expect(asleep(hit)).to_equal([true, true, true, false])
```

</details>

#### fall when what they rest on is taken away

- Lower the floor by five metres
   - Expected: math_abs(world.get_position(node(4)).y - 0.19) < 0.03 is true
   - Expected: asleep(world) equals `NONE`
- Turn gravity around
   - Expected: up.get_position(node(4)).y > 1.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-004
step("Lower the floor by five metres")
val world = scene(true)
run(world, SETTLE)
world.set_body_position(node(0), 0.0, -5.5, 0.0)
run(world, 30)
# oracle: a quarter of a second of fall, 9.81 / 2 * 0.25^2 = 0.31 m
expect(math_abs(world.get_position(node(4)).y - 0.19) < 0.03).to_equal(true)
expect(asleep(world)).to_equal(NONE)
step("Turn gravity around")
val up = scene(true)
run(up, SETTLE)
up.config.gravity.y = 9.81
run(up, 60)
expect(up.get_position(node(4)).y > 1.0).to_equal(true)
```

</details>

#### are woken by a platform that moves into them

- Push a wall against the single crate with everything asleep
   - Expected: asleep(world) equals `ALL`
   - Expected: math_abs(world.get_position(node(4)).x - 4.0) < 0.05 is true
   - Expected: [world.is_sleeping(node(1)), world.is_sleeping(node(2)), world.is_sleeping(node(3))] equals `[true, true, true]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-005
step("Push a wall against the single crate with everything asleep")
val world = scene(true)
val _ = world.add_static_body(node(9), 7.0, 1.0, 0.0)
val _ = world.add_box_collider(node(9), 0.5, 1.0, 1.0)
run(world, SETTLE)
expect(asleep(world)).to_equal(ALL)
for i in 0..120:
    world.set_body_position(node(9), 7.0 - 2.0 * (i + 1).to_f64() / 120.0, 1.0, 0.0)
    run(world, 1)
# oracle: the wall's face ends at 4.5, half a crate from the centre of the crate
expect(math_abs(world.get_position(node(4)).x - 4.0) < 0.05).to_equal(true)
expect([world.is_sleeping(node(1)), world.is_sleeping(node(2)), world.is_sleeping(node(3))]).to_equal([true, true, true])
```

</details>

#### go on reporting their contacts

- Read the events before, while and after the scene sleeps
   - Expected: world.events().len() % 4 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-006
step("Read the events before, while and after the scene sleeps")
val world = scene(true)
world.step(1.0 / 60.0)
world.step(1.0 / 60.0)
for i in 0..150:
    # Frame 120 wakes the stack again.
    if i == 120: world.apply_force(node(3), 1.0, 0.0, 0.0)
    world.step(1.0 / 60.0)
    # oracle: floor-1, 1-2, 2-3 and floor-4
    expect(world.events().len() % 4).to_equal(0)
    for event in world.events(): expect(event.phase).to_equal(CONTACT_PHASE_STAY)
```

</details>

#### never include floating bodies or joints

- Let a body drift slowly in empty space, and hang another on a hinge
   - Expected: math_abs(world.get_position(node(5)).x - 0.1) < 0.000001 is true
   - Expected: world.is_sleeping(node(5)) is false
   - Expected: world.is_sleeping(node(4)) is false
   - Expected: world.is_sleeping(node(1)) is true
- Remove the hinge; the crate may sleep now. A new joint wakes the stack
   - Expected: world.remove_joint(joint) is true
   - Expected: world.is_sleeping(node(4)) is true
   - Expected: world.is_sleeping(node(3)) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-007
step("Let a body drift slowly in empty space, and hang another on a hinge")
val world = scene(true)
add_crate(world, 5, 0.0, 30.0)
world.bodies.gravity_scale[5] = 0.0
world.bodies.linear_damping[5] = 0.0
world.bodies.vel_x[5] = 0.05
val joint = world.add_hinge_joint(node(0), node(4), 5.0, 0.0, 0.0, 0.0, 0.0, 1.0)
run(world, 240)
expect(math_abs(world.get_position(node(5)).x - 0.1) < 0.000001).to_equal(true)
expect(world.is_sleeping(node(5))).to_equal(false)
expect(world.is_sleeping(node(4))).to_equal(false)
expect(world.is_sleeping(node(1))).to_equal(true)
step("Remove the hinge; the crate may sleep now. A new joint wakes the stack")
expect(world.remove_joint(joint)).to_equal(true)
run(world, 240)
expect(world.is_sleeping(node(4))).to_equal(true)
val _ = world.add_ball_joint(node(1), node(0), 0.0, 0.0, 0.0)
run(world, 1)
expect(world.is_sleeping(node(3))).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
