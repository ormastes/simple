# What wakes sleeping bodies, and what never sleeps

> A conveyor belt that is switched on takes its parcels along. A floor that shrinks lets a

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# What wakes sleeping bodies, and what never sleeps

A conveyor belt that is switched on takes its parcels along. A floor that shrinks lets a

## At a Glance

| Field | Value |
|-------|-------|
| Category | Engine \| Physics |
| Status | Active |
| Source | `test/01_unit/lib/engine/physics/physics2/sleep3d_wake_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Examples

A conveyor belt that is switched on takes its parcels along. A floor that shrinks lets a
crate fall that slept on it.

## Scenarios

### Waking of bodies

#### stay awake while they only start to move

- Roll a ball with 0.1 N and let another roll down a slope of half a degree
   - Expected: math_abs(moved[0] - 0.143) < 0.01 is true
   - Expected: math_abs(moved[1] - 0.122) < 0.01 is true
   - Expected: [moved[2], moved[3]] equals `[moved[0], moved[1]]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-008
step("Roll a ball with 0.1 N and let another roll down a slope of half a degree")
var moved: [f64] = []
for sleep in [false, true]:
    val world = floor_world(sleep)
    val _ = add_ball(world, 1, 0.49)
    for _i in 0..240:
        world.apply_force(node(1), 0.1, 0.0, 0.0)
        run(world, 1)
    moved.push(world.get_position(node(1)).x)
    val slope = floor_world(sleep)
    slope.set_body_rotation_quat(node(0), 0.9999905, 0.0, 0.0, -0.0043633)
    val _ = add_ball(slope, 1, 0.495)
    run(slope, 240)
    moved.push(slope.get_position(node(1)).x)
# oracle: 5/7 of force over mass or of g sin 0.5 deg, for 2 s, less some damping
expect(math_abs(moved[0] - 0.143) < 0.01).to_equal(true)
expect(math_abs(moved[1] - 0.122) < 0.01).to_equal(true)
# oracle: the same with sleep
expect([moved[2], moved[3]]).to_equal([moved[0], moved[1]])
```

</details>

#### fall asleep only when their whole group rests

- Spin a ball in place on top of the stack
   - Expected: asleep(world) equals `STACK_AWAKE`
- Stop it
   - Expected: asleep(world) equals `ALL`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-009
step("Spin a ball in place on top of the stack")
val world = scene()
val ball = add_ball(world, 5, 2.44)
world.bodies.angular_damping[ball] = 0.0
world.bodies.ang_vel_y[ball] = 1.0
run(world, SETTLE)
expect(asleep(world)).to_equal(STACK_AWAKE)
step("Stop it")
world.bodies.ang_vel_y[ball] = 0.0
run(world, SETTLE)
expect(asleep(world)).to_equal(ALL)
```

</details>

#### stay awake while something pulls at them in vain

- Push a crate with less than friction holds, and block one on a moving belt
   - Expected: slept equals `0`
   - Expected: asleep(pushed) equals `[true, true, false]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-012
step("Push a crate with less than friction holds, and block one on a moving belt")
val pushed = scene()
val belt = scene()
belt.bodies.vel_x[0] = 0.5
val _ = belt.add_static_body(node(6), 6.0, 0.5, 0.0)
val _ = belt.add_box_collider(node(6), 0.5, 0.5, 0.5)
var slept = 0
for _i in 0..240:
    pushed.apply_force(node(3), 1.0, 0.0, 0.0)
    run(pushed, 1)
    run(belt, 1)
    if pushed.is_sleeping(node(3)) or belt.is_sleeping(node(3)): slept = slept + 1
expect(slept).to_equal(0)
expect(asleep(pushed)).to_equal([true, true, false])
```

</details>

#### wake for changes that move nothing

- Shrink the floor below the single crate
   - Expected: shrunk.resize_box_collider(node(0), 2.0, 0.5, 2.0) is true
   - Expected: shrunk.get_position(node(3)).y < 0.0 is true
- Turn the floor, apply a torque, give the floor a speed, take friction away
   - Expected: asleep(turned) equals `NONE`
   - Expected: asleep(twisted) equals `STACK_AWAKE`
   - Expected: belt.get_position(node(3)).x > 6.0 is true
   - Expected: asleep(grown) equals `ALL`
   - Expected: asleep(grown) equals `[true, true, false]`
   - Expected: asleep(slick) equals `NONE`


<details>
<summary>Executable SSpec</summary>

Runnable source: 35 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-010
step("Shrink the floor below the single crate")
val shrunk = scene()
run(shrunk, SETTLE)
expect(shrunk.resize_box_collider(node(0), 2.0, 0.5, 2.0)).to_equal(true)
run(shrunk, 60)
expect(shrunk.get_position(node(3)).y < 0.0).to_equal(true)
step("Turn the floor, apply a torque, give the floor a speed, take friction away")
val turned = scene()
run(turned, SETTLE)
turned.set_body_rotation_quat(node(0), 0.9999619, 0.0, 0.0, -0.0087265)
run(turned, 1)
expect(asleep(turned)).to_equal(NONE)
val twisted = scene()
run(twisted, SETTLE)
twisted.apply_torque(node(2), 0.0, 1.0, 0.0)
run(twisted, 1)
expect(asleep(twisted)).to_equal(STACK_AWAKE)
val belt = scene()
run(belt, SETTLE)
belt.bodies.vel_x[0] = 1.0
run(belt, 180)
expect(belt.get_position(node(3)).x > 6.0).to_equal(true)
val grown = scene()
val _ = grown.add_static_body(node(6), 4.2, 0.5, 0.0)
run(grown, SETTLE)
expect(asleep(grown)).to_equal(ALL)
val _ = grown.add_box_collider(node(6), 0.5, 0.5, 0.5)
run(grown, 1)
expect(asleep(grown)).to_equal([true, true, false])
val slick = scene()
run(slick, SETTLE)
slick.config.friction = 0.0
run(slick, 1)
expect(asleep(slick)).to_equal(NONE)
```

</details>

#### leave no contacts behind when they wake

- Lift the single crate off the floor and look at the events
   - Expected: world.last_events.len() equals `3`
   - Expected: world.last_events.len() equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-011
step("Lift the single crate off the floor and look at the events")
val world = scene()
run(world, SETTLE)
world.set_body_position(node(3), 5.0, 10.0, 0.0)
world.last_events = []
run(world, 1)
# oracle: floor-3 ends; floor-1 and 1-2 stay
expect(world.last_events.len()).to_equal(3)
world.last_events = []
run(world, 1)
expect(world.last_events.len()).to_equal(2)
```

</details>

#### fall when a cluster that sleeps is broken

- Rest three bonded chunks on two pillars and cut the bonds of the middle one
   - Expected: world.is_sleeping(node(3)) is true
   - Expected: world.clusters[0].cluster.strike(0, 100.0) > 0 is true
   - Expected: world.get_position(node(3)).y < 1.5 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-013
step("Rest three bonded chunks on two pillars and cut the bonds of the middle one")
val world = floor_world(true)
for i in 0..2:
    val _ = world.add_static_body(node(7 + i), i.to_f64() * 2.0 - 1.0, 1.0, 0.0)
    val _ = world.add_box_collider(node(7 + i), 0.45, 1.0, 0.5)
var bridge = ChunkCluster.create()
# Small gaps, so that the chunks do not touch once the bonds are gone
for x in [0.0, -1.01, 1.01]:
    val _ = bridge.add_box_chunk(x, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
for side in [1, 2]:
    val _ = bridge.add_bond(0, side, 50.0)
expect(world.add_cluster_body(node(3), bridge, ClusterMotion(
    x: 0.0, y: 2.49, z: 0.0, rot_w: 1.0, rot_x: 0.0, rot_y: 0.0, rot_z: 0.0,
    vel_x: 0.0, vel_y: 0.0, vel_z: 0.0, ang_x: 0.0, ang_y: 0.0, ang_z: 0.0))).to_equal(true)
world.set_breakage_pool([node(10), node(11)], 2)
run(world, SETTLE)
expect(world.is_sleeping(node(3))).to_equal(true)
expect(world.clusters[0].cluster.strike(0, 100.0) > 0).to_equal(true)
world.clusters[0].pending = true
run(world, 60)
# oracle: half a second of fall, 9.81 / 2 * 0.5^2 = 1.23 m
expect(world.get_position(node(3)).y < 1.5).to_equal(true)
```

</details>

#### fall when their support goes just before they would sleep

- Find the step with which the scene falls asleep
- Take the floor away, shrink it or turn gravity around at most three steps earlier
   - Expected: world.resize_box_collider(node(0), 20.0, 0.1, 20.0) is true
   - Expected: math_abs(world.get_position(node(2)).y - 1.47) > 0.3 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-014
step("Find the step with which the scene falls asleep")
val trial = scene()
var last = 0
while asleep(trial) != ALL and last < 400:
    run(trial, 1)
    last = last + 1
step("Take the floor away, shrink it or turn gravity around at most three steps earlier")
for early in 1..4:
    for how in 0..3:
        val world = scene()
        run(world, last - early)
        if how == 0:
            world.set_body_position(node(0), 0.0, -20.0, 0.0)
        elif how == 1:
            expect(world.resize_box_collider(node(0), 20.0, 0.1, 20.0)).to_equal(true)
        else:
            world.config.gravity.y = 9.81
        run(world, 60)
        expect(math_abs(world.get_position(node(2)).y - 1.47) > 0.3).to_equal(true)
```

</details>

#### can be looked at between steps

- Move the floor of a sleeping scene, add a body and detect contacts
   - Expected: world.constraints.count > 0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-SLEEP-015
step("Move the floor of a sleeping scene, add a body and detect contacts")
val world = scene()
run(world, SETTLE)
world.set_body_position(node(0), 0.0, -0.501, 0.0)
run(world, 1)
add_crate(world, 5, 9.0, 0.0)
world.detect_contacts()
expect(world.constraints.count > 0).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 8 |
| Active scenarios | 8 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
