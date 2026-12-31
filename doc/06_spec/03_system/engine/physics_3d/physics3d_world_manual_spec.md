# physics3d_world_manual_spec

> How to simulate rigid bodies with `PhysicsWorld3D`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 8 | 8 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# physics3d_world_manual_spec

How to simulate rigid bodies with `PhysicsWorld3D`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/physics3d_world_manual_spec.spl` |
| Updated | 2026-12-31 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to simulate rigid bodies with `PhysicsWorld3D`.

It shows how to set up a world, add bodies and joints, step it, and read positions and
contacts. Written for people who call the engine; no knowledge of the solver is needed. Every page below is
also a test that compares the engine with an answer known from mechanics.

## Operator workflow

1. Take `default_physics_config_3d()` and change what you need. Units are metres,
   kilograms and seconds; y points up.
2. Create the world. Give every body a `NodeId` of its own.
3. Add a body, then its collider: a sphere, a box (half extents) or an upright capsule.
4. Call `step(dt)` once per frame with the time that passed. The world runs as many
   fixed steps of 1/120 s as fit and keeps the rest for the next call.
5. Read `get_position`, `get_velocity` and `events()` after the call.

## Compatibility and limitations

Unsupported: continuous collision. A body that moves farther than the thickness of an
obstacle within one substep of 1/240 s can pass through it, so keep
`speed / 240 < thickness`. The solver leaves an overlap of about `slop` (1 cm) at rest.
Capsules stay upright and collide with boxes only. There is no call to set a velocity or
the drag; the pages below write `world.bodies.vel_x[i]` and `linear_damping[i]`, where
`i` is what `add_dynamic_body` returned.

## Verification guidance and troubleshooting

A body that sinks a centimetre is normal, see `slop`. A body that falls through the
floor has no collider, or the floor is thinner than the limit above. A force that seems
to do nothing was applied once: forces last for one `step` call.

## Scenarios

### Using the 3D physics world

#### drops a body as free fall predicts

- Create a world with the default gravity of 9.81 m/s2
- Add a 2 kg ball at a height of 100 m and take its air drag away
- Step the world for one second
- Read the position and the velocity of the ball
   - Expected: near(at.y, 100.0 - fallen, 0.000001) is true
   - Expected: near(at.y, 100.0 - GRAVITY / 2.0, 0.021) is true
   - Expected: near(speed.y, 0.0 - GRAVITY, 0.000001) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-001
step("Create a world with the default gravity of 9.81 m/s2")
val world = PhysicsWorld3D.create(default_physics_config_3d())
step("Add a 2 kg ball at a height of 100 m and take its air drag away")
val ball = add_ball(world, 1, 0.0, 100.0, 0.5, 2.0)
world.bodies.linear_damping[ball] = 0.0
step("Step the world for one second")
run_ticks(world, 120)
step("Read the position and the velocity of the ball")
val at = world.get_position(node(1))
val speed = world.get_velocity(node(1))
# oracle: 240 substeps of h = 1/240 that change the speed first fall
#   g h^2 n (n + 1) / 2, which is 2 cm more than g t^2 / 2.
val fallen = GRAVITY * 240.0 * 241.0 / 2.0 / 57600.0
expect(near(at.y, 100.0 - fallen, 0.000001)).to_equal(true)
expect(near(at.y, 100.0 - GRAVITY / 2.0, 0.021)).to_equal(true)
expect(near(speed.y, 0.0 - GRAVITY, 0.000001)).to_equal(true)
```

</details>

#### rests a stack of boxes on the floor

- Add a floor: a static body with a box collider
- Put five 1 m boxes on top of each other
- Step for three seconds
- The top box is still on top, within a slop of 1 cm per contact
   - Expected: top.y > 4.5 - 0.06 and top.y < 4.501 is true
   - Expected: math_abs(top.x) < 0.01 and math_abs(top.z) < 0.01 is true
   - Expected: math_abs(world.get_velocity(node(6)).y) < 0.02 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-002
step("Add a floor: a static body with a box collider")
val world = world_with_floor()
step("Put five 1 m boxes on top of each other")
for i in 0..5:
    add_box(world, 2 + i, 0.0, 0.5 + i.to_f64(), 0.5, 1.0)
step("Step for three seconds")
run_ticks(world, 360)
step("The top box is still on top, within a slop of 1 cm per contact")
val top = world.get_position(node(6))
expect(top.y > 4.5 - 0.06 and top.y < 4.501).to_equal(true)
expect(math_abs(top.x) < 0.01 and math_abs(top.z) < 0.01).to_equal(true)
expect(math_abs(world.get_velocity(node(6)).y) < 0.02).to_equal(true)
```

</details>

#### slides a box to a halt after the distance that friction allows

- Rest a box on the floor; the default friction coefficient is 0.4
- Give it a speed of 2 m/s along the floor
- It stopped after v^2 / (2 mu g) = 0.51 m
   - Expected: near(slid, 4.0 / (2.0 * 0.4 * GRAVITY), 0.015) is true
   - Expected: math_abs(world.get_velocity(node(2)).x) < 0.001 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-003
step("Rest a box on the floor; the default friction coefficient is 0.4")
val world = world_with_floor()
val slider = world.add_dynamic_body(node(2), 0.0, 0.1, 0.0, 3.0)
world.add_box_collider(node(2), 0.5, 0.1, 0.5)
run_ticks(world, 30)
val start = world.get_position(node(2)).x
step("Give it a speed of 2 m/s along the floor")
world.bodies.vel_x[slider] = 2.0
run_ticks(world, 120)
step("It stopped after v^2 / (2 mu g) = 0.51 m")
val slid = world.get_position(node(2)).x - start
expect(near(slid, 4.0 / (2.0 * 0.4 * GRAVITY), 0.015)).to_equal(true)
expect(math_abs(world.get_velocity(node(2)).x) < 0.001).to_equal(true)
```

</details>

#### keeps momentum and energy in an elastic hit

- Create a world without gravity and with a restitution of 1
- Send a 1 kg ball at 6 m/s into a resting 2 kg ball
- The speeds are those of a one-dimensional elastic collision
   - Expected: near(world.get_velocity(node(1)).x, -2.0, 0.000001) is true
   - Expected: near(world.get_velocity(node(2)).x, 4.0, 0.000001) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-004
step("Create a world without gravity and with a restitution of 1")
val world = weightless_world(1.0)
step("Send a 1 kg ball at 6 m/s into a resting 2 kg ball")
val light = add_ball(world, 1, -1.0, 0.0, 0.5, 1.0)
val heavy = add_ball(world, 2, 0.5, 0.0, 0.5, 2.0)
world.bodies.linear_damping[light] = 0.0
world.bodies.linear_damping[heavy] = 0.0
world.bodies.vel_x[light] = 6.0
run_ticks(world, 60)
step("The speeds are those of a one-dimensional elastic collision")
# oracle: (m1 - m2) / (m1 + m2) * 6 = -2 and 2 m1 / (m1 + m2) * 6 = 4
expect(near(world.get_velocity(node(1)).x, -2.0, 0.000001)).to_equal(true)
expect(near(world.get_velocity(node(2)).x, 4.0, 0.000001)).to_equal(true)
```

</details>

#### reports when a contact begins, lasts and ends

- Drop a ball from 5 cm above the floor
- Step until it lands and read events() after each step
   - Expected: begins >= 1 is true
   - Expected: stays > 30 is true
- Throw it up: the contact ends once
   - Expected: ends equals `1)  # oracle: one pair of bodies parted once`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-005
step("Drop a ball from 5 cm above the floor")
val world = world_with_floor()
val ball = add_ball(world, 2, 0.0, 0.55, 0.5, 1.0)
step("Step until it lands and read events() after each step")
var begins = 0
var stays = 0
for _i in 0..60:
    world.step(TICK)
    for event in world.events():
        if event.phase == CONTACT_PHASE_BEGIN: begins = begins + 1
        if event.phase == CONTACT_PHASE_STAY: stays = stays + 1
expect(begins >= 1).to_equal(true)
expect(stays > 30).to_equal(true)
step("Throw it up: the contact ends once")
world.bodies.vel_y[ball] = 5.0
var ends = 0
for _i in 0..12:
    world.step(TICK)
    for event in world.events():
        if event.phase == CONTACT_PHASE_END: ends = ends + 1
expect(ends).to_equal(1)  # oracle: one pair of bodies parted once
```

</details>

#### carries the weight of a body in its contact impulses

- Rest a 3 kg box on the floor for a second
- Add up the normal impulses of its contact points
   - Expected: world.constraints.count equals `4)  # oracle: a flat box stands on four corners`
   - Expected: near(sum, 3.0 * GRAVITY / 240.0, 0.001) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-006
step("Rest a 3 kg box on the floor for a second")
val world = world_with_floor()
add_box(world, 2, 0.0, 0.5, 0.5, 3.0)
run_ticks(world, 120)
step("Add up the normal impulses of its contact points")
var sum = 0.0
for i in 0..world.constraints.count:
    sum = sum + world.constraints.lambda_normal[i]
expect(world.constraints.count).to_equal(4)  # oracle: a flat box stands on four corners
# oracle: weight times one substep, 3 kg * 9.81 m/s2 / 240
expect(near(sum, 3.0 * GRAVITY / 240.0, 0.001)).to_equal(true)
```

</details>

#### swings a jointed body with the period of a pendulum

- Hang a ball 2 m to the side and below a fixed point, 0.1 rad out
- Join both with a ball joint at the fixed point
   - Expected: joint >= 0 is true
- Step until it has crossed the middle twice
- The time is three quarters of 2 pi sqrt((L^2 + k^2) / (g L))
   - Expected: near(ticks.to_f64() * TICK, 0.75 * period, 0.02) is true
   - Expected: near(length, 2.0, 0.001) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-007
step("Hang a ball 2 m to the side and below a fixed point, 0.1 rad out")
val world = PhysicsWorld3D.create(default_physics_config_3d())
world.add_static_body(node(1), 0.0, 10.0, 0.0)
val bob = world.add_dynamic_body(node(2), 0.1996668, 8.0099917, 0.0, 1.0)
world.bodies.linear_damping[bob] = 0.0
world.bodies.angular_damping[bob] = 0.0
step("Join both with a ball joint at the fixed point")
val joint = world.add_ball_joint(node(1), node(2), 0.0, 10.0, 0.0)
expect(joint >= 0).to_equal(true)
step("Step until it has crossed the middle twice")
var crossings = 0
var ticks = 0
var last = 1.0
while crossings < 2 and ticks < 600:
    world.step(TICK)
    ticks = ticks + 1
    val x = world.get_position(node(2)).x
    if x * last < 0.0:
        crossings = crossings + 1
        last = x
step("The time is three quarters of 2 pi sqrt((L^2 + k^2) / (g L))")
# oracle: L = 2 m; a body without a collider has k^2 = 0.4 m2; 0.1 rad adds 0.06 %
val period = 6.283185307 * math_sqrt((4.0 + 0.4) / (GRAVITY * 2.0))
expect(near(ticks.to_f64() * TICK, 0.75 * period, 0.02)).to_equal(true)
val at = world.get_position(node(2))
val length = math_sqrt(at.x * at.x + (at.y - 10.0) * (at.y - 10.0))
expect(near(length, 2.0, 0.001)).to_equal(true)
```

</details>

#### rejects a time that is no time instead of moving anything

- Step a falling ball by zero and by a negative time
- The ball has not moved
   - Expected: world.get_position(node(1)).y equals `10.0)  # oracle: its starting height`
- One regular step moves it
   - Expected: world.get_position(node(1)).y < 10.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-WORLD-008
step("Step a falling ball by zero and by a negative time")
val world = PhysicsWorld3D.create(default_physics_config_3d())
add_ball(world, 1, 0.0, 10.0, 0.5, 1.0)
world.step(0.0)
world.step(-1.0)
step("The ball has not moved")
expect(world.get_position(node(1)).y).to_equal(10.0)  # oracle: its starting height
step("One regular step moves it")
world.step(TICK)
expect(world.get_position(node(1)).y < 10.0).to_equal(true)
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
