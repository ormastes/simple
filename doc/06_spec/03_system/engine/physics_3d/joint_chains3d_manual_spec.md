# joint_chains3d_manual_spec

> How to build chains, ropes and arms from jointed bodies with `PhysicsWorld3D`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# joint_chains3d_manual_spec

How to build chains, ropes and arms from jointed bodies with `PhysicsWorld3D`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/joint_chains3d_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to build chains, ropes and arms from jointed bodies with `PhysicsWorld3D`.

It shows a light chain in free swing, a heavy load on a light chain, and motors and stops
in an arm. Written for people who call the engine; no knowledge of the solver is needed.
Every page below is also a test with an answer known from mechanics.

## Operator workflow

1. Create the world and add the bodies at their places; a static body holds the end.
2. Join neighbours with `add_ball_joint`, `add_hinge_joint`, `add_slider_joint` or
   `add_weld_joint`. Anchors and axes are given in the world, as the bodies stand; a weld
   needs neither.
3. Give a hinge or slider a motor with `set_hinge_motor` or `set_slider_motor`, and stops
   with `set_hinge_limits` or `set_slider_limits`.
4. Call `step(dt)` as always. Joints that share a body are solved together, so no number
   of iterations has to be tuned for long chains or for heavy loads on light links.

## Compatibility and limitations

A body that is very light to turn for the load on its joints is given more inertia for a
substep, just enough to keep it stable; its swings and spins against its neighbours are
damped. A thin shaft (inertia 0.00125 kg m2) with an overhung load of 20 kg keeps its spin;
with 40 kg it stops within a second. Where
links whip around by more than about 60 degrees in one substep of 1/240 s the speeds
are corrected in a simpler way that loses some energy.

Links that strong motors throw against stops can overrun them for a moment: seen in 14 of
200 random arms, mostly with links thinner than a fifth of their length.

A body with very many joints, as a hub with over about 40 hinges or 65 balls, and a net
wider than about 14 by 14 are solved one joint after another. There, light bodies can
still fly apart. Nets are slow before that, 0.2 s a step for 10 by 10; use the cloth
solver for them.

## Verification guidance and troubleshooting

An arm that does not reach the speed of its motor needs a higher `max_torque`; the motor
gives exactly that and no more. A chain that sags apart has bodies without mass, or the
anchors were given in the axes of the body and not in the world.

## Scenarios

### Chains of jointed bodies

#### swings a chain of beads that hardly resist turning

- Five beads of 1 kg and 1 cm radius, 1 m apart, start level; ball joints halfway
- In 1.5 seconds of fall and whip the energy, 0 J at the start, never rises by 1 % of the 147 J it could release
- The last bead is never farther from the hook than the 5 m that the chain is long
- The chain fell: the last bead has been below the hook


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Five beads of 1 kg and 1 cm radius, 1 m apart, start level; ball joints halfway")
val world = world_with(GRAVITY)
for i in 1..6:
    add_ball(world, i, i as f64, 0.0, 1.0, 0.01)
    val joint = world.add_ball_joint(node(i - 1), node(i), i as f64 - 0.5, 0.0, 0.0)
step("In 1.5 seconds of fall and whip the energy, 0 J at the start, never rises by 1 % of the 147 J it could release")
var highest = -1000000.0
var farthest = 0.0
for _k in 0..180:
    world.step(TICK)
    val now = energy(world, 5, 1.0, 0.00004)
    if now > highest: highest = now
    val p = world.get_position(node(5))
    val reach = math_sqrt(p.x * p.x + p.y * p.y + p.z * p.z)
    if reach > farthest: farthest = reach
expect(highest).to_be_less_than(1.47)
step("The last bead is never farther from the hook than the 5 m that the chain is long")
expect(farthest).to_be_less_than(5.001)
step("The chain fell: the last bead has been below the hook")
expect(world.get_position(node(5)).y).to_be_less_than(-1.0)
```

</details>

#### swings a load of 10 kg on links of 10 g like a pendulum

- Four links of 10 g, 20 cm apart, and a load of 10 kg at 1 m, all 0.05 rad from upright
- It passes upright after a quarter period: T = 2 pi sqrt(1 m / 9.81 m/s2) = 2.006 s, so 0.5016 s
- A load 1000 times as heavy as a link does not stretch the chain by 0.1 mm


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Four links of 10 g, 20 cm apart, and a load of 10 kg at 1 m, all 0.05 rad from upright")
val world = world_with(GRAVITY)
val sine = 0.049979169270678
val cosine = 0.998750260394966
for i in 1..6:
    val at = 0.2 * i as f64
    add_ball(world, i, at * sine, 0.0 - at * cosine, if i == 5: 10.0 else: 0.01, 0.03)
    val joint = world.add_ball_joint(node(i - 1), node(i), (at - 0.1) * sine, 0.0 - (at - 0.1) * cosine, 0.0)
step("It passes upright after a quarter period: T = 2 pi sqrt(1 m / 9.81 m/s2) = 2.006 s, so 0.5016 s")
var crossing = 0.0
var before = world.get_position(node(5)).x
for k in 1..67:
    world.step(TICK)
    val x = world.get_position(node(5)).x
    if crossing == 0.0 and x <= 0.0: crossing = (k as f64 - 1.0 + before / (before - x)) * TICK
    before = x
expect(math_abs(crossing - 0.5016)).to_be_less_than(0.01)
step("A load 1000 times as heavy as a link does not stretch the chain by 0.1 mm")
val p = world.get_position(node(5))
expect(math_sqrt(p.x * p.x + p.y * p.y + p.z * p.z)).to_be_less_than(1.0001)
```

</details>

#### turns a shaft with the full torque of its motor and no more

- Two discs of 1 kg m2, welded into a shaft; the motor at its end wants 100 rad/s with 3 N m
   - Expected: world.set_hinge_motor(hinge, 100.0, 3.0) is true
- After 1 s: 3 N m * 1 s / 2 kg m2 = 1.5 rad/s, the same for both


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Two discs of 1 kg m2, welded into a shaft; the motor at its end wants 100 rad/s with 3 N m")
val world = world_with(0.0)
for i in 1..3:
    val body = world.add_dynamic_body(node(i), 0.0, 0.0, i as f64, 1.0)
    world.bodies.set_inverse_inertia(body, [1.0, 1.0, 1.0, 0.0, 0.0, 0.0])
    world.bodies.angular_damping[body] = 0.0
val hinge = world.add_hinge_joint(node(0), node(1), 0.0, 0.0, 0.5, 0.0, 0.0, 1.0)
val weld = world.add_weld_joint(node(1), node(2))
expect(world.set_hinge_motor(hinge, 100.0, 3.0)).to_equal(true)
for _k in 0..120: world.step(TICK)
step("After 1 s: 3 N m * 1 s / 2 kg m2 = 1.5 rad/s, the same for both")
val near = world.get_angular_velocity(node(1)).z
val far = world.get_angular_velocity(node(2)).z
expect(math_abs(near - 1.5)).to_be_less_than(0.015)
expect(math_abs(near - far)).to_be_less_than(0.000001)
```

</details>

#### holds an arm of three links against its stops

- Three links of 1 kg, 0.5 m apart, each hinge driven at 1 rad/s with 200 N m up to a stop at 0.5 rad
   - Expected: world.set_hinge_motor(hinge, 1.0, 200.0) is true
   - Expected: world.set_hinge_limits(hinge, -0.5, 0.5) is true
- No hinge ever passes its stop by 0.001 rad
- After 0.8 s all three rest at their stops: the links stand at 0.5, 1.0 and 1.5 rad


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Three links of 1 kg, 0.5 m apart, each hinge driven at 1 rad/s with 200 N m up to a stop at 0.5 rad")
val world = world_with(GRAVITY)
for i in 1..4:
    add_ball(world, i, 0.5 * i as f64, 0.0, 1.0, 0.15)
    val hinge = world.add_hinge_joint(node(i - 1), node(i), 0.5 * i as f64 - 0.25, 0.0, 0.0, 0.0, 0.0, 1.0)
    expect(world.set_hinge_motor(hinge, 1.0, 200.0)).to_equal(true)
    expect(world.set_hinge_limits(hinge, -0.5, 0.5)).to_equal(true)
step("No hinge ever passes its stop by 0.001 rad")
var farthest = 0.0
for _k in 0..100:
    world.step(TICK)
    for i in 0..3:
        if world.hinge_angle(i) > farthest: farthest = world.hinge_angle(i)
expect(farthest).to_be_less_than(0.501)
step("After 0.8 s all three rest at their stops: the links stand at 0.5, 1.0 and 1.5 rad")
for i in 0..3: expect(world.hinge_angle(i)).to_be_greater_than(0.499)
val p = world.get_position(node(3))
expect(math_abs(p.x - 0.9766)).to_be_less_than(0.002)
expect(math_abs(p.y - 0.9098)).to_be_less_than(0.002)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
