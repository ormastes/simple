# PhysicsWorld3D — box contact manifold

> A box-box face contact clips the incident face to the reference face and keeps

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 16 | 16 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# PhysicsWorld3D — box contact manifold

A box-box face contact clips the incident face to the reference face and keeps

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/engine/physics/physics2/box_manifold3d_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

A box-box face contact clips the incident face to the reference face and keeps
the corners below it, at most four, in polygon order. An edge contact has one
point. Every point carries its own depth and its own feature id.

## Scenarios

### box contact manifold

#### gives a flat cube its four bottom corners

- Unit cube at (3, 0.95, 1) sunk by 0.05 in a slab with its top at y = 0.5
   - Expected: m.len() equals `4`
   - Expected: count_at(m, 2.5, 0.45, 0.5, 0.05) equals `1`
   - Expected: count_at(m, 3.5, 0.45, 0.5, 0.05) equals `1`
   - Expected: count_at(m, 2.5, 0.45, 1.5, 0.05) equals `1`
   - Expected: count_at(m, 3.5, 0.45, 1.5, 0.05) equals `1`
   - Expected: distinct_ids(m) is true
   - Expected: c.normal_y equals `1.0`
   - Expected: near(m[k].point_x, order[k].0) is true
   - Expected: near(m[k].point_z, order[k].1) is true
   - Expected: m[k].feature_id_a equals `3`
   - Expected: m[k].feature_id_b equals `4 + 100 * k`
- Swap the boxes: the slab face is clipped to the cube
   - Expected: s.len() equals `4`
   - Expected: count_at(s, 2.5, 0.5, 0.5, 0.05) equals `1`
   - Expected: count_at(s, 3.5, 0.5, 1.5, 0.05) equals `1`
   - Expected: distinct_ids(s) is true
   - Expected: s[0].normal_y equals `-1.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Unit cube at (3, 0.95, 1) sunk by 0.05 in a slab with its top at y = 0.5")
val m = collide_obb_obb_manifold_3d(
    0.0, 0.0, 0.0, 5.0, 0.5, 5.0, 1.0, 0.0, 0.0, 0.0,
    3.0, 0.95, 1.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0)
# oracle: corners at x 3 +- 0.5, z 1 +- 0.5, y 0.95 - 0.5
expect(m.len()).to_equal(4)
expect(count_at(m, 2.5, 0.45, 0.5, 0.05)).to_equal(1)
expect(count_at(m, 3.5, 0.45, 0.5, 0.05)).to_equal(1)
expect(count_at(m, 2.5, 0.45, 1.5, 0.05)).to_equal(1)
expect(count_at(m, 3.5, 0.45, 1.5, 0.05)).to_equal(1)
expect(distinct_ids(m)).to_equal(true)
for c in m:
    expect(c.normal_y).to_equal(1.0)
# oracle for the order: the outline of the face -y starts at (+z, +x) and
# turns over (-z, +x), (-z, -x), (+z, -x); corner k has id 4 + 100 k
val order = [(3.5, 1.5), (3.5, 0.5), (2.5, 0.5), (2.5, 1.5)]
for k in [0, 1, 2, 3]:
    expect(near(m[k].point_x, order[k].0)).to_equal(true)
    expect(near(m[k].point_z, order[k].1)).to_equal(true)
    expect(m[k].feature_id_a).to_equal(3)
    expect(m[k].feature_id_b).to_equal(4 + 100 * k)

step("Swap the boxes: the slab face is clipped to the cube")
val s = collide_obb_obb_manifold_3d(
    3.0, 0.95, 1.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0,
    0.0, 0.0, 0.0, 5.0, 0.5, 5.0, 1.0, 0.0, 0.0, 0.0)
# oracle: same outline, now on the slab's top y = 0.5
expect(s.len()).to_equal(4)
expect(count_at(s, 2.5, 0.5, 0.5, 0.05)).to_equal(1)
expect(count_at(s, 3.5, 0.5, 1.5, 0.05)).to_equal(1)
expect(distinct_ids(s)).to_equal(true)
expect(s[0].normal_y).to_equal(-1.0)
```

</details>

#### clips an overhanging cube at the edge of its support

- Unit cube on a unit cube, moved by 0.2 along x and 0.1 along z
   - Expected: m.len() equals `4`
   - Expected: count_at(m, -0.3, 0.45, -0.4, 0.05) equals `1`
   - Expected: count_at(m, 0.5, 0.45, -0.4, 0.05) equals `1`
   - Expected: count_at(m, -0.3, 0.45, 0.5, 0.05) equals `1`
   - Expected: count_at(m, 0.5, 0.45, 0.5, 0.05) equals `1`
   - Expected: distinct_ids(m) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Unit cube on a unit cube, moved by 0.2 along x and 0.1 along z")
val m = collide_obb_obb_manifold_3d(
    0.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0,
    0.2, 0.95, 0.1, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0)
# oracle: shared area x -0.3..0.5, z -0.4..0.5
expect(m.len()).to_equal(4)
expect(count_at(m, -0.3, 0.45, -0.4, 0.05)).to_equal(1)
expect(count_at(m, 0.5, 0.45, -0.4, 0.05)).to_equal(1)
expect(count_at(m, -0.3, 0.45, 0.5, 0.05)).to_equal(1)
expect(count_at(m, 0.5, 0.45, 0.5, 0.05)).to_equal(1)
expect(distinct_ids(m)).to_equal(true)
```

</details>

#### reduces an octagon to a square around its centre

- Unit cube on a unit cube, turned 45 degrees about y
   - Expected: m.len() equals `4`
   - Expected: corners equals `4`
   - Expected: near(sx, 0.0) is true
   - Expected: near(sz, 0.0) is true
   - Expected: distinct_ids(m) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Unit cube on a unit cube, turned 45 degrees about y")
val m = collide_obb_obb_manifold_3d(
    0.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0,
    0.0, 0.95, 0.0, 0.5, 0.5, 0.5, C22, 0.0, S22, 0.0)
# oracle: the shared area is a regular octagon with corners
# (+-0.5, +-u) and (+-u, +-0.5), u = sqrt(2)/2 - 0.5. The kept points are
# every second corner, so they balance around the centre.
val u = HALF_SQRT2 - 0.5
expect(m.len()).to_equal(4)
var sx = 0.0
var sz = 0.0
var corners = 0
for c in m:
    sx = sx + c.point_x
    sz = sz + c.point_z
    val px = math_abs(c.point_x)
    val pz = math_abs(c.point_z)
    if (near(px, 0.5) and near(pz, u)) or (near(px, u) and near(pz, 0.5)):
        corners = corners + 1
expect(corners).to_equal(4)
expect(near(sx, 0.0)).to_equal(true)
expect(near(sz, 0.0)).to_equal(true)
expect(distinct_ids(m)).to_equal(true)
```

</details>

#### keeps two points for an edge on a face and one for crossed edges

- Cube standing on its edge, sunk by 0.1
   - Expected: m.len() equals `2`
   - Expected: count_at(m, 3.0, 0.4, 0.5, 0.1) equals `1`
   - Expected: count_at(m, 3.0, 0.4, -0.5, 0.1) equals `1`
- Two beams that cross edge to edge, sunk by 0.1
   - Expected: e.len() equals `1`
   - Expected: count_at(e, 0.3, HALF_SQRT2 - 0.05, 0.0, 0.1) equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Cube standing on its edge, sunk by 0.1")
val m = collide_obb_obb_manifold_3d(
    0.0, 0.0, 0.0, 5.0, 0.5, 5.0, 1.0, 0.0, 0.0, 0.0,
    3.0, 0.5 + HALF_SQRT2 - 0.1, 0.0, 0.5, 0.5, 0.5, C22, 0.0, 0.0, S22)
# oracle: the ends of the lowest edge, y = 0.4 at x = 3, z = +-0.5
expect(m.len()).to_equal(2)
expect(count_at(m, 3.0, 0.4, 0.5, 0.1)).to_equal(1)
expect(count_at(m, 3.0, 0.4, -0.5, 0.1)).to_equal(1)

step("Two beams that cross edge to edge, sunk by 0.1")
val e = collide_obb_obb_manifold_3d(
    0.0, 0.0, 0.0, 2.0, 0.5, 0.5, C22, S22, 0.0, 0.0,
    0.3, 2.0 * HALF_SQRT2 - 0.1, 0.4, 0.5, 0.5, 2.0, C22, 0.0, 0.0, S22)
# oracle: halfway between the edges, as the single contact reports
expect(e.len()).to_equal(1)
expect(count_at(e, 0.3, HALF_SQRT2 - 0.05, 0.0, 0.1)).to_equal(1)
```

</details>

#### gives no point to boxes that only touch or are apart

- Exactly touching faces, then a gap
   - Expected: m.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Exactly touching faces, then a gap")
for y in [1.0, 1.5]:
    val m = collide_obb_obb_manifold_3d(
        0.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0,
        0.0, y, 0.0, 0.5, 0.5, 0.5, 1.0, 0.0, 0.0, 0.0)
    expect(m.len()).to_equal(0)
```

</details>

### PhysicsWorld3D resting boxes

#### keeps a box level away from the floor's centre

- Rest a 1 kg cube at (2, 1, 1) for one second
   - Expected: worst < 0.001 is true
   - Expected: upright(world, 1) > 0.999999 is true
   - Expected: math_abs(p.x - 2.0) < 0.001 is true
   - Expected: math_abs(p.z - 1.0) < 0.001 is true
   - Expected: p.y <= 1.0 is true
   - Expected: p.y > 0.9895 is true
   - Expected: world.constraints.count equals `4`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Rest a 1 kg cube at (2, 1, 1) for one second")
var world = floor_world()
add_cube(world, 2, 2.0, 1.0, 1.0)
var worst = 0.0
var i = 0
while i < 120:
    run(world, 1)
    if spin(world, 1) > worst:
        worst = spin(world, 1)
    i = i + 1
print "worst spin {worst}"
# oracle: gravity acts through the middle of the four corners, so there is
# no torque; 0.001 rad/s leaves room for the unfinished solver iterations
expect(worst < 0.001).to_equal(true)
# oracle: the cube neither turns nor slides; it may sink by the slop of
# 0.01 plus one substep of fall, 9.81 / 240^2 < 0.0002
expect(upright(world, 1) > 0.999999).to_equal(true)
val p = world.get_position(node(2))
expect(math_abs(p.x - 2.0) < 0.001).to_equal(true)
expect(math_abs(p.z - 1.0) < 0.001).to_equal(true)
expect(p.y <= 1.0).to_equal(true)
expect(p.y > 0.9895).to_equal(true)
expect(world.constraints.count).to_equal(4)
```

</details>

#### does not throw a deeply sunk box out of the floor

- Start 0.1 deep and solve the contacts for half a second
   - Expected: world.constraints.count equals `4`
   - Expected: highest > 0.9899 is true
   - Expected: highest < 0.9901 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Start 0.1 deep and solve the contacts for half a second")
var world = floor_world()
add_cube(world, 2, 2.0, 0.9, 1.0)
var highest = 0.0
for _i in 0..120:
    world.detect_contacts()
    expect(world.constraints.count).to_equal(4)
    world.solve_contacts(1.0 / 240.0)
    val y = world.get_position(node(2)).y
    if y > highest: highest = y
# oracle: contact ends at y = 1; the allowed depth is 0.01, so the box
# comes up to 0.99 and not beyond
print "highest {highest}"
expect(highest > 0.9899).to_equal(true)
expect(highest < 0.9901).to_equal(true)
```

</details>

#### carries a box a hundred times heavier

- Put 100 kg on a box of 1 kg for two seconds
   - Expected: top.y > 2.0 - 2.0 * 0.021 is true
   - Expected: upright(world, 1) > 0.9999 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Put 100 kg on a box of 1 kg for two seconds")
var world = floor_world()
add_cube(world, 2, 2.0, 1.0, 1.0)
val _ = world.add_dynamic_body(node(3), 2.0, 2.0, 1.0, 100.0)
val _ = world.add_box_collider(node(3), 0.5, 0.5, 0.5)
run(world, 240)
val top = world.get_position(node(3))
print "heavy box {top.x} {top.y} {top.z}"
# oracle: two contacts, each at most slop + spring reach = 0.02 deep
expect(top.y > 2.0 - 2.0 * 0.021).to_equal(true)
expect(upright(world, 1) > 0.9999).to_equal(true)
```

</details>

#### keeps a stack that gets heavier upwards from leaning

- Stack six boxes, each twice as heavy as the one below, for two seconds
   - Expected: lean < 0.03 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Stack six boxes, each twice as heavy as the one below, for two seconds")
var world = floor_world()
var mass = 1.0
for i in 0..6:
    val _ = world.add_dynamic_body(node(i + 2), 2.0, 1.0 + i.to_f64(), 1.0, mass)
    val _ = world.add_box_collider(node(i + 2), 0.5, 0.5, 0.5)
    mass = mass * 2.0
run(world, 240)
val top = world.get_position(node(7))
val lean = math_abs(top.x - 2.0) + math_abs(top.z - 1.0)
print "lean {lean}"
# oracle: by symmetry the top stays over the base. Contacts that correct depth
# without turning the boxes let it lean by 0.13.
expect(lean < 0.03).to_equal(true)
```

</details>

#### keeps a box on a platform that the program lifts

- Raise the platform at 4.5 m/s for one second by setting its position
   - Expected: above > 0.975 is true
   - Expected: above <= 1.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Raise the platform at 4.5 m/s for one second by setting its position")
var world = floor_world()
add_cube(world, 2, 2.0, 1.0, 1.0)
var height = 0.0
for _i in 0..120:
    height = height + 4.5 / 120.0
    world.set_body_position(node(1), 0.0, height, 0.0)
    world.fixed_step(world.config.fixed_timestep)
val above = world.get_position(node(2)).y - height
print "above the platform {above}"
# oracle: touching is 1.0; slop + spring reach = 0.02 may be lost
expect(above > 0.975).to_equal(true)
expect(above <= 1.0).to_equal(true)
```

</details>

#### parts overlapping boxes gently in very small steps

- Sink a box into the floor and another into it, and take 300 steps of 10 microseconds
   - Expected: fastest < 1.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Sink a box into the floor and another into it, and take 300 steps of 10 microseconds")
var world = floor_world()
world.config.sub_steps = 1
add_cube(world, 2, 2.0, 0.9, 1.0)
add_cube(world, 3, 2.0, 1.85, 1.0)
var fastest = 0.0
for _i in 0..300:
    world.fixed_step(0.00001)
    val v = math_abs(world.bodies.vel_y[2])
    if v > fastest: fastest = v
print "fastest {fastest}"
# oracle: gravity alone gives 9.81 * 0.003 = 0.03 m/s; the springs part bodies
# with at most 1 m/s and the last pass takes that out again
expect(fastest < 1.0).to_equal(true)
```

</details>

#### does not gain height from bouncing

- Drop a fully elastic ball by two metres and follow three bounces
   - Expected: tops.len() >= 2 is true
   - Expected: t <= 3.0 is true
   - Expected: t > 2.98 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 27 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Drop a fully elastic ball by two metres and follow three bounces")
var config = default_physics_config_3d()
config.restitution = 1.0
var world = PhysicsWorld3D.create(config)
val _ = world.add_static_body(node(1), 0.0, 0.0, 0.0)
val _ = world.add_box_collider(node(1), 5.0, 0.5, 5.0)
val _ = world.add_dynamic_body(node(2), 0.0, 3.0, 0.0, 1.0)
val _ = world.add_sphere_collider(node(2), 0.5)
world.bodies.linear_damping[1] = 0.0
world.bodies.linear_damping[0] = 0.0
var tops: [f64] = []
var top = 0.0
for _i in 0..480:
    world.fixed_step(world.config.fixed_timestep)
    if world.bodies.vel_y[1] > 0.0:
        if world.bodies.pos_y[1] > top: top = world.bodies.pos_y[1]
    elif top > 0.0:
        tops.push(top)
        top = 0.0
print "tops {tops}"
# oracle: 2 * sqrt(2 * 2 / 9.81) = 1.28 s from top to top, so two tops in the
# four seconds after the first 0.64 s, each at the 3.0 that it started from
expect(tops.len() >= 2).to_equal(true)
for t in tops:
    expect(t <= 3.0).to_equal(true)
    expect(t > 2.98).to_equal(true)
```

</details>

#### keeps an offset stack of two boxes standing

- Put a second cube on the first, moved by 0.2 and 0.1, for one second
   - Expected: upright(world, 1) > 0.99999 is true
   - Expected: upright(world, 2) > 0.99999 is true
   - Expected: math_abs(low.x - 2.0) < 0.005 is true
   - Expected: math_abs(low.z - 1.0) < 0.005 is true
   - Expected: math_abs(high.x - 2.2) < 0.005 is true
   - Expected: math_abs(high.z - 1.1) < 0.005 is true
   - Expected: high.y > 1.975 is true
   - Expected: high.y <= 2.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Put a second cube on the first, moved by 0.2 and 0.1, for one second")
var world = floor_world()
add_cube(world, 2, 2.0, 1.0, 1.0)
add_cube(world, 3, 2.2, 2.0, 1.1)
run(world, 120)
# oracle: the upper centre is inside the shared area, so nothing tips
expect(upright(world, 1) > 0.99999).to_equal(true)
expect(upright(world, 2) > 0.99999).to_equal(true)
val low = world.get_position(node(2))
val high = world.get_position(node(3))
expect(math_abs(low.x - 2.0) < 0.005).to_equal(true)
expect(math_abs(low.z - 1.0) < 0.005).to_equal(true)
expect(math_abs(high.x - 2.2) < 0.005).to_equal(true)
expect(math_abs(high.z - 1.1) < 0.005).to_equal(true)
print "total drift {low.x - 2.0} {low.z - 1.0} {high.x - 2.2} {high.z - 1.1} {high.y}"
# oracle: two contacts may each sink by about the slop
expect(high.y > 1.975).to_equal(true)
expect(high.y <= 2.0).to_equal(true)
```

</details>

#### lays a tilted box flat

- Drop a cube tilted by 10 degrees from just above the floor
   - Expected: upright(world, 1) > 0.9999 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Drop a cube tilted by 10 degrees from just above the floor")
var world = floor_world()
add_cube(world, 2, 2.0, 1.1, 1.0)
world.set_body_rotation_quat(node(2), C5, 0.0, 0.0, S5)
run(world, 150)
# oracle: a tilt that the slop can hide is 0.01 rad, cos = 0.99995
expect(upright(world, 1) > 0.9999).to_equal(true)
```

</details>

#### stops rocking after a nudge

- Give a resting cube a small spin and wait one second
   - Expected: spin(world, 1) < 0.001 is true
   - Expected: upright(world, 1) > 0.9999 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Give a resting cube a small spin and wait one second")
var world = floor_world()
add_cube(world, 2, 2.0, 1.0, 1.0)
run(world, 10)
world.bodies.ang_vel_z[1] = 0.5
world.bodies.ang_vel_x[1] = 0.3
run(world, 120)
print "spin after a nudge {spin(world, 1)}"
# oracle: the energy is lost in inelastic corner contacts; at rest again
expect(spin(world, 1) < 0.001).to_equal(true)
expect(upright(world, 1) > 0.9999).to_equal(true)
```

</details>

#### repeats a run exactly

- Run the stack twice and compare the raw state
   - Expected: logs[0] equals `logs[1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Run the stack twice and compare the raw state")
var logs: [text] = []
for _run in [1, 2]:
    var world = floor_world()
    add_cube(world, 2, 2.0, 1.05, 1.0)
    add_cube(world, 3, 2.2, 2.1, 1.1)
    run(world, 30)
    var log = ""
    for b in [1, 2]:
        log = "{log}{world.bodies.pos_x[b]},{world.bodies.pos_y[b]},{world.bodies.pos_z[b]},{world.bodies.rot_w[b]},{world.bodies.rot_x[b]},{world.bodies.ang_vel_z[b]};"
    logs.push(log)
expect(logs[0]).to_equal(logs[1])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 16 |
| Active scenarios | 16 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
