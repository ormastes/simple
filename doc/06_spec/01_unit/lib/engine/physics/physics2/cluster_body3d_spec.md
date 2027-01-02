# PhysicsWorld3D — breakable cluster bodies

> `add_cluster_body` puts a ChunkCluster in the world as one body with one box

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# PhysicsWorld3D — breakable cluster bodies

`add_cluster_body` puts a ChunkCluster in the world as one body with one box

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/engine/physics/physics2/cluster_body3d_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

`add_cluster_body` puts a ChunkCluster in the world as one body with one box
collider per chunk. After each fixed step the normal impulses on every chunk are
added up and passed to `ChunkCluster.strike`. When the cluster falls apart, the
first piece keeps the body and every other piece gets a new body on a node that
the caller reserved.

Conservation tolerance used here: 1e-9 absolute on values of order 1 to 10.

## Scenarios

### cluster body

#### carries the mass and inertia of its chunks

- Add an L of three cubes, turned 90 degrees about z, moving and tumbling
   - Expected: added is true
   - Expected: world.body_count() equals `1`
   - Expected: world.collider_count equals `3`
- Break off the cube at the end
   - Expected: world.body_count() equals `2`
   - Expected: near(world.bodies.inv_mass[0], 1.0 / 3.0) is true
   - Expected: near(world.bodies.inv_mass[1], 1.0) is true
   - Expected: near(p.x, 0.5) is true
   - Expected: near(p.y, 2.75) is true
   - Expected: near(v.x, -1.25) is true
   - Expected: near(v.y, 1.5) is true
   - Expected: near(v.z, -0.25) is true
- The chunks did not move: probe each one from above
   - Expected: hit.has_hit is true
   - Expected: near(hit.distance, 4.5) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 49 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Add an L of three cubes, turned 90 degrees about z, moving and tumbling")
var world = quiet_world()
var cluster = ChunkCluster.create()
val _ = cluster.add_box_chunk(0.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_box_chunk(1.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_box_chunk(0.0, 1.0, 0.0, 0.5, 0.5, 0.5, 2.0)
val _ = cluster.add_bond(0, 1, 5.0)
val _ = cluster.add_bond(0, 2, 50.0)
val added = world.add_cluster_body(node(1), cluster, ClusterMotion(
    x: 0.0, y: 2.0, z: 0.0,
    rot_w: HALF_SQRT2, rot_x: 0.0, rot_y: 0.0, rot_z: HALF_SQRT2,
    vel_x: 1.0, vel_y: 0.0, vel_z: 0.0,
    ang_x: 1.0, ang_y: 2.0, ang_z: 3.0))
expect(added).to_equal(true)
expect(world.body_count()).to_equal(1)
expect(world.collider_count).to_equal(3)
# oracle: chunk centres relative to the centre of mass, in world axes, are
# (0.5, -0.25), (0.5, 0.75) and (-0.5, -0.25) with masses 1, 1, 2; a cube
# adds m/6 on every axis, 2/3 in total:
#   Ixx = 0.75 + 2/3, Iyy = 1 + 2/3, Izz = 1.75 + 2/3, Ixy = -0.5
#   I * (1, 2, 3) = (5/12, 17/6, 7.25); orbit (0,2,0) x (4,0,0) = (0, 0, -8)
val expected: [f64] = [4.0, 4.0, 0.0, 0.0, 5.0 / 12.0, 17.0 / 6.0, -0.75]
expect_totals(world, expected)

step("Break off the cube at the end")
world.collider_impulse[1] = 6.0
world.break_clusters()
# oracle: bond 0-1 breaks at 5; the pieces hold the same totals
expect(world.body_count()).to_equal(2)
expect(near(world.bodies.inv_mass[0], 1.0 / 3.0)).to_equal(true)
expect(near(world.bodies.inv_mass[1], 1.0)).to_equal(true)
expect_totals(world, expected)
# oracle: the cube was at (0.5, 0.75) from (0, 2, 0) and
#   v = (1, 0, 0) + (1, 2, 3) x (0.5, 0.75, 0) = (-1.25, 1.5, -0.25)
val p = world.get_position(node(10))
val v = world.get_velocity(node(10))
expect(near(p.x, 0.5)).to_equal(true)
expect(near(p.y, 2.75)).to_equal(true)
expect(near(v.x, -1.25)).to_equal(true)
expect(near(v.y, 1.5)).to_equal(true)
expect(near(v.z, -0.25)).to_equal(true)

step("The chunks did not move: probe each one from above")
for spot in [(0.5, 1.75), (0.5, 2.75), (-0.5, 1.75)]:
    val hit = raycast_world3d(world, spot.0, spot.1, 5.0, 0.0, 0.0, -1.0, 10.0, NodeId.invalid())
    # oracle: every cube's top is at z = 0.5
    expect(hit.has_hit).to_equal(true)
    expect(near(hit.distance, 4.5)).to_equal(true)
```

</details>

#### does not collide with itself

- Overlap two chunks of one cluster by 0.2
   - Expected: world.add_cluster_body(node(1), cluster, at_rest(0.0, 0.0, 0.0)) is true
   - Expected: world.constraints.count equals `0`
   - Expected: world.constraints.count equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Overlap two chunks of one cluster by 0.2")
var world = quiet_world()
var cluster = ChunkCluster.create()
val _ = cluster.add_box_chunk(0.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_box_chunk(0.8, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_bond(0, 1, 5.0)
expect(world.add_cluster_body(node(1), cluster, at_rest(0.0, 0.0, 0.0))).to_equal(true)
world.detect_contacts()
expect(world.constraints.count).to_equal(0)
world.detect_contacts_bruteforce()
expect(world.constraints.count).to_equal(0)
```

</details>

#### refuses clusters that cannot be a body

- Use an empty cluster and one with a chunk that has no size
   - Expected: world.add_cluster_body(node(1), ChunkCluster.create(), at_rest(0.0, 0.0, 0.0)) is false
   - Expected: world.add_cluster_body(node(1), points, at_rest(0.0, 0.0, 0.0)) is false
   - Expected: world.body_count() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Use an empty cluster and one with a chunk that has no size")
var world = quiet_world()
expect(world.add_cluster_body(node(1), ChunkCluster.create(), at_rest(0.0, 0.0, 0.0))).to_equal(false)
var points = ChunkCluster.create()
val _ = points.add_chunk(0.0, 0.0, 0.0, 1.0)
expect(world.add_cluster_body(node(1), points, at_rest(0.0, 0.0, 0.0))).to_equal(false)
expect(world.body_count()).to_equal(0)
```

</details>

### breakage from solver impulses

#### breaks at the impulse that the contact really carries

- Drop the ball on rows with a bond strength just above and just below it
   - Expected: held.body_count() equals `2`
   - Expected: held.breaks().len() equals `0`
   - Expected: broken.body_count() equals `3`
- Read the broken row back
   - Expected: math_abs(broken.get_velocity(node(1)).y + 2.0 / 26.0) < 0.000002 is true
   - Expected: math_abs(broken.get_velocity(node(10)).y + 11.0 / 26.0) < 0.000002 is true
   - Expected: near(broken.get_velocity(node(2)).y, -11.0 / 26.0) is true
   - Expected: math_abs(broken.get_position(node(1)).x + 0.5) < 0.000002 is true
   - Expected: math_abs(broken.get_position(node(10)).x - 1.0) < 0.000002 is true
   - Expected: near(broken.get_angular_velocity(node(10)).z, -6.0 / 26.0) is true
   - Expected: broken.breaks().len() equals `1`
   - Expected: broken.breaks()[0].source.to_index() equals `1`
   - Expected: broken.breaks()[0].piece.to_index() equals `10`
   - Expected: broken.breaks()[0].chunks equals `[2]`
- The next step reports no break
   - Expected: broken.breaks().len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Drop the ball on rows with a bond strength just above and just below it")
# oracle: 1/J = 1/3 + 1 + 1^2 / Iz with Iz = 2 + 3/6 = 2.5, so
#   J = 15/26 = 0.5769
val held = ball_on_row(0.58)
expect(held.body_count()).to_equal(2)
expect(held.breaks().len()).to_equal(0)
val broken = ball_on_row(0.57)
expect(broken.body_count()).to_equal(3)

step("Read the broken row back")
# oracle: row after the hit: vy = -J/3 = -5/26, wz = -J/2.5 = -6/26
#   cubes 0 and 1 (centre x -0.5): vy = -5/26 + 3/26 = -2/26
#   cube 2 (x 1): vy = -5/26 - 6/26 = -11/26; ball: -1 + J = -11/26
# It turns by 6/26/120 = 0.0019 rad before it breaks, which shortens its level
# extent by half the square of that, 0.0000019 per metre.
expect(math_abs(broken.get_velocity(node(1)).y + 2.0 / 26.0) < 0.000002).to_equal(true)
expect(math_abs(broken.get_velocity(node(10)).y + 11.0 / 26.0) < 0.000002).to_equal(true)
expect(near(broken.get_velocity(node(2)).y, -11.0 / 26.0)).to_equal(true)
expect(math_abs(broken.get_position(node(1)).x + 0.5) < 0.000002).to_equal(true)
expect(math_abs(broken.get_position(node(10)).x - 1.0) < 0.000002).to_equal(true)
expect(near(broken.get_angular_velocity(node(10)).z, -6.0 / 26.0)).to_equal(true)
# oracle: before the hit only the ball moved: p = (0, -1, 0), Lz = 1 * -1
expect_totals(broken, [4.0, 0.0, -1.0, 0.0, 0.0, 0.0, -1.0])
expect(broken.breaks().len()).to_equal(1)
expect(broken.breaks()[0].source.to_index()).to_equal(1)
expect(broken.breaks()[0].piece.to_index()).to_equal(10)
expect(broken.breaks()[0].chunks).to_equal([2])

step("The next step reports no break")
broken.step(broken.config.fixed_timestep)
expect(broken.breaks().len()).to_equal(0)
```

</details>

#### adds up the points of one face contact

- Drop a flat 1 kg cube at 1 m/s on the middle of the row
   - Expected: world.constraints.count equals `4`
   - Expected: world.body_count() equals `if strength < 0.75: 4 else: 2`
   - Expected: near(totals(world)[2], -1.0) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Drop a flat 1 kg cube at 1 m/s on the middle of the row")
# oracle: 1/J = 1/3 + 1, J = 0.75; one of four points carries only 0.19
for strength in [0.7, 0.8]:
    var world = quiet_world()
    val _ = world.add_cluster_body(node(1), row(3, strength), at_rest(0.0, 0.0, 0.0))
    val _ = world.add_dynamic_body(node(2), 0.0, 1.001, 0.0, 1.0)
    val _ = world.add_box_collider(node(2), 0.4, 0.5, 0.4)
    world.bodies.vel_y[1] = -1.0
    undamp(world)
    world.step(world.config.fixed_timestep)
    world.step(world.config.fixed_timestep)
    expect(world.constraints.count).to_equal(4)
    expect(world.body_count()).to_equal(if strength < 0.75: 4 else: 2)
    # oracle: total momentum of the falling cube, 1 kg at -1 m/s
    expect(near(totals(world)[2], -1.0)).to_equal(true)
```

</details>

#### does not break under its own weight

- Rest a row on the floor for a quarter of a second
   - Expected: world.body_count() equals `2`
   - Expected: math_abs(p.x - 1.0) < 0.001 is true
   - Expected: p.y > 0.989 is true
   - Expected: p.y <= 1.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Rest a row on the floor for a quarter of a second")
var world = PhysicsWorld3D.create(default_physics_config_3d())
world.set_breakage_pool([node(10), node(11)], 2)
val _ = world.add_static_body(node(5), 0.0, 0.0, 0.0)
val _ = world.add_box_collider(node(5), 5.0, 0.5, 5.0)
# oracle: the floor gives 3 * 9.81 / 120 = 0.25 N s per step to the row
val _ = world.add_cluster_body(node(1), row(3, 0.5), at_rest(1.0, 1.0, 1.0))
var i = 0
while i < 30:
    world.step(world.config.fixed_timestep)
    i = i + 1
expect(world.body_count()).to_equal(2)
val p = world.get_position(node(1))
expect(math_abs(p.x - 1.0) < 0.001).to_equal(true)
expect(p.y > 0.989).to_equal(true)
expect(p.y <= 1.0).to_equal(true)
```

</details>

### breakage limits

#### releases waiting pieces step by step within the cap

- Break every bond of a row of four with one new body per step
   - Expected: world.body_count() equals `bodies`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Break every bond of a row of four with one new body per step")
var world = quiet_world()
world.set_breakage_pool([node(10), node(11), node(12), node(13)], 1)
val _ = world.add_cluster_body(node(1), row(4, 5.0), at_rest(0.0, 0.0, 0.0))
undamp(world)
world.bodies.vel_y[0] = 2.0
world.bodies.ang_vel_z[0] = 1.0
# oracle: centres x -1.5, -0.5, 0.5, 1.5: Lz = 2 * (2.25 + 0.25) + 4/6 = 17/3
val expected: [f64] = [4.0, 0.0, 8.0, 0.0, 0.0, 0.0, 17.0 / 3.0]
world.collider_impulse[1] = 9.0
world.collider_impulse[2] = 9.0
for bodies in [2, 3, 4, 4]:
    world.break_clusters()
    expect(world.body_count()).to_equal(bodies)
    expect_totals(world, expected)
```

</details>

#### keeps the rest in one body when no node is left

- Break a row of three with a pool of one node
   - Expected: world.body_count() equals `2`
   - Expected: near(totals(world)[0], 3.0) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Break a row of three with a pool of one node")
var world = quiet_world()
world.set_breakage_pool([node(10)], 4)
val _ = world.add_cluster_body(node(1), row(3, 5.0), at_rest(0.0, 0.0, 0.0))
world.collider_impulse[1] = 9.0
world.break_clusters()
world.break_clusters()
expect(world.body_count()).to_equal(2)
expect(near(totals(world)[0], 3.0)).to_equal(true)
```

</details>

#### lets a released piece break again

- Split a row of four in the middle, then hit the released half
   - Expected: world.body_count() equals `2`
   - Expected: world.breaks()[0].chunks equals `[2, 3]`
   - Expected: world.body_count() equals `3`
   - Expected: last.source.to_index() equals `10`
   - Expected: last.piece.to_index() equals `11`
   - Expected: last.chunks equals `[3]`
   - Expected: near(world.get_position(node(11)).x, 1.5) is true
   - Expected: near(world.get_position(node(10)).x, 0.5) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Split a row of four in the middle, then hit the released half")
var world = quiet_world()
var cluster = row(2, 50.0)
val _ = cluster.add_box_chunk(2.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_box_chunk(3.0, 0.0, 0.0, 0.5, 0.5, 0.5, 1.0)
val _ = cluster.add_bond(1, 2, 5.0)
val _ = cluster.add_bond(2, 3, 50.0)
val _ = world.add_cluster_body(node(1), cluster, at_rest(0.0, 0.0, 0.0))
world.collider_impulse[2] = 9.0
world.break_clusters()
expect(world.body_count()).to_equal(2)
expect(world.breaks()[0].chunks).to_equal([2, 3])
world.collider_impulse[2] = 60.0
world.break_clusters()
# oracle: chunk 3 leaves node 10 for node 11 at x = 1.5
expect(world.body_count()).to_equal(3)
val last = world.breaks()[world.breaks().len() - 1]
expect(last.source.to_index()).to_equal(10)
expect(last.piece.to_index()).to_equal(11)
expect(last.chunks).to_equal([3])
expect(near(world.get_position(node(11)).x, 1.5)).to_equal(true)
expect(near(world.get_position(node(10)).x, 0.5)).to_equal(true)
```

</details>

#### repeats a break exactly

- Run the same impact twice and compare the raw state
   - Expected: logs[0] equals `logs[1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("Run the same impact twice and compare the raw state")
var logs: [text] = []
for _run in [1, 2]:
    var world = ball_on_row(0.3)
    world.step(world.config.fixed_timestep * 3.0)
    var log = ""
    var b = 0
    while b < world.body_count():
        log = "{log}{world.bodies.node_ids[b].to_index()}:{world.bodies.pos_x[b]},{world.bodies.pos_y[b]},{world.bodies.vel_y[b]},{world.bodies.ang_vel_z[b]};"
        b = b + 1
    logs.push(log)
expect(logs[0]).to_equal(logs[1])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 10 |
| Active scenarios | 10 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
