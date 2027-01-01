# physics3d_performance_manual_spec

> How to size a `PhysicsWorld3D` scene for a time budget.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# physics3d_performance_manual_spec

How to size a `PhysicsWorld3D` scene for a time budget.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/physics3d_performance_manual_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to size a `PhysicsWorld3D` scene for a time budget.

Written for people who decide how
many bodies a level or a tool may hold. The pages show which counts drive the cost, how to
read them from a running world, and that the fast paths give the results of the plain ones.

## Operator workflow

1. Build the scene and let it settle.
2. Read `world.constraints.count`, the contact points. They cost the most: a flat box on
   another one has four, a ball has one.
3. Multiply by the cost per point on your machine. Measure that in a native build
   (`simple compile --release`); an interpreted run says nothing about it.
4. Over budget? In this order: use balls where boxes are not needed, use one collider in
   place of several, lower `velocity_iterations` (default 6) or `sub_steps` (default 2)
   and check that stacks still stand.

One measurement to start from: a native `--release` build on a shared 2.6 GHz ARM machine
took 4 to 6 microseconds per contact point and step on one thread: 15 to 24 ms for 1,024
boxes at rest with 4,096 points, in three runs. A frame at 60 Hz has two steps.

## Compatibility and limitations

With `config.sleep_enabled = true`, bodies that touch and rest for half a second fall asleep
and then cost next to nothing; `world.constraints` no longer lists their contacts. One moving body keeps awake all that it
touches, directly or through others. Unsupported: one world runs on one thread. Joints cost far more than contacts:
about 1 millisecond per joint and step in the same measurement. Native builds do not
free everything yet: a pile of 257 boxes at rest grew by about 16 kB per step.

## Verification guidance and troubleshooting

The checks here count work instead of taking times, so that they hold on a busy machine.
The one timing compares two paths within the same process. If `broadphase_candidate_count`
is far above the pairs that touch, look for colliders that are much too large.

## Scenarios

### Sizing a 3D physics scene

#### counts the contact points that a scene has to solve

- Stack 3 x 3 columns of three boxes and step until they have settled on each other
- Read the pairs that were tested and the contact points
   - Expected: world.broadphase_candidate_count() equals `27)  # oracle: one pair below each box`
   - Expected: world.constraints.count equals `108)  # oracle: 27 pairs with 4 points`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-001
step("Stack 3 x 3 columns of three boxes and step until they have settled on each other")
val world = columns(3, 3)
run_ticks(world, 10)
step("Read the pairs that were tested and the contact points")
# oracle: 27 boxes, each on the floor or on another box, with four corners each
expect(world.broadphase_candidate_count()).to_equal(27)  # oracle: one pair below each box
expect(world.constraints.count).to_equal(108)  # oracle: 27 pairs with 4 points
```

</details>

#### compares about as many bounds per body in a large scene as in a small one

- Step a field of 49 boxes and one of 196
- Four times the bodies need less than five times the comparisons
   - Expected: few > 0 is true
   - Expected: many < 5 * few is true
- The sweep cut both fields into lanes, which is what keeps it so
   - Expected: small.broadphase.lane_count > 1 is true
   - Expected: large.broadphase.lane_count > small.broadphase.lane_count is true
- That is under a tenth of all pairs
   - Expected: many * 10 < 197 * 196 / 2 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-002
step("Step a field of 49 boxes and one of 196")
val small = columns(7, 1)
val large = columns(14, 1)
run_ticks(small, 1)
run_ticks(large, 1)
step("Four times the bodies need less than five times the comparisons")
val few = small.broadphase.compared_count
val many = large.broadphase.compared_count
# Testing every pair would need 16 times as many, a sweep along one axis 8 times.
expect(few > 0).to_equal(true)
expect(many < 5 * few).to_equal(true)
step("The sweep cut both fields into lanes, which is what keeps it so")
expect(small.broadphase.lane_count > 1).to_equal(true)
expect(large.broadphase.lane_count > small.broadphase.lane_count).to_equal(true)
step("That is under a tenth of all pairs")
expect(many * 10 < 197 * 196 / 2).to_equal(true)
```

</details>

#### finds the contacts that testing every pair finds, while bodies tumble

- Drop 27 balls and boxes
- Compare both ways every tenth of a second
- Every list is the same, number for number
   - Expected: different equals `0)  # oracle: the plain double loop is the reference`
   - Expected: seen > 50 is true
- The same holds for a wide field that is cut into lanes
   - Expected: field.broadphase.lane_count > 1 is true
   - Expected: contact_list(field) == fast_field is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-003
step("Drop 27 balls and boxes")
val world = tumbling_block(3)
step("Compare both ways every tenth of a second")
var different = 0
var seen = 0
for _round in 0..5:
    run_ticks(world, 12)
    world.detect_contacts()
    val fast = contact_list(world)
    seen = seen + world.constraints.count
    world.detect_contacts_bruteforce()
    if contact_list(world) != fast: different = different + 1
step("Every list is the same, number for number")
expect(different).to_equal(0)  # oracle: the plain double loop is the reference
expect(seen > 50).to_equal(true)
step("The same holds for a wide field that is cut into lanes")
val field = columns(7, 1)
run_ticks(field, 1)
field.detect_contacts()
expect(field.broadphase.lane_count > 1).to_equal(true)
val fast_field = contact_list(field)
field.detect_contacts_bruteforce()
expect(contact_list(field) == fast_field).to_equal(true)
```

</details>

#### detects contacts several times faster than testing every pair

- Settle a field of 196 boxes
- Time both ways in turn, three times each, and keep the best
- The ratio is at least three
   - Expected: plain > 3 * fast is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-004
step("Settle a field of 196 boxes")
val world = columns(14, 1)
run_ticks(world, 2)
step("Time both ways in turn, three times each, and keep the best")
var fast = 1000000000
var plain = 1000000000
for _round in 0..3:
    val start = time_now_micros()
    world.detect_contacts()
    val middle = time_now_micros()
    world.detect_contacts_bruteforce()
    val finish = time_now_micros()
    if middle - start < fast: fast = middle - start
    if finish - middle < plain: plain = finish - middle
print "every pair / sweep: {plain / fast}"
step("The ratio is at least three")
expect(plain > 3 * fast).to_equal(true)
```

</details>

#### reuses its lists once a scene has settled

- Settle four columns of two boxes
- Step for another quarter of a second
- The lists have the size they had
   - Expected: world.constraints.count equals `32)  # oracle: 8 pairs with 4 points`
   - Expected: world.constraints.point_x.len() equals `points`
   - Expected: world.broadphase.pair_low.len() equals `pairs`
   - Expected: world.solver.rows.len() equals `rows`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-005
step("Settle four columns of two boxes")
val world = columns(2, 2)
run_ticks(world, 20)
val points = world.constraints.point_x.len()
val pairs = world.broadphase.pair_low.len()
val rows = world.solver.rows.len()
step("Step for another quarter of a second")
run_ticks(world, 30)
step("The lists have the size they had")
expect(world.constraints.count).to_equal(32)  # oracle: 8 pairs with 4 points
expect(world.constraints.point_x.len()).to_equal(points)
expect(world.broadphase.pair_low.len()).to_equal(pairs)
expect(world.solver.rows.len()).to_equal(rows)
```

</details>

#### repeats a run exactly

- Drop the same 27 bodies in two worlds for half a second
- All positions and rotations agree in every digit
   - Expected: placement(first) == placement(second) is true
- and nothing fell through the floor
   - Expected: lowest > 0.43 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-006
step("Drop the same 27 bodies in two worlds for half a second")
val first = tumbling_block(3)
val second = tumbling_block(3)
run_ticks(first, 60)
run_ticks(second, 60)
step("All positions and rotations agree in every digit")
expect(placement(first) == placement(second)).to_equal(true)
step("and nothing fell through the floor")
var lowest = 100.0
for i in 1..first.bodies.body_count:
    if first.bodies.pos_y[i] < lowest: lowest = first.bodies.pos_y[i]
# A box lying on its side has its centre 0.45 m above the floor.
expect(lowest > 0.43).to_equal(true)
```

</details>

#### drops contacts at once when a body is taken away, the boundary of a scene that shrinks

- Rest two boxes side by side
   - Expected: world.constraints.count equals `16)  # oracle: 4 boxes with 4 points`
- Put one of them far above the scene
   - Expected: world.constraints.count equals `12)  # oracle: 3 boxes with 4 points`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-PERF-007
step("Rest two boxes side by side")
val world = columns(2, 1)
run_ticks(world, 5)
expect(world.constraints.count).to_equal(16)  # oracle: 4 boxes with 4 points
step("Put one of them far above the scene")
world.set_body_position(node(1), 0.0, 50.0, 0.0)
run_ticks(world, 1)
expect(world.constraints.count).to_equal(12)  # oracle: 3 boxes with 4 points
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
