# gel3d_manual_spec

> How to squeeze, drop and let go of a block of gel or rubber with `Gel3D`, and how to get its

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 13 | 13 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# gel3d_manual_spec

How to squeeze, drop and let go of a block of gel or rubber with `Gel3D`, and how to get its

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/gel3d_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to squeeze, drop and let go of a block of gel or rubber with `Gel3D`, and how to get its
numbers from a measurement.

Written for people who design pads, grips and soft parts, and for scenes in which something
soft moves. Each page is a case with a known answer.

## Operator workflow

1. Press or pull a sample slowly, with free sides, and note stretch (length / length at rest)
   and force / area at rest. `fit_gel(stretch, stress)` gives its shear modulus, how far off
   the fit is, and the range of stretches it was measured in. Stay inside that range.
2. Make the block: `gel_block3d(nx, ny, nz, hx, hy, hz, density, shear, bulk, viscosity)`.
   For gel and rubber take a bulk modulus of 20 to 100 times the shear modulus; the true value
   is higher, but makes the steps shorter and hardly changes the result when sides are free.
3. Hold or move sides: `hold_side(side, axis, speed)`, and let go with `release_side`.
4. Set `gravity`, and `has_floor`, `floor` and `friction` for a floor at a height y that does not move.
5. `advance(seconds)`, then read `place`, `side_force`, `floor_force`, `stored`, `kinetic()`.
   Forces are means over the last `advance`.

Everything is in SI units. Axes are 0, 1 and 2, and y points up.

## Compatibility and limitations

Supported: blocks of equal cells of one gel, squeezed or pulled far, with damping. Unsupported:
tearing, setting (a shape that stays), creep, gel against gel or against other bodies, and
material that gets much stiffer when pulled far, as real rubber does beyond about twice its
length. Results were checked against the material law and among cell sizes, not against a
measured part.

Glued parts need several cells across; halve the cells and compare. A pad of 8 x 8 x 4 cm
(shear modulus 5 kPa, bulk 100 kPa) glued to plates and pressed by 30%, a quarter computed:

| Cells across | Force of the quarter |
|---|---|
| 2 | 20.4 N |
| 4 | 17.9 N |
| 8 | 16.9 N |

## Verification guidance and troubleshooting

`advance` answers false and leaves places and speeds as they were when a cell would be turned inside out, a
number is not usable, or too many steps would be needed. Take smaller cells or a slower press
then. A block that trembles after a fast press needs some viscosity. So does
one that hits something about as fast as sound in it, root(bulk / density), which is 10 m/s for
100 kPa: without viscosity that takes very many steps or is refused.

Without any viscosity the energy of a block that wobbles violently wanders: by up to 8% in a
quarter of a second, and in the worst of the long runs by 45% in 6 s. Give it some viscosity
when energy matters over seconds. The floor takes up the
speed of the corners that hit it, so a block also loses height in a bounce without viscosity,
less with smaller cells. A floor does not stop a side whose height is held, and lifts a
block that starts below it at no more than 0.1 m/s.

## Scenarios

### Gel

#### gets its stiffness from a measurement

- Five pairs of a pressed sample: shear modulus 5 kPa, readings up to 2% off
   - Expected: near(fit.shear, 5000.0, 0.01) is true
- It holds from 0.6 to 0.95 of the length at rest
   - Expected: fit.low equals `0.6`
   - Expected: fit.high equals `0.95`
- No fit from one pair, nor from a sample that pushes back when pulled
   - Expected: fit_gel([0.9], [-1.0]).is_none() is true
   - Expected: fit_gel([1.1, 1.2], [-1.0, -2.0]).is_none() is true
   - Expected: fit_gel([1.0, 1.0], [0.0, 0.0]).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Five pairs of a pressed sample: shear modulus 5 kPa, readings up to 2% off")
val stretch = [0.95, 0.9, 0.8, 0.7, 0.6]
val stress = [-800.0, -1650.0, -3850.0, -6660.0, -10950.0]
val fit = fit_gel(stretch, stress).unwrap()
expect(near(fit.shear, 5000.0, 0.01)).to_equal(true)
expect(fit.misfit).to_be_less_than(0.02)
step("It holds from 0.6 to 0.95 of the length at rest")
expect(fit.low).to_equal(0.6)
expect(fit.high).to_equal(0.95)
step("No fit from one pair, nor from a sample that pushes back when pulled")
expect(fit_gel([0.9], [-1.0]).is_none()).to_equal(true)
expect(fit_gel([1.1, 1.2], [-1.0, -2.0]).is_none()).to_equal(true)
expect(fit_gel([1.0, 1.0], [0.0, 0.0]).is_none()).to_equal(true)
```

</details>

#### pushes back as its material law says, along every axis

- A cube of 1 cm brought to {stretch} of its length along axis {axis}, then left to rest
   - Expected: gel.advance(0.01) is true
   - Expected: gel.advance(0.05) is true
   - Expected: gel.advance(0.002) is true
   - Expected: near(gel.side_force(2 * axis + 1, axis), 0.0001 * slow_stress(stretch), 1.0e-4) is true
   - Expected: near(gel.side_force(2 * axis, axis), -0.0001 * slow_stress(stretch), 1.0e-4) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for (axis, stretch) in [(0, 0.5), (1, 0.5), (1, 1.5), (2, 0.7)]:
    step("A cube of 1 cm brought to {stretch} of its length along axis {axis}, then left to rest")
    val gel = sample(20.0)
    gel.hold_side(2 * axis + 1, axis, (stretch - 1.0) * 0.01 / 0.01)
    expect(gel.advance(0.01)).to_equal(true)
    gel.hold_side(2 * axis + 1, axis, 0.0)
    expect(gel.advance(0.05)).to_equal(true)
    expect(gel.advance(0.002)).to_equal(true)
    expect(near(gel.side_force(2 * axis + 1, axis), 0.0001 * slow_stress(stretch), 1.0e-4)).to_equal(true)
    expect(near(gel.side_force(2 * axis, axis), -0.0001 * slow_stress(stretch), 1.0e-4)).to_equal(true)
```

</details>

#### takes more force to press than it gives back

- Pressed to 0.7 in 0.1 s and let back as fast, with a viscosity of 40 Pa s
   - Expected: gel.advance(0.1 / 6.0) is true
- The work it keeps is 3 * viscosity * (speed of pressing / length)^2 over time
   - Expected: near(work, lost, 0.05) is true
- Afterwards it is as before: the loss is heat and no lasting change
   - Expected: gel.advance(0.1) is true
   - Expected: near(gel.place[3 * gel.corner(0, 1, 0) + 1], 0.01, 0.0001) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Pressed to 0.7 in 0.1 s and let back as fast, with a viscosity of 40 Pa s")
val gel = sample(40.0)
var work = 0.0
var lost = 0.0
for way in [-1.0, 1.0]:
    gel.hold_side(GEL_Y_HIGH, 1, way * 0.03)
    for n in 0..6:
        expect(gel.advance(0.1 / 6.0)).to_equal(true)
        work = work + gel.side_force(GEL_Y_HIGH, 1) * way * 0.0005
        val stretch = if way < 0.0: 0.975 - 0.05 * n.to_f64() else: 0.725 + 0.05 * n.to_f64()
        lost = lost + 0.1 / 6.0 * 3.0 * 40.0 * 9.0 / (stretch * stretch) * 1.0e-6
step("The work it keeps is 3 * viscosity * (speed of pressing / length)^2 over time")
expect(near(work, lost, 0.05)).to_equal(true)
step("Afterwards it is as before: the loss is heat and no lasting change")
gel.release_side(GEL_Y_HIGH, 1)
expect(gel.advance(0.1)).to_equal(true)
expect(near(gel.place[3 * gel.corner(0, 1, 0) + 1], 0.01, 0.0001)).to_equal(true)
```

</details>

#### swings back after it is let go, less every time

- A column of 10 cm, pressed together by 2% and let go: 9.65 swings per second
   - Expected: gel.advance(0.004) is true
- Period 0.104 s; after one period the viscosity has left 46% of the swing
   - Expected: near(2.0 * (crossings[2] - crossings[1]), 0.1045, 0.02) is true
   - Expected: near(most, 0.002 * 0.46, 0.05) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A column of 10 cm, pressed together by 2% and let go: 9.65 swings per second")
val gel = gel_block3d(1, 4, 1, 0.02, 0.025, 0.02, 1000.0, 5000.0, 100000.0, 20.0).unwrap()
for axis in 0..3: gel.hold_side(2 * axis, axis, 0.0)
for c in 0..gel.held.len() / 3:
    # the shape of the slowest swing
    val up = 3 * c + 1
    gel.place[up] = gel.place[up] - 0.002 * math_sin(1.5707963267948966 * gel.place[up] / 0.1)
    for a in [0, 2]: gel.place[3 * c + a] = gel.place[3 * c + a] * 1.005
val top = 3 * gel.corner(0, 4, 0) + 1
var last = gel.place[top] - 0.1
var crossings: [f64] = []
var most = 0.0
for n in 1..36:
    expect(gel.advance(0.004)).to_equal(true)
    val now = gel.place[top] - 0.1
    if last * now < 0.0: crossings.push(0.004 * (n.to_f64() - now / (now - last)))
    if crossings.len() == 2 and 0.0 - now > most: most = 0.0 - now
    last = now
step("Period 0.104 s; after one period the viscosity has left 46% of the swing")
expect(near(2.0 * (crossings[2] - crossings[1]), 0.1045, 0.02)).to_equal(true)
expect(near(most, 0.002 * 0.46, 0.05)).to_equal(true)
```

</details>

#### falls, bounces and comes to rest on the floor

- A cube of 2 cm falls 11 mm, viscosity {viscosity}
   - Expected: gel.advance(0.04) is true
   - Expected: near(gel.middle(1), 0.01 - 0.5 * 9.81 * 0.0016, 1.0e-6) is true
   - Expected: gel.floor_force(1) equals `0.0`
   - Expected: gel.advance(0.008) is true
   - Expected: gel.advance(0.05) is true
- At rest the floor carries its weight, 78 mN
   - Expected: gel.advance(0.05) is true
   - Expected: near(gel.floor_force(1), 0.008 * 9.81, 0.02) is true
- It bounces to less than half of its 11 mm, and lower with viscosity


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var heights: [f64] = []
for viscosity in [0.0, 10.0]:
    step("A cube of 2 cm falls 11 mm, viscosity {viscosity}")
    val gel = gel_block3d(1, 2, 1, 0.02, 0.01, 0.02, 1000.0, 5000.0, 50000.0, viscosity).unwrap()
    gel.gravity[1] = -9.81
    gel.has_floor = true
    gel.floor = -0.011
    expect(gel.advance(0.04)).to_equal(true)
    expect(near(gel.middle(1), 0.01 - 0.5 * 9.81 * 0.0016, 1.0e-6)).to_equal(true)
    expect(gel.floor_force(1)).to_equal(0.0)
    var top = -1.0
    for n in 0..11:
        expect(gel.advance(0.008)).to_equal(true)
        if n > 3 and gel.middle(1) > top: top = gel.middle(1)
    heights.push(top + 0.001)
    if viscosity > 0.0:
        expect(gel.advance(0.05)).to_equal(true)
        step("At rest the floor carries its weight, 78 mN")
        expect(gel.advance(0.05)).to_equal(true)
        expect(near(gel.floor_force(1), 0.008 * 9.81, 0.02)).to_equal(true)
step("It bounces to less than half of its 11 mm, and lower with viscosity")
expect(heights[0]).to_be_greater_than(0.001)
expect(heights[0]).to_be_less_than(0.0055)
expect(heights[1]).to_be_less_than(0.9 * heights[0])
```

</details>

#### sticks or slides on the floor

- Friction 0.5 on a level floor, pulled at a slant by {pull} m/s2
   - Expected: gel.advance(0.03) is true
   - Expected: gel.advance(0.03) is true
   - Expected: gel.advance(0.03) is true
   - Expected: near(gel.floor_force(2), -0.8 * 0.004 * pull, 0.02) is true
   - Expected: near(gained, 0.8 * 3.0, 0.02) is true
   - Expected: near(gel.floor_force(2), -0.8 * 0.5 * 0.04, 0.02) is true
- Dragged at a fixed speed: the floor holds back with half its weight, 20 mN
   - Expected: slab.advance(0.03) is true
   - Expected: slab.advance(0.03) is true
   - Expected: near(slab.floor_force(0), -0.02, 0.02) is true
   - Expected: near(slab.side_force(GEL_X_LOW, 0) + slab.side_force(GEL_X_HIGH, 0), 0.02, 0.02) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for pull in [3.0, 8.0]:
    step("Friction 0.5 on a level floor, pulled at a slant by {pull} m/s2")
    val gel = gel_block3d(1, 1, 1, 0.02, 0.01, 0.02, 1000.0, 20000.0, 400000.0, 20.0).unwrap()
    gel.gravity[1] = -10.0
    gel.has_floor = true
    gel.friction = 0.5
    expect(gel.advance(0.03)).to_equal(true)
    # 0.6 and 0.8 of it along x and z, as loads on the corners of 0.5 g
    for c in 0..8:
        gel.load[3 * c] = 0.6 * pull * 0.0005
        gel.load[3 * c + 2] = 0.8 * pull * 0.0005
    expect(gel.advance(0.03)).to_equal(true)
    val from = gel.speed[2]
    expect(gel.advance(0.03)).to_equal(true)
    val gained = (gel.speed[2] - from) / 0.03
    if pull < 5.0:
        expect(math_abs(gel.speed[2])).to_be_less_than(0.001)
        expect(near(gel.floor_force(2), -0.8 * 0.004 * pull, 0.02)).to_equal(true)
    else:
        expect(near(gained, 0.8 * 3.0, 0.02)).to_equal(true)
        expect(near(gel.floor_force(2), -0.8 * 0.5 * 0.04, 0.02)).to_equal(true)
step("Dragged at a fixed speed: the floor holds back with half its weight, 20 mN")
val slab = gel_block3d(1, 1, 1, 0.02, 0.01, 0.02, 1000.0, 20000.0, 400000.0, 20.0).unwrap()
slab.gravity[1] = -10.0
slab.has_floor = true
slab.friction = 0.5
for side in [GEL_X_LOW, GEL_X_HIGH]: slab.hold_side(side, 0, 0.1)
expect(slab.advance(0.03)).to_equal(true)
expect(slab.advance(0.03)).to_equal(true)
expect(near(slab.floor_force(0), -0.02, 0.02)).to_equal(true)
expect(near(slab.side_force(GEL_X_LOW, 0) + slab.side_force(GEL_X_HIGH, 0), 0.02, 0.02)).to_equal(true)
```

</details>

#### is not thrown up by a floor above its base

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val gel = gel_block3d(1, 2, 1, 0.02, 0.01, 0.02, 1000.0, 5000.0, 50000.0, 2.0).unwrap()
gel.gravity[1] = -9.81
gel.has_floor = true
gel.floor = 0.001
for _n in 0..6:
    expect(gel.advance(0.01)).to_equal(true)
    expect(gel.middle(1)).to_be_less_than(0.0125)
expect(gel.middle(1)).to_be_greater_than(0.0105)
```

</details>

#### resists every rate of strain with its viscosity

- A cell at rest whose corners move as speed = rates * place, all nine rates different
   - Expected: gel.find_forces() is true
- Stress = viscosity * (rate + rate turned over); a corner carries a quarter of each side
- Its steps get shorter for it


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A cell at rest whose corners move as speed = rates * place, all nine rates different")
val gel = gel_block3d(1, 1, 1, 0.01, 0.02, 0.03, 1000.0, 5000.0, 100000.0, 7.0).unwrap()
val rate = [0.3, -0.5, 0.7, 1.1, 0.2, -0.4, 0.6, 0.9, -0.8]
val size = [0.01, 0.02, 0.03]
for c in 0..8:
    for a in 0..3:
        gel.speed[3 * c + a] = rate[3 * a] * gel.place[3 * c] + rate[3 * a + 1] * gel.place[3 * c + 1] + rate[3 * a + 2] * gel.place[3 * c + 2]
expect(gel.find_forces()).to_equal(true)
step("Stress = viscosity * (rate + rate turned over); a corner carries a quarter of each side")
for c in 0..8:
    val out = [c % 2, c / 2 % 2, c / 4]
    for a in 0..3:
        var want = 0.0
        for b in 0..3:
            val part = 7.0 * (rate[3 * a + b] + rate[3 * b + a]) * 6.0e-6 / size[b] / 4.0
            want = if out[b] == 1: want - part else: want + part
        expect(math_abs(gel.force[3 * c + a] - want)).to_be_less_than(1.0e-9)
step("Its steps get shorter for it")
val slow = gel.safe_step()
gel.viscosity = 0.0
expect(slow).to_be_less_than(0.9 * gel.safe_step())
```

</details>

#### does not resist being turned, and keeps its energy

- A block turned by 1 radian that goes on turning about a tilted axis: no force inside
   - Expected: gel.find_forces() is true
- A block without viscosity, let go at 1.2 of its length: energy kept within 2%
   - Expected: free.find_forces() is true
   - Expected: near(start, 0.5 * 5000.0 * (1.44 + 2.0 / 1.2 - 3.0) * 2.0e-6, 1.0e-6) is true
   - Expected: free.advance(0.005) is true
   - Expected: near(free.stored + free.kinetic(), start, 0.02) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A block turned by 1 radian that goes on turning about a tilted axis: no force inside")
val gel = gel_block3d(2, 1, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 250000.0, 100.0).unwrap()
for c in 0..gel.held.len() / 3:
    val x = gel.place[3 * c]
    val y = gel.place[3 * c + 1]
    gel.place[3 * c] = math_cos(1.0) * x - math_sin(1.0) * y
    gel.place[3 * c + 1] = math_sin(1.0) * x + math_cos(1.0) * y
    val at = [gel.place[3 * c], gel.place[3 * c + 1], gel.place[3 * c + 2]]
    gel.speed[3 * c] = -2.0 * at[2] - 5.0 * at[1]
    gel.speed[3 * c + 1] = 5.0 * at[0] - 3.0 * at[2]
    gel.speed[3 * c + 2] = 3.0 * at[1] + 2.0 * at[0]
expect(gel.find_forces()).to_equal(true)
for d in 0..gel.force.len(): expect(math_abs(gel.force[d])).to_be_less_than(1.0e-9)
step("A block without viscosity, let go at 1.2 of its length: energy kept within 2%")
val free = gel_block3d(2, 1, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 250000.0, 0.0).unwrap()
for c in 0..free.held.len() / 3:
    free.place[3 * c] = free.place[3 * c] * 1.2
    for a in 1..3: free.place[3 * c + a] = free.place[3 * c + a] / math_sqrt(1.2)
expect(free.find_forces()).to_equal(true)
val start = free.stored
expect(near(start, 0.5 * 5000.0 * (1.44 + 2.0 / 1.2 - 3.0) * 2.0e-6, 1.0e-6)).to_equal(true)
for _n in 0..4:
    expect(free.advance(0.005)).to_equal(true)
    expect(near(free.stored + free.kinetic(), start, 0.02)).to_equal(true)
```

</details>

#### is hard to squeeze when it cannot give way

- Shut in on all sides and pressed by 2%: nearly the bulk modulus
   - Expected: gel.advance(0.01) is true
   - Expected: gel.advance(0.01) is true
   - Expected: near(gel.side_force(GEL_Y_HIGH, 1), 0.0001 * want, 1.0e-4) is true
- The walls take the sideways push
   - Expected: near(gel.side_force(GEL_X_HIGH, 0), 0.0001 * 0.98 * wall, 1.0e-4) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Shut in on all sides and pressed by 2%: nearly the bulk modulus")
val gel = sample(20.0)
gel.hold_side(GEL_X_HIGH, 0, 0.0)
gel.hold_side(GEL_Z_HIGH, 2, 0.0)
gel.hold_side(GEL_Y_HIGH, 1, -0.02)
expect(gel.advance(0.01)).to_equal(true)
gel.hold_side(GEL_Y_HIGH, 1, 0.0)
expect(gel.advance(0.01)).to_equal(true)
val even = 5000.0 * math_pow(0.98, -5.0 / 3.0) / 3.0
val want = 2.0 * even * (0.98 * 0.98 - 1.0) - 100000.0 * 0.02
expect(near(gel.side_force(GEL_Y_HIGH, 1), 0.0001 * want, 1.0e-4)).to_equal(true)
step("The walls take the sideways push")
val wall = even * (1.0 - 0.98 * 0.98) - 100000.0 * 0.02
expect(near(gel.side_force(GEL_X_HIGH, 0), 0.0001 * 0.98 * wall, 1.0e-4)).to_equal(true)
```

</details>

#### gains no energy when it wobbles without viscosity

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val gel = gel_block3d(2, 2, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 100000.0, 0.0).unwrap()
for c in 0..gel.held.len() / 3:
    gel.place[3 * c] = 1.2 * gel.place[3 * c] + 0.1 * gel.place[3 * c + 1]
    for a in 1..3: gel.place[3 * c + a] = 0.9 * gel.place[3 * c + a]
expect(gel.find_forces()).to_equal(true)
val start = gel.stored
expect(gel.advance(0.05)).to_equal(true)
expect(near(gel.stored + gel.kinetic(), start, 0.05)).to_equal(true)
```

</details>

#### stays steady when squeezed to a third

- Two cells without viscosity, pressed slowly: both keep the same height
   - Expected: gel.advance(0.0667) is true
   - Expected: near(gel.place[3 * gel.corner(0, 1, 0) + 1], 0.00333, 0.05) is true
- Pressure acts on surfaces three times as large, so its steps are three times shorter
   - Expected: rest.find_forces() is true
- Shut in and pressed to 0.3 a soft gel gets stiffer, and a viscous one more viscous
   - Expected: cell.find_forces() is true
   - Expected: cell.find_forces() is true
- Once it is calm the steps get longer again
   - Expected: rest.advance(4.0 * rest.safe_step()) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Two cells without viscosity, pressed slowly: both keep the same height")
val gel = gel_block3d(1, 2, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 100000.0, 0.0).unwrap()
for axis in 0..3: gel.hold_side(2 * axis, axis, 0.0)
gel.hold_side(GEL_Y_HIGH, 1, -0.2)
expect(gel.advance(0.0667)).to_equal(true)
expect(near(gel.place[3 * gel.corner(0, 1, 0) + 1], 0.00333, 0.05)).to_equal(true)
expect(gel.kinetic()).to_be_less_than(0.0001)
step("Pressure acts on surfaces three times as large, so its steps are three times shorter")
val rest = gel_block3d(1, 2, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 100000.0, 0.0).unwrap()
expect(rest.find_forces()).to_equal(true)
expect(gel.safe_step()).to_be_less_than(0.4 * rest.safe_step())
step("Shut in and pressed to 0.3 a soft gel gets stiffer, and a viscous one more viscous")
for viscosity in [0.0, 1000.0]:
    val cell = gel_block3d(1, 1, 1, 0.01, 0.01, 0.01, 1000.0, 5000.0, 5000.0, viscosity).unwrap()
    expect(cell.find_forces()).to_equal(true)
    val before = cell.safe_step()
    for c in 0..8: cell.place[3 * c + 1] = 0.3 * cell.place[3 * c + 1]
    expect(cell.find_forces()).to_equal(true)
    expect(cell.safe_step()).to_be_less_than(0.25 * before)
step("Once it is calm the steps get longer again")
rest.pace = 0.01 * rest.safe_step()
expect(rest.advance(4.0 * rest.safe_step())).to_equal(true)
expect(rest.steps).to_be_less_than(150)
```

</details>

#### refuses what it cannot do and then stays as it was

- Pressed through itself
   - Expected: gel.advance(0.02) is false
   - Expected: gel.place[3 * gel.corner(0, 1, 0) + 1] equals `0.01`
   - Expected: gel.side_force(GEL_Y_HIGH, 1) equals `0.0`
- Too long, and numbers that are none or make no sense
   - Expected: gel.advance(1.0e9) is false
   - Expected: gel.advance(0.001) is false
   - Expected: gel.advance(0.001) is false
   - Expected: gel.advance(0.001) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(gel_block3d(0, 1, 1, 0.1, 0.1, 0.1, 1000.0, 5000.0, 250000.0, 0.0).is_none()).to_equal(true)
expect(gel_block3d(1, 1, 1, 0.1, 0.1, 0.1, 1000.0, 5000.0, 1000.0, 0.0).is_none()).to_equal(true)
expect(gel_block3d(1, 1, 1, 0.1, 0.1, 0.1, 1000.0, 5000.0, 250000.0, -1.0).is_none()).to_equal(true)
expect(gel_block3d(1, 1, 1, 0.1, 0.1, 0.0 / 0.0, 1000.0, 5000.0, 250000.0, 0.0).is_none()).to_equal(true)
val gel = sample(0.0)
expect(gel.hold_side(6, 0, 0.0) or gel.hold_side(0, 3, 0.0) or gel.release_side(-1, 0)).to_equal(false)
expect(gel.advance(0.0) or gel.advance(-1.0) or gel.advance(0.0 / 0.0)).to_equal(false)
step("Pressed through itself")
gel.hold_side(GEL_Y_HIGH, 1, -1.0)
expect(gel.advance(0.02)).to_equal(false)
expect(gel.place[3 * gel.corner(0, 1, 0) + 1]).to_equal(0.01)
expect(gel.side_force(GEL_Y_HIGH, 1)).to_equal(0.0)
expect(gel.stored).to_be_less_than(1.0e-12)
for d in 0..gel.speed.len(): expect(gel.speed[d]).to_equal(if gel.held[d] and gel.place[d] > 0.0 and d % 3 == 1: -1.0 else: 0.0)
step("Too long, and numbers that are none or make no sense")
gel.hold_side(GEL_Y_HIGH, 1, 0.0)
expect(gel.advance(1.0e9)).to_equal(false)
gel.has_floor = true
gel.friction = -1.0
expect(gel.advance(0.001)).to_equal(false)
gel.friction = 0.0
gel.floor = 0.0 / 0.0
expect(gel.advance(0.001)).to_equal(false)
gel.has_floor = false
gel.load[0] = 0.0 / 0.0
expect(gel.advance(0.001)).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 13 |
| Active scenarios | 13 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
