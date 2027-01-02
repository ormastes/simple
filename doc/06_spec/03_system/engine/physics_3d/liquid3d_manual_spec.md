# liquid3d_manual_spec

> How to let water slosh, pour and push with `Liquid3D`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# liquid3d_manual_spec

How to let water slosh, pour and push with `Liquid3D`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/liquid3d_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to let water slosh, pour and push with `Liquid3D`.

Written for people who design tanks, paddles and gates. Each page is a case with a known
answer, so it also shows how far the result can be trusted.

## Operator workflow

1. Make a liquid: `Liquid3D.create(spacing, density, top_speed, flat)`. `spacing` is the
   size of a particle; use ten or more across the depth. `top_speed` is the fastest flow
   you expect, about sqrt(2 g H) for a column of height H. A flat liquid lives in the x-y
   plane and is one metre thick.
2. Add the walls, `add_tank(low, high)` or `add_wall(low, high)`, and the liquid,
   `fill(low, high)`. Walls need at least three spacings of thickness. Use whole numbers of `spacing`; other sizes are rounded.
3. Call `advance(seconds)`. It takes as many steps as it needs.
4. Move a wall with `move_wall(body, vx, vy, vz)` between two calls.
5. Before the first `advance` you may set `viscosity` in m2/s (water 1e-6) and
   `shock_damping`, which calms splashes (0.02). Set `gravity` before `fill`, which gives
   the liquid the pressure of its depth.
6. Read `force_on(body)`, `pressure_at(x, y, z)`, `surface_at(x, z)` and `energy()`.

Everything is in SI units and gravity pulls along -y. Forces jitter; average them over a
few hundredths of a second. Repeat with half the spacing; if the result still moves,
refine further.

## How far to trust it

Measured with particles of 1 cm (paddle: 1.2 cm) in water 0.2 to 0.24 m deep:

| Case | Result | Theory |
|---|---|---|
| Weight on a tank at rest | within 0.1% | |
| Pressure near the floor at rest | 1.5% high | |
| Sloshing period | 0.831 s | 0.841 s |
| Height that a slosh loses per period | 8% | nearly none |
| Wave height over stroke of a paddle | 1.03 | 1.13 |

Coarse particles lose more. A splash takes energy out, as it does in water, but how much is
not checked against measurements.

The collapse of a water column is compared with measurements on its own page,
`liquid3d_dam_break_manual_spec`: within 5% over the first five widths for a tall column, and
the front of a low one runs up to 14% too fast far out.

## Compatibility and limitations

Unsupported: surface tension, air, heat, friction along walls, slanted or curved walls,
and bodies that float. A wall body moves but does not turn. `PhysicsWorld3D` and the liquid do not
exchange anything by themselves.

## Verification guidance and troubleshooting

`advance` answers false when the liquid is lost: a position is no longer finite, the
particles have spread too far, or the liquid is squeezed together. Give a higher
`top_speed` then. `create` answers None, `fill` 0, `add_wall` and `add_tank` -1 and
`move_wall` false when they cannot use what they are given. Water that splashes over
the walls of a tank keeps falling; make the walls higher.

## Scenarios

### Liquid in a tank

#### rests with its weight on the floor and the pressure of its depth

- Fill a tank 0.2 m wide with 0.3 m of water
   - Expected: water.fill([0.0, 0.0, 0.0], [0.2, 0.3, 0.0]) equals `24`
- After 0.3 s, average the force on the tank over 0.1 s
   - Expected: water.advance(0.3) is true
   - Expected: water.advance(0.005) is true
- The floor carries 589 N per metre of thickness, the sides balance
- 0.2 m down the pressure is 1962 Pa, and the surface has stayed at 0.3 m
   - Expected: water.pressure_at(0.1, 0.42, 0.0) equals `0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Fill a tank 0.2 m wide with 0.3 m of water")
val water = Liquid3D.create(0.05, 1000.0, 2.4, true).unwrap()
val tank = water.add_tank([0.0, 0.0, 0.0], [0.2, 0.35, 0.0])
expect(water.fill([0.0, 0.0, 0.0], [0.2, 0.3, 0.0])).to_equal(24)
step("After 0.3 s, average the force on the tank over 0.1 s")
expect(water.advance(0.3)).to_equal(true)
var down = 0.0
var aside = 0.0
for _i in 0..20:
    expect(water.advance(0.005)).to_equal(true)
    down = down - water.force_on(tank)[1] / 20.0
    aside = aside + water.force_on(tank)[0] / 20.0
step("The floor carries 589 N per metre of thickness, the sides balance")
expect(math_abs(down - 588.6)).to_be_less_than(0.02 * 588.6)
expect(math_abs(aside)).to_be_less_than(1.0)
step("0.2 m down the pressure is 1962 Pa, and the surface has stayed at 0.3 m")
expect(math_abs(water.pressure_at(0.1, 0.1, 0.0) - 1962.0)).to_be_less_than(0.06 * 1962.0)
expect(math_abs((water.surface_at(0.1, 0.0) ?? 0.0) - 0.3)).to_be_less_than(0.02)
expect(water.pressure_at(0.1, 0.42, 0.0)).to_equal(0.0)
```

</details>

#### falls when a column is set free and never gains energy

- A column 0.2 m wide and 0.4 m high stands in a long tank
- Its energy only falls, by less than a sixth until the front is far out
   - Expected: water.advance(0.05) is true
- After 0.3 s the front has run 0.3 to 0.7 m and no particle has left the tank
   - Expected: water.pos_y[i] > 0.0 and water.pos_x[i] > 0.0 is true
- The list of close pairs is complete: a search through all particles finds as many
   - Expected: listed equals `found`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A column 0.2 m wide and 0.4 m high stands in a long tank")
val water = Liquid3D.create(0.05, 1000.0, 2.8, true).unwrap()
val _ = water.add_tank([0.0, 0.0, 0.0], [0.95, 0.45, 0.0])
val _ = water.fill([0.0, 0.0, 0.0], [0.2, 0.4, 0.0])
val start = water.energy()
var last = start[0] + start[1]
step("Its energy only falls, by less than a sixth until the front is far out")
for _i in 0..6:
    expect(water.advance(0.05)).to_equal(true)
    val now = water.energy()
    expect(now[0] + now[1]).to_be_less_than(1.001 * last)
    last = now[0] + now[1]
expect(last).to_be_greater_than(0.84 * (start[0] + start[1]))
step("After 0.3 s the front has run 0.3 to 0.7 m and no particle has left the tank")
var front = 0.0
for i in 0..water.count:
    if water.body[i] < 0:
        if water.pos_x[i] > front: front = water.pos_x[i]
        expect(water.pos_y[i] > 0.0 and water.pos_x[i] > 0.0).to_equal(true)
expect(front).to_be_greater_than(0.5)
expect(front).to_be_less_than(0.9)
step("The list of close pairs is complete: a search through all particles finds as many")
var listed = 0
for k in 0..water.pairs:
    if water.pair_w[k] > 0.0: listed = listed + 1
var found = 0
for a in 0..water.count:
    if water.body[a] < 0:
        for b in 0..water.count:
            if a != b and (water.body[b] >= 0 or b > a):
                val x = water.pos_x[a] - water.pos_x[b]
                val y = water.pos_y[a] - water.pos_y[b]
                if x * x + y * y < 0.18 * 0.18: found = found + 1
expect(listed).to_equal(found)
```

</details>

#### behaves the same in a tank a thousand times smaller

- Lengths shrink by 1000, times and speeds by the root of that
   - Expected: water.advance(0.15 * pace) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lengths shrink by 1000, times and speeds by the root of that")
var fronts: [f64] = []
for size in [1.0, 0.001]:
    val pace = math_sqrt(size)
    val water = Liquid3D.create(0.05 * size, 1000.0, 2.8 * pace, true).unwrap()
    val _ = water.add_tank([0.0, 0.0, 0.0], [0.25 * size, 0.3 * size, 0.0])
    val _ = water.fill([0.0, 0.0, 0.0], [0.1 * size, 0.2 * size, 0.0])
    expect(water.advance(0.15 * pace)).to_equal(true)
    var middle = 0.0
    for i in 0..water.count:
        if water.body[i] < 0: middle = middle + water.pos_x[i] / size / 8.0
    fronts.push(middle)
expect(fronts[0]).to_be_greater_than(0.06)
expect(math_abs(fronts[0] - fronts[1])).to_be_less_than(0.000001)
```

</details>

#### takes up the work of a paddle

- A paddle at the left end of a tank pushes 0.05 m into the water
   - Expected: water.advance(0.15) is true
   - Expected: water.advance(0.005) is true
- The water has gained what the paddle put in, to a tenth


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A paddle at the left end of a tank pushes 0.05 m into the water")
val water = Liquid3D.create(0.05, 1000.0, 2.4, true).unwrap()
val _ = water.add_tank([-0.2, 0.0, 0.0], [0.3, 0.45, 0.0])
val paddle = water.add_wall([-0.15, 0.0, 0.0], [0.0, 0.45, 0.0])
val _ = water.fill([0.0, 0.0, 0.0], [0.3, 0.3, 0.0])
expect(water.advance(0.15)).to_equal(true)
val before = water.energy()
water.move_wall(paddle, 0.25, 0.0, 0.0)
var work = 0.0
for _i in 0..40:
    expect(water.advance(0.005)).to_equal(true)
    work = work - water.force_on(paddle)[0] * 0.25 * 0.005
water.move_wall(paddle, 0.0, 0.0, 0.0)
step("The water has gained what the paddle put in, to a tenth")
val after = water.energy()
val gained = after[0] + after[1] - before[0] - before[1]
expect(work).to_be_greater_than(15.0)
expect(math_abs(gained - work)).to_be_less_than(0.1 * work)
```

</details>

#### fills a box in all three directions

- A cube of 0.3 m in a tank 0.1 m longer
   - Expected: water.fill([0.0, 0.0, 0.0], [0.3, 0.3, 0.3]) equals `27`
   - Expected: water.advance(0.15) is true
- All of it is still in the tank, and its weight rests on the floor
   - Expected: water.advance(0.01) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A cube of 0.3 m in a tank 0.1 m longer")
val water = Liquid3D.create(0.1, 1000.0, 2.4, false).unwrap()
val tank = water.add_tank([0.0, 0.0, 0.0], [0.4, 0.4, 0.3])
expect(water.fill([0.0, 0.0, 0.0], [0.3, 0.3, 0.3])).to_equal(27)
expect(water.advance(0.15)).to_equal(true)
step("All of it is still in the tank, and its weight rests on the floor")
var down = 0.0
for _i in 0..10:
    expect(water.advance(0.01)).to_equal(true)
    down = down - water.force_on(tank)[1] / 10.0
for i in 0..water.count:
    if water.body[i] < 0: expect(water.pos_y[i] > 0.0 and water.pos_z[i] > 0.0 and water.pos_z[i] < 0.3).to_equal(true)
expect(math_abs(down - 264.87)).to_be_less_than(0.15 * 264.87)
```

</details>

#### pushes each wall outwards

- Left and right, then front and back; 132 N on each by the depth
- The top layer of the floor lies 0.35 m deep and has the pressure of that depth


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val water = Liquid3D.create(0.1, 1000.0, 2.4, false).unwrap()
val _ = water.fill([0.0, 0.0, 0.0], [0.3, 0.3, 0.3])
val walls = [
    water.add_wall([-0.4, 0.0, 0.0], [0.0, 0.3, 0.3]), water.add_wall([0.3, 0.0, 0.0], [0.7, 0.3, 0.3]),
    water.add_wall([0.0, 0.0, -0.4], [0.3, 0.3, 0.0]), water.add_wall([0.0, 0.0, 0.3], [0.3, 0.3, 0.7])
]
val floor = water.count
expect(water.add_wall([0.0, -0.4, 0.0], [0.3, 0.0, 0.3])).to_equal(4)
expect(water.advance(0.0001)).to_equal(true)
step("Left and right, then front and back; 132 N on each by the depth")
val left = water.force_on(walls[0])[0]
expect(left).to_be_less_than(-50.0)
expect(math_abs(water.force_on(walls[1])[0] + left)).to_be_less_than(1.0)
expect(math_abs(water.force_on(walls[2])[2] - left)).to_be_less_than(1.0)
expect(math_abs(water.force_on(walls[3])[2] + left)).to_be_less_than(1.0)
step("The top layer of the floor lies 0.35 m deep and has the pressure of that depth")
for i in floor..water.count:
    if water.pos_y[i] > -0.06: expect(math_abs(water.pressure[i] - 3433.5)).to_be_less_than(70.0)
```

</details>

#### slows what flies straight at a wall but not what slides along it

- One drop flies at a wall at 1 m/s, without and with 1 m/s along it
   - Expected: drop.fill([0.8, 1.0, 0.0], [0.9, 1.1, 0.0]) equals `1`
   - Expected: drop.advance(0.02) is true
- It stays outside, bounces back slower and keeps its speed along the wall


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for aslant in [0.0, 1.0]:
    step("One drop flies at a wall at 1 m/s, without and with 1 m/s along it")
    val drop = Liquid3D.create(0.1, 1000.0, 2.0, true).unwrap()
    drop.gravity = 0.0
    val _ = drop.add_wall([0.0, 0.0, 0.0], [0.4, 3.0, 0.0])
    expect(drop.fill([0.8, 1.0, 0.0], [0.9, 1.1, 0.0])).to_equal(1)
    val last = drop.count - 1
    drop.vel_x[last] = -1.0
    drop.vel_y[last] = aslant
    var deepest = 1.0
    for _i in 0..40:
        expect(drop.advance(0.02)).to_equal(true)
        if drop.pos_x[last] < deepest: deepest = drop.pos_x[last]
    step("It stays outside, bounces back slower and keeps its speed along the wall")
    expect(deepest).to_be_greater_than(0.4)
    expect(drop.vel_x[last]).to_be_greater_than(0.0)
    expect(drop.vel_x[last]).to_be_less_than(0.85)
    expect(math_abs(drop.vel_y[last] - aslant)).to_be_less_than(0.05)
```

</details>

#### is honey or water as its viscosity says

- In a block that flows with the square of the height, friction gives 2 nu everywhere
   - Expected: honey.list_pairs() is true
- Artificial friction acts where the liquid runs together, not where it parts
- Thick liquids take shorter steps
- The kernel of the middle particle adds up to one


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for flat in [true, false]:
    step("In a block that flows with the square of the height, friction gives 2 nu everywhere")
    val honey = Liquid3D.create(0.1, 1000.0, 1.0, flat).unwrap()
    honey.gravity = 0.0
    honey.viscosity = 0.3
    honey.shock_damping = 0.0
    val _ = honey.fill([-0.45, -0.45, -0.45], [0.45, 0.45, 0.45])
    expect(honey.list_pairs()).to_equal(true)
    for i in 0..honey.count: honey.vel_x[i] = honey.pos_y[i] * honey.pos_y[i]
    honey.find_kernels()
    honey.find_forces()
    val middle = honey.count / 2
    expect(math_abs(honey.acc_x[middle] - 0.6)).to_be_less_than(0.09)
    step("Artificial friction acts where the liquid runs together, not where it parts")
    honey.viscosity = 0.0
    honey.shock_damping = 0.1
    val edge = honey.count - 1
    for way in [-1.0, 1.0]:
        for i in 0..honey.count:
            honey.vel_x[i] = way * honey.pos_x[i]
            honey.vel_y[i] = way * honey.pos_y[i]
            honey.vel_z[i] = way * honey.pos_z[i]
        honey.find_forces()
        if way < 0.0: expect(honey.acc_x[edge]).to_be_greater_than(0.1)
        else: expect(math_abs(honey.acc_x[edge])).to_be_less_than(0.000001)
    step("Thick liquids take shorter steps")
    for i in 0..honey.count: honey.vel_x[i] = 0.0
    val usual = honey.longest_step()
    honey.viscosity = 10.0
    expect(honey.longest_step()).to_be_less_than(0.5 * usual)
    honey.viscosity = 0.0
    honey.shock_damping = 50.0
    expect(honey.longest_step()).to_be_less_than(0.5 * usual)
    step("The kernel of the middle particle adds up to one")
    val h = 0.18
    var sum = if flat: 7.0 / (4.0 * 3.14159265 * h * h) else: 21.0 / (16.0 * 3.14159265 * h * h * h)
    for k in 0..honey.pairs:
        if honey.pair_a[k] == middle or honey.pair_b[k] == middle: sum = sum + honey.pair_w[k]
    expect(math_abs(sum * honey.cell_volume() - 1.0)).to_be_less_than(0.02)
```

</details>

#### starts at rest, with the pressure of its depth down to the floor

- The density that grows with the depth does not spread
   - Expected: water.list_pairs() is true
   - Expected: water.find_density(0.001) is true
- A particle that is too dense gives some of it to its neighbours
   - Expected: water.find_density(0.0) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val water = Liquid3D.create(0.05, 1000.0, 2.4, true).unwrap()
val _ = water.fill([0.0, 0.0, 0.0], [0.4, 0.3, 0.0])
expect(math_abs(water.pressure_at(0.2, 0.0, 0.0) - 2943.0)).to_be_less_than(30.0)
step("The density that grows with the depth does not spread")
expect(water.list_pairs()).to_equal(true)
water.find_kernels()
expect(water.find_density(0.001)).to_equal(true)
for i in 0..water.count: expect(math_abs(water.rate[i])).to_be_less_than(0.000001)
step("A particle that is too dense gives some of it to its neighbours")
water.density[20] = water.density[20] + 1.0
expect(water.find_density(0.0)).to_equal(true)
expect(water.rate[20]).to_be_less_than(-1.0)
expect(water.rate[21]).to_be_greater_than(0.01)
```

</details>

#### refuses what it cannot use and says when it is lost

- Blocks without particles, and walls that are not there
   - Expected: water.fill([0.0, 0.0, 0.0], [0.2, -0.2, 0.0]) equals `0`
   - Expected: water.fill([0.0, 0.0], [0.2, 0.2]) equals `0`
   - Expected: water.add_wall([0.0, -0.04, 0.0], [0.2, 0.0, 0.0]) equals `-1`
   - Expected: water.add_tank([0.0, 0.0, 0.0], [1.0 / 0.0, 1.0, 0.0]) equals `-1`
   - Expected: water.add_wall([0.0, -0.2, 0.0], [0.4, 0.0, 0.0]) equals `-1`
   - Expected: water.move_wall(0, 1.0, 0.0, 0.0) is false
   - Expected: water.force_on(-1).len() equals `0`
   - Expected: water.add_wall([0.0, -0.4, 0.0], [0.3, 0.0, 0.0]) equals `0`
   - Expected: water.move_wall(0, 0.0, 0.0, 1.0) is false
   - Expected: water.move_wall(0, 1.0, 0.0, 0.0) is true
   - Expected: water.advance(0.1) is false
- A `top_speed` a hundred times too low
   - Expected: soft.advance(0.5) is false
   - Expected: soft.advance(0.0) is false
   - Expected: soft.advance(0.5) is false
   - Expected: soft.pos_y[soft.count - 1] equals `where`
- Tanks: too many wall particles, and a big one with little water
   - Expected: lake.add_tank([0.0, 0.0, 0.0], [11.0, 11.0, 0.01]) equals `-1`
   - Expected: lake.count equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(Liquid3D.create(0.0, 1000.0, 2.0, true).is_none()).to_equal(true)
expect(Liquid3D.create(0.1, 0.0 / 0.0, 2.0, true).is_none()).to_equal(true)
val water = Liquid3D.create(0.1, 1000.0, 2.0, true).unwrap()
expect(water.advance(0.1)).to_equal(false)
val _ = water.fill([0.0, 0.0, 0.0], [0.2, 0.2, 0.0])
expect(water.advance(0.0)).to_equal(true)
expect(water.advance(-1.0)).to_equal(false)
expect(water.advance(0.0 / 0.0)).to_equal(false)
step("Blocks without particles, and walls that are not there")
expect(water.fill([0.0, 0.0, 0.0], [0.2, -0.2, 0.0])).to_equal(0)
expect(water.fill([0.0, 0.0], [0.2, 0.2])).to_equal(0)
expect(water.add_wall([0.0, -0.04, 0.0], [0.2, 0.0, 0.0])).to_equal(-1)
expect(water.add_tank([0.0, 0.0, 0.0], [1.0 / 0.0, 1.0, 0.0])).to_equal(-1)
expect(water.add_wall([0.0, -0.2, 0.0], [0.4, 0.0, 0.0])).to_equal(-1)
expect(water.move_wall(0, 1.0, 0.0, 0.0)).to_equal(false)
expect(water.force_on(-1).len()).to_equal(0)
expect(water.add_wall([0.0, -0.4, 0.0], [0.3, 0.0, 0.0])).to_equal(0)
expect(water.move_wall(0, 0.0, 0.0, 1.0)).to_equal(false)
expect(water.move_wall(0, 1.0, 0.0, 0.0)).to_equal(true)
water.pos_x[0] = 1.0 / 0.0
expect(water.advance(0.1)).to_equal(false)
step("A `top_speed` a hundred times too low")
val soft = Liquid3D.create(0.05, 1000.0, 0.02, true).unwrap()
val _ = soft.add_tank([0.0, 0.0, 0.0], [0.2, 0.3, 0.0])
val _ = soft.fill([0.0, 0.0, 0.0], [0.2, 0.2, 0.0])
expect(soft.advance(0.5)).to_equal(false)
expect(soft.advance(0.0)).to_equal(false)
val where = soft.pos_y[soft.count - 1]
expect(soft.advance(0.5)).to_equal(false)
expect(soft.pos_y[soft.count - 1]).to_equal(where)
step("Tanks: too many wall particles, and a big one with little water")
val lake = Liquid3D.create(0.01, 1000.0, 2.0, false).unwrap()
expect(lake.add_tank([0.0, 0.0, 0.0], [11.0, 11.0, 0.01])).to_equal(-1)
expect(lake.count).to_equal(0)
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
