# liquid3d_manual_spec

> How to let water slosh, pour and push with `Liquid3D`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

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
| Updated | 2027-01-01 |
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
   `fill(low, high)`. Use whole numbers of `spacing`; other sizes are rounded.
3. Call `advance(seconds)`. It takes as many steps as it needs.
4. Move a wall with `move_wall(body, vx, vy, vz)` between two calls.
5. Read `force_on(body)`, `pressure_at(x, y, z)`, `surface_at(x, z)` and `energy()`.

Everything is in SI units and gravity pulls along -y. Forces jitter; average them over a
few hundredths of a second. Repeat with half the spacing; if the result still moves,
refine further.

## Compatibility and limitations

Unsupported: surface tension, air, heat, friction along walls, slanted or curved walls,
and bodies that float. A wall body moves but does not turn. `PhysicsWorld3D` and the liquid do not
exchange anything by themselves.

## Verification guidance and troubleshooting

`advance` answers false when the liquid is lost: a position is no longer finite or the
particles have spread too far. Give a higher `top_speed` then. Water that splashes over
the walls of a tank keeps falling; make the walls higher.

## Scenarios

### Liquid in a tank

#### rests with its weight on the floor and the pressure of its depth

- Fill a tank 0.4 m wide with 0.3 m of water
   - Expected: water.fill([0.0, 0.0, 0.0], [0.4, 0.3, 0.0]) equals `48`
- After 0.3 s, average the force on the tank over 0.1 s
   - Expected: water.advance(0.3) is true
   - Expected: water.advance(0.005) is true
- The floor carries 1177 N per metre of thickness, the sides balance
- 0.2 m down the pressure is 1962 Pa, and the surface has stayed at 0.3 m
   - Expected: water.pressure_at(0.2, 0.42, 0.0) equals `0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Fill a tank 0.4 m wide with 0.3 m of water")
val water = Liquid3D.create(0.05, 1000.0, 2.4, true)
val tank = water.add_tank([0.0, 0.0, 0.0], [0.4, 0.35, 0.0])
expect(water.fill([0.0, 0.0, 0.0], [0.4, 0.3, 0.0])).to_equal(48)
step("After 0.3 s, average the force on the tank over 0.1 s")
expect(water.advance(0.3)).to_equal(true)
var down = 0.0
var aside = 0.0
for _i in 0..20:
    expect(water.advance(0.005)).to_equal(true)
    down = down - water.force_on(tank)[1] / 20.0
    aside = aside + water.force_on(tank)[0] / 20.0
step("The floor carries 1177 N per metre of thickness, the sides balance")
expect(math_abs(down - 1177.2)).to_be_less_than(0.02 * 1177.2)
expect(math_abs(aside)).to_be_less_than(1.0)
step("0.2 m down the pressure is 1962 Pa, and the surface has stayed at 0.3 m")
expect(math_abs(water.pressure_at(0.2, 0.1, 0.0) - 1962.0)).to_be_less_than(0.06 * 1962.0)
expect(math_abs((water.surface_at(0.2, 0.0) ?? 0.0) - 0.3)).to_be_less_than(0.02)
expect(water.pressure_at(0.2, 0.42, 0.0)).to_equal(0.0)
```

</details>

#### falls when a column is set free and never gains energy

- A column 0.2 m wide and 0.4 m high stands in a long tank
- Its energy only falls, by less than a tenth until the front is far out
   - Expected: water.advance(0.05) is true
- After 0.3 s the front has run 0.3 to 0.7 m and no particle has left the tank
   - Expected: water.pos_y[i] > 0.0 and water.pos_x[i] > 0.0 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A column 0.2 m wide and 0.4 m high stands in a long tank")
val water = Liquid3D.create(0.05, 1000.0, 2.8, true)
val _ = water.add_tank([0.0, 0.0, 0.0], [1.2, 0.5, 0.0])
val _ = water.fill([0.0, 0.0, 0.0], [0.2, 0.4, 0.0])
val start = water.energy()
var last = start[0] + start[1]
step("Its energy only falls, by less than a tenth until the front is far out")
for _i in 0..6:
    expect(water.advance(0.05)).to_equal(true)
    val now = water.energy()
    expect(now[0] + now[1]).to_be_less_than(1.001 * last)
    last = now[0] + now[1]
expect(last).to_be_greater_than(0.9 * (start[0] + start[1]))
step("After 0.3 s the front has run 0.3 to 0.7 m and no particle has left the tank")
var front = 0.0
for i in 0..water.count:
    if water.body[i] < 0:
        if water.pos_x[i] > front: front = water.pos_x[i]
        expect(water.pos_y[i] > 0.0 and water.pos_x[i] > 0.0).to_equal(true)
expect(front).to_be_greater_than(0.5)
expect(front).to_be_less_than(0.9)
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
val water = Liquid3D.create(0.05, 1000.0, 2.4, true)
val _ = water.add_tank([-0.2, 0.0, 0.0], [0.45, 0.45, 0.0])
val paddle = water.add_wall([-0.15, 0.0, 0.0], [0.0, 0.45, 0.0])
val _ = water.fill([0.0, 0.0, 0.0], [0.45, 0.3, 0.0])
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
   - Expected: water.advance(0.25) is true
- All of it is still in the tank, and its weight rests on the floor
   - Expected: water.advance(0.01) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A cube of 0.3 m in a tank 0.1 m longer")
val water = Liquid3D.create(0.1, 1000.0, 2.4, false)
val tank = water.add_tank([0.0, 0.0, 0.0], [0.4, 0.4, 0.3])
expect(water.fill([0.0, 0.0, 0.0], [0.3, 0.3, 0.3])).to_equal(27)
expect(water.advance(0.25)).to_equal(true)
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

#### refuses a time that is not one and says when it is lost

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val water = Liquid3D.create(0.1, 1000.0, 2.0, true)
expect(water.advance(0.1)).to_equal(false)
val _ = water.fill([0.0, 0.0, 0.0], [0.2, 0.2, 0.0])
expect(water.advance(0.0)).to_equal(true)
expect(water.advance(-1.0)).to_equal(false)
expect(water.advance(0.0 / 0.0)).to_equal(false)
water.pos_x[0] = 1.0 / 0.0
expect(water.advance(0.1)).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
