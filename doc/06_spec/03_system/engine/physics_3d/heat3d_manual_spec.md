# heat3d_manual_spec

> How to work out temperatures in a solid with `HeatGrid3D`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# heat3d_manual_spec

How to work out temperatures in a solid with `HeatGrid3D`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/heat3d_manual_spec.spl` |
| Updated | 2027-01-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to work out temperatures in a solid with `HeatGrid3D`.

Written for people who size walls, heaters and cooling. Each page is a case with a known
answer, so it also shows how far the result can be trusted.

## Operator workflow

1. Make a block: `heat_grid3d(nx, ny, nz, hx, hy, hz, conductivity, capacity, temperature)`.
   Capacity is density times specific heat. Use one cell along axes where nothing changes.
2. Change `conductivity`, `capacity` or `source` of single cells at `index(i, j, k)`.
3. Describe the sides: `hold_side` for a temperature, `cool_side` for air or water with a
   film coefficient, `heat_side` for a heat flux. Other sides are insulated.
4. Call `step(dt)` to follow the temperatures, or `settle()` for the final state.
5. Check the answer: `side_heat` gives the watts through a side and `stored_heat` the
   joules inside. Repeat with half the cell size and half the step; if the result still
   moves, refine further.

Everything is in SI units. Temperatures may be in kelvin or degrees Celsius.

## Compatibility and limitations

Unsupported: radiation, contact resistance, moving fluids, materials that depend on
temperature, and shapes other than a block of equal cells. `PhysicsWorld3D` and the grid
do not exchange anything by themselves.

## Verification guidance and troubleshooting

`step` and `settle` answer false and change nothing when a number is not usable. `settle`
also does so when no side has a temperature or a film, since then any level would do.
If temperatures swing after a sudden change, take shorter steps or set `implicit_part`
to 1.0, which is calmer but less accurate.

## Scenarios

### Heat in a solid block

#### finds the heat loss of a wall of two layers

- Build 0.1 m of steel-like and 0.1 m of wood-like material, one square metre
- Hold one face at 100 degrees and cool the other in air of 20 degrees
   - Expected: wall.settle() is true
- Compare heat flow and temperatures with the sum of resistances
   - Expected: math_abs(wall.side_heat(HEAT_X_LOW) - q) < 0.00001 is true
   - Expected: math_abs(wall.side_heat(HEAT_X_HIGH) + q) < 0.00001 is true
   - Expected: math_abs(wall.temperature[i] - exact) < 0.00001 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-001
step("Build 0.1 m of steel-like and 0.1 m of wood-like material, one square metre")
var wall = heat_grid3d(10, 1, 1, 0.02, 1.0, 1.0, 50.0, 1000.0, 20.0).unwrap()
for i in 5..10: wall.conductivity[i] = 2.0
step("Hold one face at 100 degrees and cool the other in air of 20 degrees")
wall.hold_side(HEAT_X_LOW, 100.0)
wall.cool_side(HEAT_X_HIGH, 10.0, 20.0)
expect(wall.settle()).to_equal(true)
step("Compare heat flow and temperatures with the sum of resistances")
# oracle: R = 0.1 / 50 + 0.1 / 2 + 1 / 10 = 0.152 m2 K/W, q = 80 / R
val q = 80.0 / 0.152
expect(math_abs(wall.side_heat(HEAT_X_LOW) - q) < 0.00001).to_equal(true)
expect(math_abs(wall.side_heat(HEAT_X_HIGH) + q) < 0.00001).to_equal(true)
for i in 0..10:
    val x = (i.to_f64() + 0.5) * 0.02
    val exact = if x < 0.1: 100.0 - q * x / 50.0 else: 100.0 - q * (0.002 + (x - 0.1) / 2.0)
    expect(math_abs(wall.temperature[i] - exact) < 0.00001).to_equal(true)
```

</details>

#### cools a hot plate as the textbook series says

- Put a plate at 200 degrees into water of 20 degrees with Biot number 1
- Follow it until the Fourier number is 1
   - Expected: math_abs(part - 0.5338606) < 0.0002 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-002
step("Put a plate at 200 degrees into water of 20 degrees with Biot number 1")
# Half thickness 0.05 m, k = 10, film = 200: Bi = 1. One half is enough.
var plate = heat_grid3d(40, 1, 1, 0.00125, 1.0, 1.0, 10.0, 4000000.0, 200.0).unwrap()
plate.cool_side(HEAT_X_HIGH, 200.0, 20.0)
step("Follow it until the Fourier number is 1")
# t = 0.05^2 / (10 / 4e6) = 1000 s
for _i in 0..200: expect(plate.step(5.0)).to_equal(true)
# oracle: z tan z = 1 has z = 0.8603335890; at Fo = 1 the middle keeps
# 4 sin z / (2 z + sin 2z) * exp(-z^2) = 0.5338606 of the difference, and the next
# term of the series is below 0.000002
val part = (plate.temperature[0] - 20.0) / 180.0
print "middle keeps {part}"
expect(math_abs(part - 0.5338606) < 0.0002).to_equal(true)
```

</details>

#### gets four times better with half the cell size and half the step

- Let an arch of temperature fade in 8, 16 and 32 cells
   - Expected: coarse / middle > 3.5 and coarse / middle < 4.5 is true
   - Expected: middle / fine > 3.5 and middle / fine < 4.5 is true
   - Expected: fine < 0.001 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-003
step("Let an arch of temperature fade in 8, 16 and 32 cells")
val coarse = arch_error(8, 1, 1, 4)
val middle = arch_error(16, 1, 1, 8)
val fine = arch_error(32, 1, 1, 16)
print "errors {coarse} {middle} {fine}"
# oracle: second order in both, so each ratio is about 4
expect(coarse / middle > 3.5 and coarse / middle < 4.5).to_equal(true)
expect(middle / fine > 3.5 and middle / fine < 4.5).to_equal(true)
expect(fine < 0.001).to_equal(true)
```

</details>

#### treats the three axes alike

- Let the arch fade along each axis alone, then along all three
   - Expected: math_abs(arch_error(1, 8, 1, 4) - along_x) < 0.000000001 is true
   - Expected: math_abs(arch_error(1, 1, 8, 4) - along_x) < 0.000000001 is true
   - Expected: cube < 0.01 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-004
step("Let the arch fade along each axis alone, then along all three")
val along_x = arch_error(8, 1, 1, 4)
expect(math_abs(arch_error(1, 8, 1, 4) - along_x) < 0.000000001).to_equal(true)
expect(math_abs(arch_error(1, 1, 8, 4) - along_x) < 0.000000001).to_equal(true)
val cube = arch_error(6, 8, 10, 8)
print "cube error {cube}"
# oracle: exact solution of the cube; the error of 8 cells along one axis is 0.005
expect(cube < 0.01).to_equal(true)
```

</details>

#### accounts for every joule

- Heat a block of mixed cells from inside and through one side, and cool two others
   - Expected: math_abs(block.side_heat(HEAT_Z_HIGH) - 120.0) < 0.000000001 is true
- Compare stored heat with what went in, step by step
   - Expected: block.step(20.0) is true
   - Expected: math_abs(block.stored_heat() - stored - gained) < 0.001 is true
- In the end as much leaves as comes in
   - Expected: block.settle() is true
   - Expected: math_abs(leaving + 420.0) < 0.00001 is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-005
step("Heat a block of mixed cells from inside and through one side, and cool two others")
var block = heat_grid3d(3, 4, 2, 0.1, 0.05, 0.2, 5.0, 20000.0, 50.0).unwrap()
for c in 0..24:
    block.conductivity[c] = 1.0 + (c * 7 % 11).to_f64() * 20.0
    block.capacity[c] = 10000.0 + (c * 5 % 7).to_f64() * 30000.0
block.source[block.index(1, 2, 0)] = 300000.0
block.heat_side(HEAT_Z_HIGH, 2000.0)
block.hold_side(HEAT_X_LOW, 10.0)
block.cool_side(HEAT_Y_HIGH, 50.0, 15.0)
# Source 300000 W/m3 in 0.001 m3 is 300 W; 2000 W/m2 on 0.3 m x 0.2 m is 120 W.
expect(math_abs(block.side_heat(HEAT_Z_HIGH) - 120.0) < 0.000000001).to_equal(true)
step("Compare stored heat with what went in, step by step")
for _i in 0..10:
    val stored = block.stored_heat()
    val before = block.side_heat(HEAT_X_LOW) + block.side_heat(HEAT_Y_HIGH)
    expect(block.step(20.0)).to_equal(true)
    val after = block.side_heat(HEAT_X_LOW) + block.side_heat(HEAT_Y_HIGH)
    # oracle: a step of this kind uses the mean of the flows at its two ends
    val gained = 20.0 * (420.0 + 0.5 * (before + after))
    expect(math_abs(block.stored_heat() - stored - gained) < 0.001).to_equal(true)
step("In the end as much leaves as comes in")
expect(block.settle()).to_equal(true)
val leaving = block.side_heat(HEAT_X_LOW) + block.side_heat(HEAT_Y_HIGH)
expect(math_abs(leaving + 420.0) < 0.00001).to_equal(true)
```

</details>

#### refuses what it cannot answer and changes nothing

- Ask for blocks without cells, size or material
   - Expected: heat_grid3d(0, 1, 1, 0.1, 0.1, 0.1, 1.0, 1.0, 0.0).is_none() is true
   - Expected: heat_grid3d(1, 1, 1, 0.0, 0.1, 0.1, 1.0, 1.0, 0.0).is_none() is true
   - Expected: heat_grid3d(1, 1, 1, 0.1, 0.1, 0.1, 0.0, 1.0, 0.0).is_none() is true
- Settle a block that is insulated, take a step of no time, and break a material
   - Expected: block.settle() is false
   - Expected: block.step(0.0) is false
   - Expected: block.step(0.0 / 0.0) is false
   - Expected: block.step(1.0) is false
   - Expected: block.temperature equals `[30.0, 30.0, 30.0, 30.0]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-PHYSICS3D-HEAT-006
step("Ask for blocks without cells, size or material")
expect(heat_grid3d(0, 1, 1, 0.1, 0.1, 0.1, 1.0, 1.0, 0.0).is_none()).to_equal(true)
expect(heat_grid3d(1, 1, 1, 0.0, 0.1, 0.1, 1.0, 1.0, 0.0).is_none()).to_equal(true)
expect(heat_grid3d(1, 1, 1, 0.1, 0.1, 0.1, 0.0, 1.0, 0.0).is_none()).to_equal(true)
step("Settle a block that is insulated, take a step of no time, and break a material")
var block = heat_grid3d(4, 1, 1, 0.1, 0.1, 0.1, 1.0, 1000.0, 30.0).unwrap()
block.heat_side(HEAT_X_LOW, 100.0)
expect(block.settle()).to_equal(false)
expect(block.step(0.0)).to_equal(false)
expect(block.step(0.0 / 0.0)).to_equal(false)
block.conductivity[2] = 0.0 - 1.0
expect(block.step(1.0)).to_equal(false)
expect(block.temperature).to_equal([30.0, 30.0, 30.0, 30.0])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
