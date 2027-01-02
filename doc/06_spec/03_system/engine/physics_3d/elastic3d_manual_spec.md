# elastic3d_manual_spec

> How to find out how far a part bends, what stress it carries and how fast it vibrates, with

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 12 | 12 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# elastic3d_manual_spec

How to find out how far a part bends, what stress it carries and how fast it vibrates, with

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/elastic3d_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How to find out how far a part bends, what stress it carries and how fast it vibrates, with
`ElasticGrid3D`.

Written for people who size brackets, beams and pads. Each page is a case with a known
answer, so it also shows how far the result can be trusted.

## Operator workflow

1. Make a block: `elastic_grid3d(nx, ny, nz, hx, hy, hz, young, poisson)`, the cells along
   each axis, their size, and the material. Steel: 2.0e11 Pa and 0.3.
2. Change `young` of single cells at `index(i, j, k)` for another material, or set it to 0
   for a hole.
3. Hold it: `hold_side(side, axis, distance)` for a whole side, `hold(corner, axis, distance)`
   for one corner. A distance other than 0 presses or pulls the side to that place.
4. Load it: `push_side` spreads a force over a side, `add_weight` adds its own weight, and
   `load[3 * corner + axis]` takes a force at one corner. Loads add up.
5. Call `settle()`, then read `shift[3 * corner(i, j, k) + axis]`, `side_force`, `stress`
   and `mises`.
6. `lowest_frequency(density)` gives the lowest natural frequency, for which loads do not
   matter, and puts the shape of the vibration in `shape`.

Everything is in SI units. Axes are 0, 1 and 2. Repeat with half the cell size; if the
result still moves, refine further.

## Compatibility and limitations

For small deformation only: strains up to about 1% and little rotation. Unsupported:
rubber or gel that is squeezed far, buckling, yielding, cracks, damping, contact, and shapes
other than blocks of equal cells with holes. Poisson's ratio goes up to 0.49; near that
value use more cells. Stress is that of the middle of a cell, so the peak at a surface or a
sharp corner is higher.

## Verification guidance and troubleshooting

`settle` answers false and changes nothing when a number is not usable, a load sits on a
hole, or the part or a piece of it is free to move or turn, whatever the loads. Hold it in all three directions
and against turning. `lowest_frequency` answers None for the same reasons. `hold`,
`hold_side` and `push_side` answer false for a corner, side or axis that does not exist.

Both also refuse parts so long or thin that rounding would spoil the answer: steel sheet of
1 mm from about 1.5 m on, a rod of 0.1 m from about 100 m on. Take shorter pieces or a beam
formula there.

Blocks up to about 20 x 10 x 10 or 40 x 40 x 2 cells are solved directly, within seconds.
Bigger ones are solved step by step: that takes from seconds to several minutes, refuses
many thin or slender parts, may refuse parts with cells a million times softer than others
(rubber on steel works), and has no `lowest_frequency`.

## Scenarios

### Elastic parts

#### stretches a rod and makes it thinner

- A steel bar of 0.3 x 0.14 x 0.1 m, held so that it may become thinner
- 14 kN pull at its end: a stress of 1 MPa everywhere
   - Expected: bar.settle() is true
- It gets 1.5 micrometres longer, 0.21 and 0.15 thinner
   - Expected: near(bar.shift[end], 1.5e-6, 1.0e-6) is true
   - Expected: near(bar.shift[end + 1], -2.1e-7, 1.0e-6) is true
   - Expected: near(bar.shift[end + 2], -1.5e-7, 1.0e-6) is true
   - Expected: near(bar.stress(1, 1, 0)[0], 1.0e6, 1.0e-6) is true
   - Expected: near(bar.mises(2, 0, 1), 1.0e6, 1.0e-6) is true
- The other end holds it back with the same force
   - Expected: near(bar.side_force(ELASTIC_X_LOW, 0), -14000.0, 1.0e-6) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A steel bar of 0.3 x 0.14 x 0.1 m, held so that it may become thinner")
val bar = elastic_grid3d(3, 2, 2, 0.1, 0.07, 0.05, 2.0e11, 0.3).unwrap()
bar.hold_side(ELASTIC_X_LOW, 0, 0.0)
bar.hold_side(ELASTIC_Y_LOW, 1, 0.0)
bar.hold_side(ELASTIC_Z_LOW, 2, 0.0)
step("14 kN pull at its end: a stress of 1 MPa everywhere")
bar.push_side(ELASTIC_X_HIGH, 0, 14000.0)
expect(bar.settle()).to_equal(true)
val end = 3 * bar.corner(3, 2, 2)
step("It gets 1.5 micrometres longer, 0.21 and 0.15 thinner")
expect(near(bar.shift[end], 1.5e-6, 1.0e-6)).to_equal(true)
expect(near(bar.shift[end + 1], -2.1e-7, 1.0e-6)).to_equal(true)
expect(near(bar.shift[end + 2], -1.5e-7, 1.0e-6)).to_equal(true)
expect(near(bar.stress(1, 1, 0)[0], 1.0e6, 1.0e-6)).to_equal(true)
expect(near(bar.mises(2, 0, 1), 1.0e6, 1.0e-6)).to_equal(true)
step("The other end holds it back with the same force")
expect(near(bar.side_force(ELASTIC_X_LOW, 0), -14000.0, 1.0e-6)).to_equal(true)
```

</details>

#### bends a beam as beam theory says, whichever way it lies

- A beam along axis {a} pushed along axis {b}: within 2%
   - Expected: near(beam_ratio(a, b), 1.0, 0.02) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
for a in 0..3:
    for b in 0..3:
        if a != b:
            step("A beam along axis {a} pushed along axis {b}: within 2%")
            expect(near(beam_ratio(a, b), 1.0, 0.02)).to_equal(true)
```

</details>

#### shears a block in every plane

- One side of a cube of 1 m moves 1 mm along axis {along}, seen along axis {up}
   - Expected: cube.settle() is true
- Shear modulus 1 MPa: 1000 Pa in that plane only, and 1000 N on the side
   - Expected: near(cube.mises(0, 0, 0), 1000.0 * math_sqrt(3.0), 1.0e-6) is true
   - Expected: near(cube.side_force(2 * up + 1, along), 1000.0, 1.0e-6) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val planes = [[0, 1, 3], [1, 0, 3], [0, 2, 4], [2, 0, 4], [1, 2, 5], [2, 1, 5]]
for plane in planes:
    val along = plane[0]
    val up = plane[1]
    step("One side of a cube of 1 m moves 1 mm along axis {along}, seen along axis {up}")
    val cube = elastic_grid3d(2, 2, 2, 0.5, 0.5, 0.5, 2.6e6, 0.3).unwrap()
    for side in 0..6:
        for (corner, _share) in cube.side_corners(side):
            val place = [corner % 3, corner / 3 % 3, corner / 9]
            for axis in 0..3: cube.hold(corner, axis, if axis == along: 0.0005 * place[up].to_f64() else: 0.0)
    expect(cube.settle()).to_equal(true)
    step("Shear modulus 1 MPa: 1000 Pa in that plane only, and 1000 N on the side")
    val stress = cube.stress(1, 0, 1)
    for n in 0..6: expect(math_abs(stress[n] - (if n == plane[2]: 1000.0 else: 0.0))).to_be_less_than(0.001)
    expect(near(cube.mises(0, 0, 0), 1000.0 * math_sqrt(3.0), 1.0e-6)).to_equal(true)
    expect(near(cube.side_force(2 * up + 1, along), 1000.0, 1.0e-6)).to_equal(true)
```

</details>

#### adds up soft and stiff parts in a row

- A post of two cells, the upper a hundred times softer, pressed down by 1 mm
   - Expected: post.settle() is true
- Both carry the same force; the soft one gives way a hundred times more
   - Expected: near(post.side_force(ELASTIC_Y_HIGH, 1), 0.0 - force, 1.0e-6) is true
   - Expected: near(post.side_force(ELASTIC_Y_LOW, 1), force, 1.0e-6) is true
   - Expected: near(post.shift[3 * post.corner(0, 1, 0) + 1], -0.001 / 101.0, 1.0e-6) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A post of two cells, the upper a hundred times softer, pressed down by 1 mm")
val post = elastic_grid3d(1, 2, 1, 0.1, 0.1, 0.1, 1.0e9, 0.0).unwrap()
post.young[post.index(0, 1, 0)] = 1.0e7
for axis in 0..3: post.hold_side(ELASTIC_Y_LOW, axis, 0.0)
post.hold_side(ELASTIC_Y_HIGH, 1, -0.001)
expect(post.settle()).to_equal(true)
step("Both carry the same force; the soft one gives way a hundred times more")
val force = 0.001 / (0.1 / 1.0e9 + 0.1 / 1.0e7) * 0.01
expect(near(post.side_force(ELASTIC_Y_HIGH, 1), 0.0 - force, 1.0e-6)).to_equal(true)
expect(near(post.side_force(ELASTIC_Y_LOW, 1), force, 1.0e-6)).to_equal(true)
expect(near(post.shift[3 * post.corner(0, 1, 0) + 1], -0.001 / 101.0, 1.0e-6)).to_equal(true)
```

</details>

#### sags under its own weight

- A steel column of 10 m: density * g * length^2 / (2 * modulus) = 19.1 micrometres
   - Expected: column.settle() is true
   - Expected: near(column.shift[3 * column.corner(0, 5, 0) + 1], -1.91295e-5, 1.0e-6) is true
- The ground carries all of it: 191 kN
   - Expected: near(column.side_force(ELASTIC_Y_LOW, 1), 191295.0, 1.0e-6) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A steel column of 10 m: density * g * length^2 / (2 * modulus) = 19.1 micrometres")
val column = elastic_grid3d(1, 5, 1, 0.5, 2.0, 0.5, 2.0e11, 0.0).unwrap()
for axis in 0..3: column.hold_side(ELASTIC_Y_LOW, axis, 0.0)
column.add_weight(7800.0, 0.0, -9.81, 0.0)
expect(column.settle()).to_equal(true)
expect(near(column.shift[3 * column.corner(0, 5, 0) + 1], -1.91295e-5, 1.0e-6)).to_equal(true)
step("The ground carries all of it: 191 kN")
expect(near(column.side_force(ELASTIC_Y_LOW, 1), 191295.0, 1.0e-6)).to_equal(true)
```

</details>

#### makes a glued rubber pad stiffer than a free one

- A pad of 8 x 8 x 2 cm, pressed by 0.1 mm between plates, glued: {glued}
   - Expected: pad.settle() is true
- Free: modulus * area * 0.5% = 32 N. Glued it cannot bulge and takes more, but
- less than the 121 N of a pad that is shut in on all sides
   - Expected: near(forces[0], 32.0, 1.0e-6) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var forces: [f64] = []
for glued in [false, true]:
    step("A pad of 8 x 8 x 2 cm, pressed by 0.1 mm between plates, glued: {glued}")
    val pad = elastic_grid3d(4, 2, 4, 0.02, 0.01, 0.02, 1.0e6, 0.45).unwrap()
    for side in [ELASTIC_Y_LOW, ELASTIC_Y_HIGH]:
        if glued:
            pad.hold_side(side, 0, 0.0)
            pad.hold_side(side, 2, 0.0)
    pad.hold(pad.corner(0, 0, 0), 0, 0.0)
    pad.hold(pad.corner(0, 0, 0), 2, 0.0)
    pad.hold(pad.corner(4, 0, 0), 2, 0.0)
    pad.hold_side(ELASTIC_Y_LOW, 1, 0.0)
    pad.hold_side(ELASTIC_Y_HIGH, 1, -0.0001)
    expect(pad.settle()).to_equal(true)
    forces.push(pad.side_force(ELASTIC_Y_LOW, 1))
step("Free: modulus * area * 0.5% = 32 N. Glued it cannot bulge and takes more, but")
step("less than the 121 N of a pad that is shut in on all sides")
expect(near(forces[0], 32.0, 1.0e-6)).to_equal(true)
expect(forces[1]).to_be_greater_than(1.5 * 32.0)
expect(forces[1]).to_be_less_than(121.0)
```

</details>

#### knows how fast a beam vibrates

- A steel beam of 1 m x 0.1 m x 0.1 m held at one end: 81.8 Hz by beam theory
   - Expected: near(beam.lowest_frequency(7800.0) ?? 0.0, 81.8, 0.02) is true
- Its end moves most, its foot not at all
   - Expected: beam.shape[3 * beam.corner(0, 1, 1) + 1] equals `0.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A steel beam of 1 m x 0.1 m x 0.1 m held at one end: 81.8 Hz by beam theory")
val beam = elastic_grid3d(8, 1, 1, 0.125, 0.1, 0.1, 2.0e11, 0.0).unwrap()
for axis in 0..3: beam.hold_side(ELASTIC_X_LOW, axis, 0.0)
expect(near(beam.lowest_frequency(7800.0) ?? 0.0, 81.8, 0.02)).to_equal(true)
step("Its end moves most, its foot not at all")
val tip = 3 * beam.corner(8, 1, 1)
expect(math_abs(beam.shape[tip + 1]) + math_abs(beam.shape[tip + 2])).to_be_greater_than(0.9)
expect(beam.shape[3 * beam.corner(0, 1, 1) + 1]).to_equal(0.0)
```

</details>

#### finds the lowest frequency also when others are close to it

- The same beam, 1 mm higher than wide: still 81.8 Hz, sideways
   - Expected: near(beam.lowest_frequency(7800.0) ?? 0.0, 81.8, 0.02) is true
- A plate on six pins sways unevenly, at 232 Hz and not at 375
   - Expected: near(plate.lowest_frequency(7800.0) ?? 0.0, 232.34, 0.001) is true
- It leaves the distances alone at which the part is held
   - Expected: beam.lowest_frequency(7800.0).is_some() is true
   - Expected: beam.settle() is true
   - Expected: beam.shift[3 * beam.corner(8, 0, 0) + 1] equals `0.001`


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("The same beam, 1 mm higher than wide: still 81.8 Hz, sideways")
val beam = elastic_grid3d(8, 1, 1, 0.125, 0.101, 0.1, 2.0e11, 0.0).unwrap()
for axis in 0..3: beam.hold_side(ELASTIC_X_LOW, axis, 0.0)
expect(near(beam.lowest_frequency(7800.0) ?? 0.0, 81.8, 0.02)).to_equal(true)
val tip = 3 * beam.corner(8, 1, 1)
expect(math_abs(beam.shape[tip + 2])).to_be_greater_than(0.99)
expect(math_abs(beam.shape[tip + 1])).to_be_less_than(0.01)
step("A plate on six pins sways unevenly, at 232 Hz and not at 375")
for count in [5, 7]:
    val plate = elastic_grid3d(count, 8, 2, 0.7 / count.to_f64(), 0.25, 0.05, 2.0e11, 0.0).unwrap()
    for i in 0..count + 1:
        for j in [0, 4, 8]: plate.hold(plate.corner(i, j, 1), 2, 0.0)
        plate.hold(plate.corner(i, 4, 1), 0, 0.0)
        plate.hold(plate.corner(i, 4, 1), 1, 0.0)
    expect(near(plate.lowest_frequency(7800.0) ?? 0.0, 232.34, 0.001)).to_equal(true)
step("It leaves the distances alone at which the part is held")
beam.hold(beam.corner(8, 0, 0), 1, 0.001)
expect(beam.lowest_frequency(7800.0).is_some()).to_equal(true)
expect(beam.settle()).to_equal(true)
expect(beam.shift[3 * beam.corner(8, 0, 0) + 1]).to_equal(0.001)
```

</details>

#### bends thin sheets and long rods

- A strip of steel sheet, 1 mm thick, 0.6 m long and 0.2 m wide, 0.01 N at its end: 0.216 mm
   - Expected: sheet.settle() is true
   - Expected: near(sheet.shift[3 * sheet.corner(6, 1, 1) + 1], -2.16e-4, 0.02) is true
- A rod of 50 m and 0.1 m square, 1 N at its end: 25 mm
   - Expected: rod.settle() is true
   - Expected: near(rod.shift[3 * rod.corner(50, 1, 1) + 2], 0.025, 0.001) is true
- Too long and thin to be worked out: refused, whichever end is held
   - Expected: long.settle() is false
   - Expected: long.shift[1] equals `0.0`
- Also when its clamp is moved by 1 cm
   - Expected: long.settle() is false
   - Expected: long.lowest_frequency(7800.0).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A strip of steel sheet, 1 mm thick, 0.6 m long and 0.2 m wide, 0.01 N at its end: 0.216 mm")
val sheet = elastic_grid3d(6, 1, 2, 0.1, 0.001, 0.1, 2.0e11, 0.0).unwrap()
for axis in 0..3: sheet.hold_side(ELASTIC_X_LOW, axis, 0.0)
sheet.push_side(ELASTIC_X_HIGH, 1, -0.01)
expect(sheet.settle()).to_equal(true)
expect(near(sheet.shift[3 * sheet.corner(6, 1, 1) + 1], -2.16e-4, 0.02)).to_equal(true)
step("A rod of 50 m and 0.1 m square, 1 N at its end: 25 mm")
val rod = elastic_grid3d(50, 1, 1, 1.0, 0.1, 0.1, 2.0e11, 0.0).unwrap()
for axis in 0..3: rod.hold_side(ELASTIC_X_LOW, axis, 0.0)
rod.push_side(ELASTIC_X_HIGH, 2, 1.0)
expect(rod.settle()).to_equal(true)
expect(near(rod.shift[3 * rod.corner(50, 1, 1) + 2], 0.025, 0.001)).to_equal(true)

step("Too long and thin to be worked out: refused, whichever end is held")
for side in [ELASTIC_X_LOW, ELASTIC_X_HIGH]:
    val long = elastic_grid3d(40, 1, 1, 0.1, 0.0005, 0.2, 2.0e11, 0.0).unwrap()
    for axis in 0..3: long.hold_side(side, axis, 0.0)
    long.push_side(1 - side, 1, 0.001)
    expect(long.settle()).to_equal(false)
    expect(long.shift[1]).to_equal(0.0)
    step("Also when its clamp is moved by 1 cm")
    long.hold_side(side, 1, 0.01)
    expect(long.settle()).to_equal(false)
    expect(long.lowest_frequency(7800.0).is_none()).to_equal(true)
```

</details>

#### notices a part that is free to swing

- A block held along one edge only, as by a hinge, under its own weight; then also
- at one more point. Of one material, and with a soft far end
   - Expected: door.settle() equals `stopped`
   - Expected: door.lowest_frequency(1000.0).is_some() equals `stopped`
   - Expected: door.settle() equals `stopped`
   - Expected: door.settle() equals `stopped`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("A block held along one edge only, as by a hinge, under its own weight; then also")
step("at one more point. Of one material, and with a soft far end")
for soft in [1.0, 100.0, 200000.0]:
    for count in 1..4:
        for stopped in [false, true]:
            val door = elastic_grid3d(count, 1, 1, 0.1, 0.03, 0.05, 2.0e11, 0.3).unwrap()
            if count > 1: door.young[count - 1] = 2.0e11 / soft
            for k in 0..2:
                for axis in 0..3: door.hold(door.corner(0, 0, k), axis, 0.0)
            if stopped: door.hold(door.corner(1, 0, 0), 1, 0.0)
            door.add_weight(1000.0, 0.0, -9.81, 0.0)
            expect(door.settle()).to_equal(stopped)
            expect(door.lowest_frequency(1000.0).is_some()).to_equal(stopped)
            for k in 0..2: door.hold(door.corner(0, 0, k), 1, 0.01)
            expect(door.settle()).to_equal(stopped)
            for d in 0..door.load.len(): door.load[d] = 0.0
            expect(door.settle()).to_equal(stopped)
```

</details>

#### solves step by step as it does directly

- Nor does it call a block solved that swings, also when its hinge is moved
   - Expected: door.settle() is false
   - Expected: door.settle_by_steps() is false
- A post pressed by 1 mm, its second cell softer: right up to ten million times,
- refused when ten thousand million times
   - Expected: post.find_scale() is true
   - Expected: post.settle_by_steps() equals `soft < 1.0e9`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val beam = elastic_grid3d(4, 2, 2, 0.25, 0.1, 0.1, 2.0e11, 0.3).unwrap()
for axis in 0..3: beam.hold_side(ELASTIC_X_LOW, axis, 0.0)
beam.push_side(ELASTIC_X_HIGH, 1, 1000.0)
expect(beam.settle()).to_equal(true)
val tip = 3 * beam.corner(4, 1, 1) + 1
val direct = beam.shift[tip]
for d in 0..beam.shift.len(): beam.shift[d] = 0.0
expect(beam.settle_by_steps()).to_equal(true)
expect(beam.iterations).to_be_greater_than(10)
expect(near(beam.shift[tip], direct, 1.0e-7)).to_equal(true)
step("Nor does it call a block solved that swings, also when its hinge is moved")
for distance in [0.0, 0.01]:
    val door = elastic_grid3d(2, 1, 1, 0.1, 0.03, 0.05, 2.0e11, 0.3).unwrap()
    door.young[1] = 1.0e6
    for k in 0..2:
        for axis in 0..3: door.hold(door.corner(0, 0, k), axis, if axis == 1: distance else: 0.0)
    door.add_weight(1000.0, 0.0, -9.81, 0.0)
    expect(door.settle()).to_equal(false)
    expect(door.settle_by_steps()).to_equal(false)
step("A post pressed by 1 mm, its second cell softer: right up to ten million times,")
step("refused when ten thousand million times")
for soft in [1.0e7, 1.0e10]:
    val post = elastic_grid3d(1, 4, 1, 0.1, 0.1, 0.1, 1.0e11, 0.0).unwrap()
    post.young[1] = 1.0e11 / soft
    for axis in 0..3: post.hold_side(ELASTIC_Y_LOW, axis, 0.0)
    post.hold_side(ELASTIC_Y_HIGH, 1, -0.001)
    expect(post.find_scale()).to_equal(true)
    expect(post.settle_by_steps()).to_equal(soft < 1.0e9)
    if soft < 1.0e9: expect(near(post.side_force(ELASTIC_Y_LOW, 1), 0.001 * 0.1 * 1.0e11 / soft, 0.001)).to_equal(true)
```

</details>

#### leaves holes empty and refuses what it cannot solve

- Nothing holds this block against a push
   - Expected: block.settle() is false
   - Expected: block.lowest_frequency(1000.0).is_none() is true
   - Expected: block.shift[0] equals `0.0`
- Corners, sides and axes that do not exist
   - Expected: block.hold(12, 0, 0.0) or block.hold(-1, 0, 0.0) or block.hold(0, 3, 0.0) is false
   - Expected: block.hold_side(6, 0, 0.0) or block.push_side(-1, 0, 1.0) or block.push_side(1, 3, 1.0) is false
   - Expected: block.stress(2, 0, 0).len() equals `0`
- Half of it is a hole: a load there has nowhere to go
   - Expected: block.settle() is false
- Without that load the other half carries its own weight
   - Expected: block.settle() is true
   - Expected: near(block.shift[3 * block.corner(1, 0, 0)], 4.905e-4, 1.0e-6) is true
   - Expected: block.shift[3 * block.corner(2, 0, 0)] equals `0.0`
   - Expected: block.mises(1, 0, 0) equals `0.0`
- A number that is none
   - Expected: block.settle() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(elastic_grid3d(0, 1, 1, 1.0, 1.0, 1.0, 1.0, 0.0).is_none()).to_equal(true)
expect(elastic_grid3d(1, 1, 1, 1.0, 1.0, 0.0, 1.0, 0.0).is_none()).to_equal(true)
expect(elastic_grid3d(1, 1, 1, 1.0, 1.0, 1.0, 1.0, 0.5).is_none()).to_equal(true)
expect(elastic_grid3d(1, 1, 1, 1.0, 1.0, 1.0, 0.0 / 0.0, 0.0).is_none()).to_equal(true)
step("Nothing holds this block against a push")
val block = elastic_grid3d(2, 1, 1, 1.0, 1.0, 1.0, 1.0e6, 0.0).unwrap()
block.push_side(ELASTIC_X_HIGH, 0, 10.0)
expect(block.settle()).to_equal(false)
expect(block.lowest_frequency(1000.0).is_none()).to_equal(true)
expect(block.shift[0]).to_equal(0.0)
step("Corners, sides and axes that do not exist")
expect(block.hold(12, 0, 0.0) or block.hold(-1, 0, 0.0) or block.hold(0, 3, 0.0)).to_equal(false)
expect(block.hold_side(6, 0, 0.0) or block.push_side(-1, 0, 1.0) or block.push_side(1, 3, 1.0)).to_equal(false)
expect(block.stress(2, 0, 0).len()).to_equal(0)
step("Half of it is a hole: a load there has nowhere to go")
for axis in 0..3: block.hold_side(ELASTIC_X_LOW, axis, 0.0)
block.young[1] = 0.0
expect(block.settle()).to_equal(false)
step("Without that load the other half carries its own weight")
for d in 0..block.load.len(): block.load[d] = 0.0
block.add_weight(100.0, 9.81, 0.0, 0.0)
expect(block.settle()).to_equal(true)
expect(near(block.shift[3 * block.corner(1, 0, 0)], 4.905e-4, 1.0e-6)).to_equal(true)
expect(block.shift[3 * block.corner(2, 0, 0)]).to_equal(0.0)
expect(block.mises(1, 0, 0)).to_equal(0.0)
step("A number that is none")
block.load[3] = 0.0 / 0.0
expect(block.settle()).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 12 |
| Active scenarios | 12 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
