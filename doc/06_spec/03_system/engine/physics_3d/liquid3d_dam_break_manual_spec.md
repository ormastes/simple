# liquid3d_dam_break_manual_spec

> How far `Liquid3D` can be trusted when water breaks out: a gate that opens, a tank that

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# liquid3d_dam_break_manual_spec

How far `Liquid3D` can be trusted when water breaks out: a gate that opens, a tank that

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/engine/physics_3d/liquid3d_dam_break_manual_spec.spl` |
| Updated | 2027-01-02 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

How far `Liquid3D` can be trusted when water breaks out: a gate that opens, a tank that
bursts. Written for people who need to know the error before they use a number.

## Operator workflow

Read how to set up a liquid in `liquid3d_manual_spec`. Use at least 10 particles across the
width of the water, and repeat with 20.

## How far to trust it

Against the measured collapse of water columns 57 mm wide (Martin and Moyce 1952, tables 1, 2
and 6), with 10, 20 and 40 particles across the width:

| Column | Time to reach | Measured | 10 | 20 | 40 |
|---|---|---|---|---|---|
| 114 mm high | front at 3 widths | 2.51 | 2.58 | 2.56 | 2.56 |
| | front at 10 widths | 6.83 | 7.36 | 6.88 | 6.71 |
| | half the height | 2.00 | 1.98 | 2.02 | 2.02 |
| | a ninth of the height | 5.25 | 4.92 | 5.16 | 5.54 |
| 57 mm high | front at 3 widths | 1.93 | 2.06 | 1.90 | 1.87 |
| | front at 10 widths | 6.70 | 7.50 | 6.31 | 5.77 |
| | 0.44 of the height | 2.57 | 2.36 | 2.54 | 2.58 |
| | a ninth of the height | 6.29 | 4.32 | 5.56 | 6.62 |

Heights are in units of time of sqrt(width / g). Fronts are in the unit of the paper, which is
shorter: sqrt(width / g) divided by sqrt(height / width). The clock of the fronts is set as in
the paper, to 1.19 (114 mm) or 0.80 (57 mm) when the front passes 1.44 widths. For the tall
column that moves the computed times by 0.10 to 0.27; the gate of the experiment took time to open.

What to expect:
- Up to 3 widths and down to half the height: within 7%, or 11% with 10 particles.
- The last thin layer needs 20 particles or more: with 10 the low column is down to a ninth a
  third too early.
- The thin front of the low column runs too fast far out, and faster with finer particles: 14%
  at 40, and it has not settled there. The floor here has no friction, which explains part of it:
  in the paper a column twice as large, where friction counts for less, is there at 6.32.

## Compatibility and limitations

Compared are only the front and the height of the column, for flat liquids that start at rest. Forces
of the water on a wall it hits, and friction, are not compared with measurements.

## Verification guidance and troubleshooting

To be quick, the test runs the taller column with only 6 particles across and allows 7%. The
numbers in the table come from a longer tank with the viscosity of water; the finest takes
minutes. The low column has no test of its own.

## Scenarios

### A water column that breaks down

#### collapses as fast as the water columns of Martin and Moyce

- Set free a column 57.15 mm wide and twice as high, and watch its front and its height
   - Expected: water.advance(0.02 * unit) is true
- The front passes 2.11, 3 and 5 widths within 7% of the measured times 1.83, 2.51 and 4.02
- The column sinks to 0.89, 0.67, 0.5 and 0.33 of its height within 6% of 0.77, 1.46, 2.0 and 2.7


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Set free a column 57.15 mm wide and twice as high, and watch its front and its height")
val a = 0.05715
val unit = math_sqrt(a / 9.81)
val water = Liquid3D.create(a / 6.0, 1000.0, 1.5, true).unwrap()
val _ = water.add_tank([0.0, 0.0, 0.0], [5.5 * a, 2.5 * a, 0.0])
val _ = water.fill([0.0, 0.0, 0.0], [a, 2.0 * a, 0.0])
var fronts = [1.0]
var heights = [1.0]
while heights.len() < 160:
    expect(water.advance(0.02 * unit)).to_equal(true)
    var front = 0.0
    for i in 0..water.count:
        if water.body[i] < 0 and water.pos_x[i] > front: front = water.pos_x[i]
    fronts.push((front + a / 12.0) / a)
    heights.push((water.surface_at(a / 6.0, 0.0) ?? 0.0) / (2.0 * a))
step("The front passes 2.11, 3 and 5 widths within 7% of the measured times 1.83, 2.51 and 4.02")
val start = 1.19 - time_of(fronts, 1.44) * math_sqrt(2.0)
for pair in [[2.11, 1.83], [3.0, 2.51], [5.0, 4.02]]:
    expect(math_abs(time_of(fronts, pair[0]) * math_sqrt(2.0) + start - pair[1])).to_be_less_than(0.07 * pair[1])
step("The column sinks to 0.89, 0.67, 0.5 and 0.33 of its height within 6% of 0.77, 1.46, 2.0 and 2.7")
for pair in [[0.89, 0.77], [0.67, 1.46], [0.5, 2.0], [0.33, 2.7]]:
    expect(math_abs(time_of(heights, pair[0]) - pair[1])).to_be_less_than(0.06 * pair[1])
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
