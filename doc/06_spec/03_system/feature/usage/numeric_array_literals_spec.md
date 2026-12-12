# Numeric array literals

> An array literal whose statically numeric elements include both integers and floats takes a common floating element type. Reading a widened integer and searching for its original value must agree across execution modes. Explicitly erased elements retain their original kinds. Function parameters without a static numeric element type retain their declared behavior across invocations.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Numeric array literals

An array literal whose statically numeric elements include both integers and floats takes a common floating element type. Reading a widened integer and searching for its original value must agree across execution modes. Explicitly erased elements retain their original kinds. Function parameters without a static numeric element type retain their declared behavior across invocations.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | REQ-1144 |
| Category | Language Features |
| Status | Active |
| Requirements | doc/08_tracking/todo/todo_db.sdn |
| Plan | N/A |
| Design | doc/05_design/language/type_system/no_any_inference_generics.md |
| Research | N/A |
| Source | `test/03_system/feature/usage/numeric_array_literals_spec.spl` |
| Updated | 2026-12-12 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

An array literal whose statically numeric elements include both integers
and floats takes a common floating element type. Reading a widened integer
and searching for its original value must agree across execution modes.
Explicitly erased elements retain their original kinds. Function parameters
without a static numeric element type retain their declared behavior across
invocations.

## Examples

`[1, 2.5][0] == 1` evaluates to true. In a floating array containing
9007199254740992, searching for 9007199254740993 must fail because no f64
represents that integer exactly. An explicit [f32] uses its own precision.

## Scenarios

### REQ-1144 numeric array literal storage and lookup

#### joins statically numeric elements in either order

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val left = [1, 2.5, 4, 0.5]
val right = [0.5, 4, 2.5, 1]
expect(left[1] == 2.5).to_equal(true)
expect(right[1] == 4).to_equal(true)
expect(left[0] + right[0] == 1.5).to_equal(true)
val result = [1, mixed_add_float(2)]
expect(result[0] + result[1] == 3.0).to_equal(true)
val reading = MixedArrayReading(measurement: 0.25)
val method_result = [1, reading.read()]
expect(mixed_tagged_match(method_result[0], 1.0)).to_equal(true)
```

</details>

#### coerces writes to a declared floating array

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var values: [f64] = [1, 2]
values.push(3)
values[0] = 4
expect(values[0] + values[1] + values[2] == 9.0).to_equal(true)
values = [2, 3]
expect(values[1] == 3.0).to_equal(true)
expect(mixed_store_numeric(-3) == -6.0).to_equal(true)
expect(mixed_store_numeric(2.5) == 5.0).to_equal(true)
expect(mixed_set_numeric(255u8) == 255.0).to_equal(true)
val inserted = mixed_insert_numeric(-3)
expect(mixed_tagged_match(inserted[0], -3.0)).to_equal(true)
val extended = mixed_extend_numeric([-2, 2.25])
expect(extended.len()).to_equal(3)
expect(mixed_tagged_match(extended[1], -2.0)).to_equal(true)
val temp_inserted = mixed_insert_temporary(3)
expect(mixed_tagged_match(temp_inserted[0], 3.0)).to_equal(true)
val temp_extended = mixed_extend_temporary([4])
expect(mixed_tagged_match(temp_extended[1], 4.0)).to_equal(true)
```

</details>

#### compares numeric elements and integer needles exactly

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val values = [0, 0.5, 1]
expect(values.contains(1)).to_equal(true)
expect(values.contains(3)).to_equal(false)
expect(1 in values).to_equal(true)
expect(2 not in values).to_equal(true)
expect(values.index_of(1)).to_equal(2)
expect([1, 2.5][0] == 1).to_equal(true)
expect(1 != [0.5, 1][0]).to_equal(true)
val large = [9007199254740992.0, -0.0]
expect(mixed_lookup(large, 9007199254740992)).to_equal(0)
expect(mixed_lookup(large, 9007199254740993)).to_equal(-1)
expect(mixed_lookup(large, 0)).to_equal(1)
expect(large[0] == 9007199254740993).to_equal(false)
expect(values.contains(-1)).to_equal(false)
```

</details>

#### preserves explicit erased elements and open function parameters

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val explicit: [any] = [9007199254740993, 0.5]
expect(mixed_tagged_match(explicit[0], 9007199254740993)).to_equal(true)
expect(mixed_tagged_match(explicit[0], 9007199254740992.0)).to_equal(false)
val open = mixed_untyped_array(1, 2.5)
expect(mixed_tagged_match(open[0], 1)).to_equal(true)
expect(mixed_tagged_match(open[0], 1.0)).to_equal(false)
```

</details>

#### uses boxed storage when a float and an erased value appear together

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tail = mixed_unknown_tail(1)
val head = mixed_unknown_head(1)
expect(mixed_tagged_match(tail[1], 1)).to_equal(true)
expect(mixed_tagged_match(tail[1], 1.0)).to_equal(false)
expect(mixed_tagged_match(head[0], 1)).to_equal(true)
expect(mixed_take_erased(values: [1, 0.5], flag: true)).to_equal(true)
```

</details>

#### uses f32 precision on both storage and lookup

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val small: [f32] = [16777216, 1]
expect(small.contains(16777216)).to_equal(true)
expect(small.contains(16777217)).to_equal(false)
val words: [i64] = [16777217, -3]
var rounded: [f32] = [0.5]
rounded.extend(words)
expect(rounded.len()).to_equal(3)
expect(rounded[1] == 16777216).to_equal(true)
expect(rounded[2] == -3).to_equal(true)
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


## Related Documentation

- **Requirements:** `doc/08_tracking/todo/todo_db.sdn`
- **Design:** `doc/05_design/language/type_system/no_any_inference_generics.md`


</details>
