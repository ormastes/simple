# Array Capture Exit Values Specification

> Tests covering array capture by value (todo 1139).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 9 | 9 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Array Capture Exit Values Specification

## Scenarios

### array capture by value (todo 1139)

#### keeps the creation value across an early return

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(capture_on_return()).to_equal(7)
```

</details>

#### keeps the enclosing snapshot across continue and break

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var items = [7, 11]
var total = 0
var i = 0
while i < 3:
    val read = \: items[0]
    items[0] = i
    i = i + 1
    if i == 1:
        total = total + read()
        continue
    total = total + read()
    break
expect(i).to_equal(2)
expect(total).to_equal(7)
```

</details>

#### reads the original element when called from another closure

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var items = [7, 11]
val read = \: items[0]
items[0] = 99
val indirect = \: read()
expect(indirect()).to_equal(7)
```

</details>

#### reads the creation value when defer calls the closure at block exit

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(capture_on_defer()).to_equal(7)
```

</details>

#### starts every mutating call from the captured array

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var items = [7, 11]
val length_after_push = \: items.push(5).len()
expect(length_after_push()).to_equal(3)
expect(length_after_push()).to_equal(3)
expect(items.len()).to_equal(2)
```

</details>

#### preserves each returned length across subsequent caller pushes

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var items = [7, 11]
val older = save_length(items)
items.push(5)
val newer = save_length(items)
items.push(8)
expect(older()).to_equal(2)
expect(newer()).to_equal(3)
expect(items.len()).to_equal(4)
```

</details>

#### keeps a returned reader callable through a second closure

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val items = [7, 11]
val read = save_length(items)
val alias = read
val indirect = \: alias()
expect(read()).to_equal(2)
expect(indirect()).to_equal(2)
```

</details>

#### reads the saved integer literal from either end after a caller write

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(indexed_sum_after_write()).to_equal(18)
```

</details>

#### keeps a returned source array alive with its caller writes

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val items = published_index_source()
expect(items[0]).to_equal(21)
expect(items[1]).to_equal(11)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/feature/language/array_capture_exit_values_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering array capture by value (todo 1139).
- array capture by value (todo 1139)

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 9 |
| Active scenarios | 9 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
