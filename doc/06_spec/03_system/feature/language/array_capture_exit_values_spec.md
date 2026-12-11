# Array Capture Exit Values Specification

> Tests covering array capture by value (todo 1139).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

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

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var items = [7, 11]
var seen = 0
if items.len() == 2:
    val read = \: items[0]
    defer:
        seen = read()
    items[0] = 9
expect(seen).to_equal(7)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/03_system/feature/language/array_capture_exit_values_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering array capture by value (todo 1139).
- array capture by value (todo 1139)

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
