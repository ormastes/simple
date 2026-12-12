# Typed callable slots

> A function used in a concrete callable slot must keep the parameter and result types of that slot.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Typed callable slots

A function used in a concrete callable slot must keep the parameter and result types of that slot.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/compiler/feature/typed_callable_slots_spec.spl` |
| Updated | 2026-12-12 |
| Generator | `simple spipe-docgen` (Simple) |

A function used in a concrete callable slot must keep the parameter and result types of that slot.

## Scenarios

### Typed callable slots

#### uses the result inferred for a named function in a typed local

- Assign the named function to the local and call it with a fractional value
   - Expected: transform(2.75) equals `5.5`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-1145
step("Assign the named function to the local and call it with a fractional value")
var transform: fn(f64) -> f64 = \value: value
transform = inferred_double
expect(transform(2.75)).to_equal(5.5)
```

</details>

#### binds a lambda alias to an array-producing function parameter

- Pass the alias to a function that reads both returned elements
   - Expected: evaluate_pair(alias, 1.75) equals `3.5`
- Call the original lambda using its declared parameter name
   - Expected: next[1] equals `4.25`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-1146
step("Pass the alias to a function that reads both returned elements")
val pair = \value: [value, value]
val alias = pair
expect(evaluate_pair(alias, 1.75)).to_equal(3.5)
step("Call the original lambda using its declared parameter name")
val next = pair(value: 4.25)
expect(next[1]).to_equal(4.25)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
