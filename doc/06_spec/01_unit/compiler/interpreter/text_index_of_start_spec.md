# Text Index Of Start Specification

> Tests covering interpreter text.index_of start offset.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Text Index Of Start Specification

## Scenarios

### interpreter text.index_of start offset

#### searches from the requested position

- searches from the requested position
   - Expected: value.index_of("\n") equals `1`
   - Expected: value.index_of("x") equals `-1`
   - Expected: value.index_of("\n", 0) equals `1`
   - Expected: value.index_of("\n", 2) equals `3`
   - Expected: value.index_of("\n", 4) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("searches from the requested position")
val value = "a\nb\nc"
expect(value.index_of("\n")).to_equal(1)
expect(value.index_of("x")).to_equal(-1)
expect(value.index_of("\n", 0)).to_equal(1)
expect(value.index_of("\n", 2)).to_equal(3)
expect(value.index_of("\n", 4)).to_equal(-1)
```

</details>

#### uses byte offsets and clamps the start for empty needles

- search from a byte within a multibyte character
   - Expected: value.index_of("x", 1) equals `2`
   - Expected: value.index_of("é", 1) equals `3`
   - Expected: value.index_of("é", -4) equals `0`
   - Expected: value.index_of("x", 8) equals `-1`
   - Expected: value.index_of("", 1) equals `1`
   - Expected: value.index_of("", 8) equals `5`
   - Expected: value.index_of("", -4) equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("search from a byte within a multibyte character")
val value = "éxé"
expect(value.index_of("x", 1)).to_equal(2)
expect(value.index_of("é", 1)).to_equal(3)
expect(value.index_of("é", -4)).to_equal(0)
expect(value.index_of("x", 8)).to_equal(-1)
expect(value.index_of("", 1)).to_equal(1)
expect(value.index_of("", 8)).to_equal(5)
expect(value.index_of("", -4)).to_equal(0)
```

</details>

#### preserves one-argument text and array searches

- search repeated values using the original one-argument overloads
   - Expected: "ababa".index_of("ba") equals `1`
   - Expected: elements.index_of(7) equals `0`
   - Expected: elements.index_of(20) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("search repeated values using the original one-argument overloads")
expect("ababa".index_of("ba")).to_equal(1)
val elements = [7, 11, 7]
expect(elements.index_of(7)).to_equal(0)
expect(elements.index_of(20)).to_equal(-1)
```

</details>

#### evaluates and forwards the second argument in the active owner

- evaluates and forwards the second argument in the active owner


<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-COMPILER
step("evaluates and forwards the second argument in the active owner")
val source = rt_file_read_text("src/compiler/10.frontend/core/interpreter/_EvalOps/access_literal_assign_eval.spl") ?? ""
val branch_start = source.index_of("if method_name == \"index_of\" or method_name == \"find\"")
expect(branch_start).to_be_greater_than(-1)
val branch = source.substring(branch_start, source.len())
val needle_pos = branch.index_of("val needle_val = eval_expr(arg_eids[0])")
val needle_error_pos = branch.index_of("if eval_post_call_trap_active(): return -1", needle_pos)
val start_pos = branch.index_of("val start_val = eval_expr(arg_eids[1])")
val start_error_pos = branch.index_of("if eval_post_call_trap_active(): return -1", start_pos)
val two_arg_pos = branch.index_of("val_make_int(s.index_of(needle, val_get_int(start_val)))")
val one_arg_pos = branch.index_of("val_make_int(s.index_of(needle))")

expect(needle_error_pos).to_be_greater_than(needle_pos)
expect(start_pos).to_be_greater_than(needle_error_pos)
expect(start_error_pos).to_be_greater_than(start_pos)
expect(two_arg_pos).to_be_greater_than(start_error_pos)
expect(one_arg_pos).to_be_greater_than(two_arg_pos)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/interpreter/text_index_of_start_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering interpreter text.index_of start offset.
- interpreter text.index_of start offset

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
