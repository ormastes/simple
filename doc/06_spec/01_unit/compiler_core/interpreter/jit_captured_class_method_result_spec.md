# Jit Captured Class Method Result Specification

> Tests covering JIT dispatch on a closure-captured class.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Jit Captured Class Method Result Specification

## Scenarios

### JIT dispatch on a closure-captured class

#### preserves the class method through inlined and indirect calls

- Return all three bytes from the authored substring method
   - Expected: captured_result(owner) equals `3`
   - Expected: indirect_result(owner) equals `6`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Return all three bytes from the authored substring method")
val owner = SliceOwner(value: "x" + "yz")
expect(captured_result(owner)).to_equal(3)
expect(indirect_result(owner)).to_equal(6)
```

</details>

#### dispatches the text builtin and preserves array and integer captures

- Slice a captured three-byte text from offset one
   - Expected: captured_builtin("x" + "yz") equals `2`
- Add array length and integer offset to the authored result length
   - Expected: mixed_captures(owner, [10, 20], 4) equals `9`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Slice a captured three-byte text from offset one")
expect(captured_builtin("x" + "yz")).to_equal(2)
step("Add array length and integer offset to the authored result length")
val owner = SliceOwner(value: "x" + "yz")
expect(mixed_captures(owner, [10, 20], 4)).to_equal(9)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler_core/interpreter/jit_captured_class_method_result_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering JIT dispatch on a closure-captured class.
- JIT dispatch on a closure-captured class

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
