# Interpreter Text Rfind Specification

> Tests covering HIR interpreter text.rfind, HIR interpreter text.index_of with a start offset.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Interpreter Text Rfind Specification

## Scenarios

### HIR interpreter text.rfind

#### returns the last match offset like last_index_of

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(rf_run("fn main() -> i64:\n    \"a)b)\".rfind(\")\")\n")).to_equal("int:3")
expect(rf_run("fn main() -> i64:\n    \"a)b)\".last_index_of(\")\")\n")).to_equal("int:3")
```

</details>

#### returns -1 on a miss

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(rf_run("fn main() -> i64:\n    \"abc\".rfind(\")\")\n")).to_equal("int:-1")
```

</details>

#### agrees with last_index_of for an empty needle

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val rfind = rf_run("fn main() -> i64:\n    \"abc\".rfind(\"\")\n")
val last = rf_run("fn main() -> i64:\n    \"abc\".last_index_of(\"\")\n")
expect(rfind.starts_with("int:")).to_be(true)
expect(rfind).to_equal(last)
```

</details>

#### returns a byte offset after non-ASCII text

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# "é" is two UTF-8 bytes, so the last ")" in "é)x)" is at byte 4.
expect(rf_run("fn main() -> i64:\n    \"é)x)\".rfind(\")\")\n")).to_equal("int:4")
```

</details>

### HIR interpreter text.index_of with a start offset

#### runs the offset search in the backend interpreter

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(rf_run("fn main() -> i64:\n    val s = \"a|b|c\"\n    s.index_of(\"|\", 2)\n")).to_equal("int:3")
expect(rf_run("fn main() -> i64:\n    val s = \"éxé\"\n    s.index_of(\"é\", 1)\n")).to_equal("int:3")
expect(rf_run("fn main() -> i64:\n    val s = \"éxé\"\n    s.index_of(\"x\", 3)\n")).to_equal("int:-1")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/backend/interpreter_text_rfind_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering HIR interpreter text.rfind, HIR interpreter text.index_of with a start offset.
- HIR interpreter text.rfind
- HIR interpreter text.index_of with a start offset

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
