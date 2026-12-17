# HIR interpreter primitive `mut`/ref parameter copy-out

> Prevention spec for `stage2_default_interpreter_primitive_mut_ref_copyout_2026-12-14`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# HIR interpreter primitive `mut`/ref parameter copy-out

Prevention spec for `stage2_default_interpreter_primitive_mut_ref_copyout_2026-12-14`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/backend/interpreter_scalar_mut_copyout_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Prevention spec for `stage2_default_interpreter_primitive_mut_ref_copyout_2026-12-14`.
Verifies that both mutable parameter spellings (`mut param: T` and `param: mut T`)
publish scalar writes back to the caller local across direct calls, recursive
budgeted traversals, non-`i64` primitive scalars, and reordered named arguments,
while leaving plain value parameters unmutated.

## Scenarios

### HIR interpreter primitive mut/ref parameter copy-out

#### copies back scalar writes for both mut param: i64 and param: mut i64

- run direct scalar copy-out for both mutable spellings and plain control
   - Expected: smco_run(program) equals `int:0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        step("run direct scalar copy-out for both mutable spellings and plain control")
        val program = r"""fn consume_prefix(mut nodes_left: i64) -> i64:
    nodes_left = nodes_left - 1
    nodes_left

fn consume_type(nodes_left: mut i64) -> i64:
    nodes_left = nodes_left - 1
    nodes_left

fn consume_plain(nodes_left: i64) -> i64:
    nodes_left = nodes_left - 1
    nodes_left

fn main() -> i64:
    var b1 = 7
    val r1 = consume_prefix(b1)
    var b2 = 7
    val r2 = consume_type(b2)
    var b3 = 7
    val r3 = consume_plain(b3)
    if r1 != 6 or b1 != 6:
        return 1
    if r2 != 6 or b2 != 6:
        return 2
    if r3 != 6 or b3 != 7:
        return 3
    0
"""
        expect(smco_run(program)).to_equal("int:0")
```

</details>

#### propagates scalar budget decrements across sibling recursive calls

- verify seven-node binary tree consumes budget 7 and rejects budget 6
   - Expected: smco_run(program) equals `int:0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 37 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        step("verify seven-node binary tree consumes budget 7 and rejects budget 6")
        val program = r"""fn visit_type(depth: i64, nodes_left: mut i64) -> bool:
    if nodes_left <= 0:
        return false
    nodes_left = nodes_left - 1
    if depth == 0:
        return true
    if not visit_type(depth - 1, nodes_left):
        return false
    visit_type(depth - 1, nodes_left)

fn visit_prefix(depth: i64, mut nodes_left: i64) -> bool:
    if nodes_left <= 0:
        return false
    nodes_left = nodes_left - 1
    if depth == 0:
        return true
    if not visit_prefix(depth - 1, nodes_left):
        return false
    visit_prefix(depth - 1, nodes_left)

fn main() -> i64:
    var ok1 = 7
    if not visit_type(2, ok1) or ok1 != 0:
        return 1
    var fail1 = 6
    if visit_type(2, fail1) or fail1 != 0:
        return 2
    var ok2 = 7
    if not visit_prefix(2, ok2) or ok2 != 0:
        return 3
    var fail2 = 6
    if visit_prefix(2, fail2) or fail2 != 0:
        return 4
    0
"""
        expect(smco_run(program)).to_equal("int:0")
```

</details>

#### writes back bool, f64, text, and multiple scalar mut parameters

- verify non-i64 primitive scalars, early return, and multi-param scalar copy-out
   - Expected: smco_run(program) equals `int:0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 33 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
        step("verify non-i64 primitive scalars, early return, and multi-param scalar copy-out")
        val program = r"""fn flip(mut flag: bool, scale: mut f64, mut tag: text):
    flag = not flag
    scale = scale + 1.5
    tag = tag + "_ok"

fn spend_pair(mut left: i64, right: mut i64, amount: i64) -> i64:
    left = left - amount
    if left < 0:
        return 1
    right = right + amount
    0

fn main() -> i64:
    var flag = false
    var scale = 2.0
    var tag = "v1"
    flip(flag, scale, tag)
    if not flag:
        return 1
    if scale != 3.5:
        return 2
    if tag != "v1_ok":
        return 3
    var a = 7
    var b = 3
    if spend_pair(a, b, 2) != 0 or a != 5 or b != 5:
        return 4
    if spend_pair(a, b, 10) != 1 or a != -5 or b != 5:
        return 5
    0
"""
        expect(smco_run(program)).to_equal("int:0")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
