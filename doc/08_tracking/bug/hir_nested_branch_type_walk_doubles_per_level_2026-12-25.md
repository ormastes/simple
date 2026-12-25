# HIR lowering doubles its work at every nested value branch

- Status: open (fix written; full compiler build not repeated yet)

A value-position `if` nested in the `then` branch, or a `match` nested in an arm:

```simple
val r = if k != 1:
    if k != 2:
        ...              # 20 levels
    else: t.a
else: t.a
```

## Measured (macOS arm64, Stage 2 af9501dea642 from 6e1d0252d04)

| nesting | if in `then` | match in an arm |
|---|---|---|
| 6 | 20 s (almost all start-up) | 17 s |
| 12 | not run | 18 s |
| 18 | not run | stopped at 120 s |
| 20 | stopped at 120 s | not run |

`elif` chains and `else: if` chains of 20 levels are not affected.

In the Stage 2 compiler tests both workers of `compiler_cli_build` ran for 3.5 hours without
finishing a module and grew to 41 GB and 38 GB, almost all of it compressed or swapped. The
memory cap counts resident memory, so it did not stop them. A sample showed only
`binding_*_type` functions. The module was not identified.

## Cause

`binding_arm_type_v1` (added by cd5a1a17c99) called `binding_number_type_v1`, which walks the
arm, and then `binding_block_value_type` on the same arm.

## Fix

The arm is walked once; the generic-call part is `binding_generic_call_number_v1`.
Test: `test/01_unit/compiler/20.hir/nested_branch_type_single_walk_spec.spl` (24 levels;
does not finish in 4 minutes without the fix).
