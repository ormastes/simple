# Bidir Check Specification

> Tests covering synthesize_expr, check_expr, infer_expr_bidir, check_subsumes, lambda inference with bidirectional.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 21 | 21 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Bidir Check Specification

## Scenarios

### synthesize_expr

#### synthesizes integer literal type

- synthesizes integer literal type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(synth(BidirHirExpr.int_lit(42))).to_equal("i64")
```

</details>

#### synthesizes boolean literal type

- synthesizes boolean literal type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(synth(BidirHirExpr.bool_lit(true))).to_equal("bool")
```

</details>

#### synthesizes string literal type

- synthesizes string literal type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(synth(BidirHirExpr.text_lit("hello"))).to_equal("text")
```

</details>

#### synthesizes array literal type

- synthesizes array literal type

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val arr = BidirHirExpr.array([BidirHirExpr.int_lit(1), BidirHirExpr.int_lit(2), BidirHirExpr.int_lit(3)])
expect(synth(arr)).to_equal("[i64]")
```

</details>

#### synthesizes lambda with inferred params

- synthesizes lambda with inferred params

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Without an expected type every param gets its own fresh type var.
var infer = TypeInferencer.empty()
val lam = BidirHirExpr.lambda(["x", "y"], BidirHirExpr.int_lit(1))
val ty = infer.infer_expr(lam, BidirInferMode.Synthesize)
expect(ty.to_string()).to_equal("fn(T0, T1) -> i64")
expect(infer.next_var_id).to_equal(2)
```

</details>

### check_expr

#### checks literal against matching type

- checks literal against matching type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(check_against(BidirHirExpr.int_lit(42), BidirHirType.Int)).to_equal("i64")
```

</details>

#### rejects literal against mismatched type

- rejects literal against mismatched type

<details>
<summary>Executable SSpec</summary>

Runnable source: 1 line folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(check_against(BidirHirExpr.int_lit(42), BidirHirType.Text)).to_equal("()")
```

</details>

#### propagates function type into lambda params

- propagates function type into lambda params

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# check(\x: 1, fn(i64) -> i64) takes x: i64 from the expected type and
# allocates no fresh type variable; synthesis of the same lambda does.
var infer = TypeInferencer.empty()
val lam = BidirHirExpr.lambda(["x"], BidirHirExpr.int_lit(1))
val ty = infer.infer_expr(lam, BidirInferMode.Check(fn_i64_to_i64()))
expect(ty.to_string()).to_equal("fn(i64) -> i64")
expect(infer.next_var_id).to_equal(0)
expect(synth(lam)).to_equal("fn(T0) -> i64")
```

</details>

#### rejects lambda with wrong arity

- rejects lambda with wrong arity

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val lam = BidirHirExpr.lambda(["x", "y"], BidirHirExpr.int_lit(0))
expect(check_against(lam, fn_i64_to_i64())).to_equal("()")
```

</details>

#### handles nested lambdas with expected type

- handles nested lambdas with expected type

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# check(\f: \x: 0, fn(fn(i64) -> i64) -> fn(i64) -> i64)
val outer_ty = BidirHirType.Function(params: [fn_i64_to_i64()], ret: fn_i64_to_i64())
val nested = BidirHirExpr.lambda(["f"], BidirHirExpr.lambda(["x"], BidirHirExpr.int_lit(0)))
var infer = TypeInferencer.empty()
val ty = infer.infer_expr(nested, BidirInferMode.Check(outer_ty))
expect(ty.to_string()).to_equal("fn(fn(i64) -> i64) -> fn(i64) -> i64")
expect(infer.next_var_id).to_equal(0)
```

</details>

#### integer arithmetic precedence

- integer arithmetic precedence

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: integer arithmetic precedence")
# @req: REQ-COMPILER-TYPE_INFERENCE-001
expect(2 + 3 * 4).to_equal(14)  # oracle: * binds tighter than +
expect(10 - 2 * 3).to_equal(4)  # oracle: multiplication precedes subtraction
expect((2 + 3) * 4).to_equal(20)  # oracle: parentheses force additive group first
```

</details>

### infer_expr_bidir

#### dispatches to synthesize in Synthesize mode

- dispatches to synthesize in Synthesize mode

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var infer = TypeInferencer.empty()
val ty = infer.infer_expr(BidirHirExpr.bool_lit(true), BidirInferMode.Synthesize)
expect(ty.to_string()).to_equal("bool")
```

</details>

#### dispatches to check in Check mode

- dispatches to check in Check mode

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# A bool literal synthesizes `bool`; in Check(i64) mode the checker runs
# and rejects it, so the result is `()` rather than `bool`.
expect(check_against(BidirHirExpr.bool_lit(true), BidirHirType.Int)).to_equal("()")
expect(check_against(BidirHirExpr.int_lit(42), BidirHirType.Int)).to_equal("i64")
```

</details>

#### returns expected type after successful check

- returns expected type after successful check

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val lam = BidirHirExpr.lambda(["x"], BidirHirExpr.var("x"))
expect(check_against(lam, fn_i64_to_i64())).to_equal("fn(i64) -> i64")
```

</details>

#### propagates error from failed check

- propagates error from failed check

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(check_against(BidirHirExpr.int_lit(42), BidirHirType.Text)).to_equal("()")
val pair = BidirHirExpr.tuple([BidirHirExpr.int_lit(1), BidirHirExpr.int_lit(2)])
val triple_ty = BidirHirType.Tuple(elems: [BidirHirType.Int, BidirHirType.Int, BidirHirType.Int])
expect(check_against(pair, triple_ty)).to_equal("()")
```

</details>

### check_subsumes

#### accepts identical types

- accepts identical types

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var infer = TypeInferencer.empty()
expect(infer.subsume(BidirHirType.Int, BidirHirType.Int)).to_equal(true)
expect(infer.subsume(fn_i64_to_i64(), fn_i64_to_i64())).to_equal(true)
```

</details>

#### accepts identical type variables

- accepts identical type variables

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# Unifying a variable with a concrete type is not implemented yet
# (subsume is structural equality "for now"); see
# bidir_inferencer_discards_failed_subchecks_2026-12-15.
var infer = TypeInferencer.empty()
expect(infer.subsume(BidirHirType.Var(id: 3), BidirHirType.Var(id: 3))).to_equal(true)
val arr_var = BidirHirType.Array(elem: BidirHirType.Var(id: 0))
expect(infer.subsume(arr_var, BidirHirType.Array(elem: BidirHirType.Var(id: 0)))).to_equal(true)
```

</details>

#### rejects incompatible types

- rejects incompatible types

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var infer = TypeInferencer.empty()
expect(infer.subsume(BidirHirType.Int, BidirHirType.Text)).to_equal(false)
val fn2 = BidirHirType.Function(params: [BidirHirType.Int, BidirHirType.Int], ret: BidirHirType.Int)
expect(infer.subsume(fn_i64_to_i64(), fn2)).to_equal(false)
```

</details>

### lambda inference with bidirectional

#### infers lambda param from assignment context

- infers lambda param from assignment context

<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# val double: fn(i64) -> i64 = \x: 0 ; then synthesize \z: 0
# The annotated value is checked (no fresh var), so the body lambda
# gets T0. Without the annotation the value would consume T0 first.
val value = BidirHirExpr.lambda(["x"], BidirHirExpr.int_lit(0))
val body = BidirHirExpr.lambda(["z"], BidirHirExpr.int_lit(0))
val annotated = BidirHirExpr.let_bind("double", BidirOption.Some(fn_i64_to_i64()), value, body)
expect(synth(annotated)).to_equal("fn(T0) -> i64")
val unannotated = BidirHirExpr.let_bind("double", BidirOption.None_, value, body)
expect(synth(unannotated)).to_equal("fn(T1) -> i64")
```

</details>

#### infers lambda param from return position

- infers lambda param from return position

<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# fn make_adder() -> fn(i64) -> i64: \x: 1
val lam = BidirHirExpr.lambda(["x"], BidirHirExpr.int_lit(1))
val annotated = BidirHirFunction.create("make_adder", [], [], BidirOption.Some(fn_i64_to_i64()), lam)
var infer = TypeInferencer.empty()
expect(infer.infer_function(annotated).to_string()).to_equal("fn() -> fn(i64) -> i64")
expect(infer.next_var_id).to_equal(0)
val bare = BidirHirFunction.create("make_adder", [], [], BidirOption.None_, lam)
var infer2 = TypeInferencer.empty()
expect(infer2.infer_function(bare).to_string()).to_equal("fn() -> fn(T0) -> i64")
expect(infer2.next_var_id).to_equal(1)
```

</details>

#### chains bidirectional inference through multiple lambdas

- chains bidirectional inference through multiple lambdas

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# (\x: 1, \y: 2) checked against (fn(i64) -> i64, fn(i64) -> i64):
# both lambdas take their params from context, no fresh vars.
val pair = BidirHirExpr.tuple([
    BidirHirExpr.lambda(["x"], BidirHirExpr.int_lit(1)),
    BidirHirExpr.lambda(["y"], BidirHirExpr.int_lit(2))
])
val expected = BidirHirType.Tuple(elems: [fn_i64_to_i64(), fn_i64_to_i64()])
var infer = TypeInferencer.empty()
val ty = infer.infer_expr(pair, BidirInferMode.Check(expected))
expect(ty.to_string()).to_equal("(fn(i64) -> i64, fn(i64) -> i64)")
expect(infer.next_var_id).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/type_inference/bidir_check_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering synthesize_expr, check_expr, infer_expr_bidir, check_subsumes, lambda inference with bidirectional.
- synthesize_expr
- check_expr
- infer_expr_bidir
- check_subsumes
- lambda inference with bidirectional

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 21 |
| Active scenarios | 21 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-COMPILER-TYPE_INFERENCE-001`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Synced SPipe manual for source `19b87cf1c2d67990d4759516680cc6da63e698c453e41145cbd55bfc80c24999`.

Source SHA-256: `19b87cf1c2d67990d4759516680cc6da63e698c453e41145cbd55bfc80c24999`.
<!-- sspec-maintain:provenance:end -->
