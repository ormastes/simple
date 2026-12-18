# Const Generic Param Fail Closed Specification

> Tests covering HIR fail-closed rejection for const generic parameters.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Const Generic Param Fail Closed Specification

## Scenarios

### HIR fail-closed rejection for const generic parameters

#### rejects const generic params on free functions

- Lower fn bad<const N: usize>() -> i64 and inspect HIR diagnostics
   - Expected: messages_contain_text(errs, "const generic parameters are not supported: `const N`") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower fn bad<const N: usize>() -> i64 and inspect HIR diagnostics")
val errs = lower_errors_for_const_generic_probe(
    "fn bad<const N: usize>() -> i64:\n    0\n",
    "pkg/const_fn.spl",
    "pkg.const_fn"
)
expect(errs.len()).to_be_greater_than(0)
expect(messages_contain_text(errs, "const generic parameters are not supported: `const N`")).to_equal(true)
```

</details>

#### rejects const generic params on structs classes traits and impls

- Lower struct, class, trait, and impl headers carrying const N: usize
   - Expected: messages_contain_text(struct_errs, "const generic parameters are not supported: `const N`") is true
   - Expected: messages_contain_text(class_errs, "const generic parameters are not supported: `const K`") is true
   - Expected: messages_contain_text(trait_errs, "const generic parameters are not supported: `const M`") is true
   - Expected: messages_contain_text(impl_errs, "const generic parameters are not supported: `const P`") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower struct, class, trait, and impl headers carrying const N: usize")
val struct_errs = lower_errors_for_const_generic_probe(
    "struct FixedBuf<const N: usize>:\n    tag: i64\n",
    "pkg/const_struct.spl",
    "pkg.const_struct"
)
val class_errs = lower_errors_for_const_generic_probe(
    "class RingBox<const K: i64>:\n    tag: i64\n",
    "pkg/const_class.spl",
    "pkg.const_class"
)
val trait_errs = lower_errors_for_const_generic_probe(
    "trait ArrayLike<const M: usize>:\n    fn cap() -> i64\n",
    "pkg/const_trait.spl",
    "pkg.const_trait"
)
val impl_errs = lower_errors_for_const_generic_probe(
    "struct Target:\n    x: i64\nimpl<const P: usize> Target:\n    fn id() -> i64:\n        0\n",
    "pkg/const_impl.spl",
    "pkg.const_impl"
)
expect(messages_contain_text(struct_errs, "const generic parameters are not supported: `const N`")).to_equal(true)
expect(messages_contain_text(class_errs, "const generic parameters are not supported: `const K`")).to_equal(true)
expect(messages_contain_text(trait_errs, "const generic parameters are not supported: `const M`")).to_equal(true)
expect(messages_contain_text(impl_errs, "const generic parameters are not supported: `const P`")).to_equal(true)
```

</details>

#### rejects const generic params on type aliases

- Lower generic type alias carrying const N: usize
   - Expected: messages_contain_text(errs, "const generic parameters are not supported: `const N`") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower generic type alias carrying const N: usize")
val errs = lower_errors_for_const_generic_probe(
    "type ConstRow<const N: usize> = i64\n",
    "pkg/const_alias.spl",
    "pkg.const_alias"
)
expect(errs.len()).to_be_greater_than(0)
expect(messages_contain_text(errs, "const generic parameters are not supported: `const N`")).to_equal(true)
```

</details>

#### still lowers ordinary type parameters without false positives

- Lower a clean generic struct Pair<T> and check zero const-generic errors
   - Expected: errs.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a clean generic struct Pair<T> and check zero const-generic errors")
val errs = lower_errors_for_const_generic_probe(
    "struct Pair<T>:\n    first: T\n",
    "pkg/ok_generic.spl",
    "pkg.ok_generic"
)
expect(errs.len()).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/hir/const_generic_param_fail_closed_spec.spl` |
| Updated | 2026-12-18 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering HIR fail-closed rejection for const generic parameters.
- HIR fail-closed rejection for const generic parameters

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
