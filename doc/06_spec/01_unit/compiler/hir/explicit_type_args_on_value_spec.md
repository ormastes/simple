# Explicit Type Arguments On A Value

> `IDENT<types>(` stays ONE deterministic parse rule: a generic call. A comparison chain such as `a < xs[i] > (c)` therefore parses as a generic call on `a`. Explicit type arguments on a callee that is a value (local, parameter, constant or field) are a compile error in every lane, with a hint naming the chain rewrite. Before, the seed warned `[T]` and returned `false` for `a < xs[i] > (c)`, and printed `1` for `a < b > (c)`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 10 | 10 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Explicit Type Arguments On A Value

`IDENT<types>(` stays ONE deterministic parse rule: a generic call. A comparison chain such as `a < xs[i] > (c)` therefore parses as a generic call on `a`. Explicit type arguments on a callee that is a value (local, parameter, constant or field) are a compile error in every lane, with a hint naming the chain rewrite. Before, the seed warned `[T]` and returned `false` for `a < xs[i] > (c)`, and printed `1` for `a < b > (c)`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/hir/explicit_type_args_on_value_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`IDENT<types>(` stays ONE deterministic parse rule: a generic call. A
comparison chain such as `a < xs[i] > (c)` therefore parses as a generic call
on `a`. Explicit type arguments on a callee that is a value (local, parameter,
constant or field) are a compile error in every lane, with a hint naming the
chain rewrite. Before, the seed warned `[T]` and returned `false` for
`a < xs[i] > (c)`, and printed `1` for `a < b > (c)`.

Seed lanes here: HIR `lower_call` and value-position GenericInst, and the
interpreter. The pure lane is covered by `explicit_type_args_on_value_pure_spec.spl`.

## Scenarios

### explicit type arguments on a value (seed)

#### rejects a < xs[i] > (c) on the JIT and interpreter lanes

- no more `[T]` warning plus a silent false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("no more `[T]` warning plus a silent false")
expect_rejected("type_args_chain_index.spl", "default")
expect_rejected("type_args_chain_index.spl", "interpret")
```

</details>

#### rejects a < b > (c) on the JIT and interpreter lanes

- no more silent `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("no more silent `1`")
expect_rejected("type_args_chain_ident.spl", "default")
expect_rejected("type_args_chain_ident.spl", "interpret")
```

</details>

#### refuses x.m(a < Tab[i], b > (c)) on the JIT and interpreter lanes

- the method-argument form from the bug row: the seed parser already refuses it
   - Expected: code == 0 is false
   - Expected: out does not contain `result=`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("the method-argument form from the bug row: the seed parser already refuses it")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("type_args_chain_method_arg.spl", mode)
    expect(code == 0).to_equal(false)
    expect(out.contains("result=")).to_equal(false)
```

</details>

#### still runs explicit type arguments on a generic function

- negative control
   - Expected: code equals `0`
   - Expected: icode equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("negative control")
val (code, out) = run_fixture("type_args_generic_ok.spl", "default")
expect(out).to_contain("result=7 true")
expect(code).to_equal(0)
val (icode, iout) = run_fixture("type_args_generic_ok.spl", "interpret")
expect(iout).to_contain("result=7 true")
expect(icode).to_equal(0)
```

</details>

#### still runs explicit type arguments on a generic constructor

- negative control: generic struct and enum variant constructors
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("negative control: generic struct and enum variant constructors")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("type_args_generic_ctor_ok.spl", mode)
    expect(out).to_contain("result=3 4")
    expect(code).to_equal(0)
```

</details>

#### keeps the `[T]` warning on a genuine generic call

- owner 12-11: warn; suppressed only where the call becomes E1003
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("owner 12-11: warn; suppressed only where the call becomes E1003")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("type_args_generic_bracket_warns.spl", mode)
    expect(out).to_contain("Deprecated syntax for type parameters")
    expect(out).to_contain("result=7")
    expect(code).to_equal(0)
```

</details>

#### rejects explicit type arguments on a declared non-generic function

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
for mode in ["default", "interpret"]:
    expect_e1003("type_args_nongeneric_fn.spl", mode, "explicit type arguments on `plain`")
```

</details>

#### accepts explicit type arguments on a generic extern function

- the compiler's own value_access.spl calls rt_tuple_get<T>; refusing it stops every full build


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("the compiler's own value_access.spl calls rt_tuple_get<T>; refusing it stops every full build")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("type_args_generic_extern.spl", mode)
    expect(out).to_contain("result=true")
    expect(code).to_equal(0)
```

</details>

#### rejects explicit type arguments on a non-scalar local in both lanes

- a lambda local; the interpreter used to check scalar and array locals only


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("a lambda local; the interpreter used to check scalar and array locals only")
for mode in ["default", "interpret"]:
    expect_e1003("type_args_lambda_local.spl", mode, "explicit type arguments on `f`")
```

</details>

#### rejects a type argument that names a value

<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
for mode in ["default", "interpret"]:
    expect_e1003("type_args_value_arg.spl", mode, "type argument `n` names a value, not a type")
```

</details>

#### runs a generic function declared inside another function

- invoke the local generic declaration with an explicit type argument
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-UNIT
step("invoke the local generic declaration with an explicit type argument")
for mode in ["default", "interpret"]:
    val (code, out) = run_fixture("type_args_nested_generic.spl", mode)
    expect(out).to_contain("result=5")
    expect(code).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 11 |
| Active scenarios | 11 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
