# Function Field Signature Authority Specification

> Tests covering function field declaration authority.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Function Field Signature Authority Specification

## Scenarios

### function field declaration authority

#### retains narrow parameters and boolean results through dot-field dispatch

<details>
<summary>Executable SSpec</summary>

Runnable source: 29 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val int_type = field_authority_type(HirTypeKind.Int(32, true))
val signature = field_authority_type(HirTypeKind.Function(
    [int_type], field_authority_type(HirTypeKind.Bool), []))
var lowering = field_authority_lowering(signature, "function-signature-v1\n")
val value = HirExpr(kind: HirExprKind.IntLit(7, nil), has_type_: true,
    type_: int_type, span: Span.empty())
val argument = HirCallArg(has_name: false, name: "", value: value, span: Span.empty())
val result = lowering.try_lower_function_field_call(field_authority_receiver(),
    field_authority_receiver_local(lowering), "callback", [argument])
expect(result.?).to_equal(true)
expect(lowering.errors.len()).to_equal(0)
if val local = result:
    val retained = lowering.find_local_hir_type(local.id)
    expect(retained.?).to_equal(true)
    if val type_ = retained:
        expect(type_.kind).to_equal(HirTypeKind.Bool)
var builder = lowering.builder
val function = builder.end_function()
var calls = 0
for block in function.blocks:
    for instruction in block.instructions:
        match instruction.kind:
            case MirInstKind.CallIndirect(_, _, arguments, declared):
                calls = calls + 1
                expect(declared.return_type.kind).to_equal(MirTypeKind.Bool)
                expect(declared.params.len()).to_equal(arguments.len())
                expect(declared.params[declared.params.len() - 1].kind).to_equal(MirTypeKind.I32)
            case _: ()
expect(calls).to_equal(2)
```

</details>

#### rejects a nested unresolved result before indirect emission

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val signature = field_authority_type(HirTypeKind.Function([],
    field_authority_type(HirTypeKind.Optional(field_authority_type(HirTypeKind.Error))), []))
var lowering = field_authority_lowering(signature, "function-signature-v1\n")
lowering.try_lower_function_field_call(field_authority_receiver(),
    field_authority_receiver_local(lowering), "callback", [])
expect(lowering.errors.len()).to_equal(1)
expect(field_authority_indirect_count(lowering)).to_equal(0)
```

</details>

#### rejects missing declaration proof before indirect emission

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val signature = field_authority_type(HirTypeKind.Function([],
    field_authority_type(HirTypeKind.Bool), []))
var lowering = field_authority_lowering(signature, "")
lowering.try_lower_function_field_call(field_authority_receiver(),
    field_authority_receiver_local(lowering), "callback", [])
expect(lowering.errors.len()).to_equal(1)
expect(field_authority_indirect_count(lowering)).to_equal(0)
```

</details>

#### rejects dot-field arity mismatch before indirect emission

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val signature = field_authority_type(HirTypeKind.Function(
    [field_authority_type(HirTypeKind.Int(32, true))], field_authority_type(HirTypeKind.Bool), []))
var lowering = field_authority_lowering(signature, "function-signature-v1\n")
lowering.try_lower_function_field_call(field_authority_receiver(),
    field_authority_receiver_local(lowering), "callback", [])
expect(lowering.errors.len()).to_equal(1)
expect(field_authority_indirect_count(lowering)).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/function_field_signature_authority_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering function field declaration authority.
- function field declaration authority

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
