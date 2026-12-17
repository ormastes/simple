# Callback Field Explicit Call Owner Specification

> Tests covering explicit callback field call keeps the declared return owner.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Callback Field Explicit Call Owner Specification

## Scenarios

### explicit callback field call keeps the declared return owner

#### recovers the declared field signature for an untyped projected callee

<details>
<summary>Executable SSpec</summary>

Runnable source: 18 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfo_harness(cfo_type(HirTypeKind.Named(SymbolId(id: 7), [])))
var lowering = harness.lowering
val declared = lowering.receiver_declared_type(harness.callee)
expect(declared.?).to_equal(true)
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
val result = lowering.lower_call_with_value(harness.callee, [cfo_arg()], Some(projected))
expect(lowering.errors.len()).to_equal(0)
expect(lowering.struct_value_syms.get(result.id) ?? "").to_equal(harness.reply_key)
val retained = lowering.find_local_hir_type(result.id)
expect(retained.?).to_equal(true)
if val type_ = retained:
    var owner = -1
    match type_.kind:
        case HirTypeKind.Named(symbol, _): owner = symbol.id
        case _: ()
    expect(owner).to_equal(7)
```

</details>

#### keeps a scalar declared return without inventing a record owner

<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfo_harness(cfo_type(HirTypeKind.Bool))
var lowering = harness.lowering
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
val result = lowering.lower_call_with_value(harness.callee, [cfo_arg()], Some(projected))
expect(lowering.errors.len()).to_equal(0)
expect(lowering.struct_value_syms.contains(result.id)).to_equal(false)
val actual = lowering.local_mir_type_of(result)
expect(actual.?).to_equal(true)
if val type_ = actual:
    expect(type_.kind).to_equal(MirTypeKind.Bool)
```

</details>

#### still rejects an arity mismatch against the declared field signature

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfo_harness(cfo_type(HirTypeKind.Named(SymbolId(id: 7), [])))
var lowering = harness.lowering
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
lowering.lower_call_with_value(harness.callee, [], Some(projected))
expect(lowering.errors.len()).to_equal(1)
expect(lowering.errors[0].message).to_contain("argument count differs")
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/callback_field_explicit_call_owner_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering explicit callback field call keeps the declared return owner.
- explicit callback field call keeps the declared return owner

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
