# Callback Field Declared Signature Generalization Specification

> Tests covering declared callback field signature generalization.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Callback Field Declared Signature Generalization Specification

## Scenarios

### declared callback field signature generalization

#### overrides an erased scalar type on the projected callee with the declared signature

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfg_harness()
var lowering = harness.lowering
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
lowering.remember_local_hir_type(projected.id, cfg_i64(), 0, 0)
val callee = cfg_untyped_field(cfg_var(20, cfg_type(HirTypeKind.Named(SymbolId(id: 8), []))), "execute_fn")
val result = lowering.lower_call_with_value(callee, [cfg_arg()], Some(projected))
expect(lowering.errors.len()).to_equal(0)
expect(lowering.struct_value_syms.get(result.id) ?? "").to_equal(harness.reply_key)
expect(cfg_owner_of(lowering, result.id)).to_equal(7)
```

</details>

#### recovers the signature through a nested record field chain

<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfg_harness()
var lowering = harness.lowering
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
val inner = cfg_untyped_field(cfg_var(22, cfg_type(HirTypeKind.Named(SymbolId(id: 6), []))), "port")
val callee = cfg_untyped_field(inner, "execute_fn")
val result = lowering.lower_call_with_value(callee, [cfg_arg()], Some(projected))
expect(lowering.errors.len()).to_equal(0)
expect(lowering.struct_value_syms.get(result.id) ?? "").to_equal(harness.reply_key)
expect(cfg_owner_of(lowering, result.id)).to_equal(7)
```

</details>

#### keeps a callee local's own proven callable type over the declared field type

<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
var harness = cfg_harness()
var lowering = harness.lowering
var builder = lowering.builder
val projected = builder.new_temp(MirType.i64())
lowering.builder = builder
# The local already proves `fn(i64) -> bool`; the declared record
# return must not be grafted onto it.
lowering.remember_local_hir_type(projected.id, cfg_type(HirTypeKind.Function([cfg_i64()], cfg_type(HirTypeKind.Bool), [])), 0, 0)
val callee = cfg_untyped_field(cfg_var(20, cfg_type(HirTypeKind.Named(SymbolId(id: 8), []))), "execute_fn")
val result = lowering.lower_call_with_value(callee, [cfg_arg()], Some(projected))
expect(lowering.errors.len()).to_equal(0)
expect(lowering.struct_value_syms.contains(result.id)).to_equal(false)
val actual = lowering.local_mir_type_of(result)
expect(actual.?).to_equal(true)
if val type_ = actual:
    expect(type_.kind).to_equal(MirTypeKind.Bool)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/mir/callback_field_declared_signature_generalization_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering declared callback field signature generalization.
- declared callback field signature generalization

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
