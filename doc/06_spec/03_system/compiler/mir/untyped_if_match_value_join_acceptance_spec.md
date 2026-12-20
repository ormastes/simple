# Untyped If/Match Value-Join Acceptance Specification

> Exercises MIR value-join lowering (`compiler.mir.mir_lowering_stmts`, `compiler.mir._MirLoweringExpr.switch_operators_calls`, `compiler.mir._MirLoweringExpr.expr_dispatch`) on the driver shape that caused `E-BACKEND-LLVM-CONST-TYPE` ("integer constant cannot define void") in `native_const_type_void_untyped_if_match_value_join_2026-12-03`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Untyped If/Match Value-Join Acceptance Specification

Exercises MIR value-join lowering (`compiler.mir.mir_lowering_stmts`, `compiler.mir._MirLoweringExpr.switch_operators_calls`, `compiler.mir._MirLoweringExpr.expr_dispatch`) on the driver shape that caused `E-BACKEND-LLVM-CONST-TYPE` ("integer constant cannot define void") in `native_const_type_void_untyped_if_match_value_join_2026-12-03`: an untyped `val result = if .. else: match ..` join followed by side-effect cleanup and a value return.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler / MIR |
| Status | Active |
| Requirements | `native_const_type_void_untyped_if_match_value_join_2026-12-03` |
| Bug Record | `doc/08_tracking/bug/native_const_type_void_untyped_if_match_value_join_2026-12-03.md` |
| Source | `test/03_system/compiler/mir/untyped_if_match_value_join_acceptance_spec.spl` |
| Updated | 2026-12-13 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies that untyped `if`/`elif`/`else`/`match` value joins normalize unsettled `Infer`/`Error` expected types to `None`, refuse to emit default `Const 0:i64` definitions into `Unit`/`Never` (`void`) MIR locals, merge `I64` and `Opaque("enum")` arms with concrete `Result` arms without void-slot poisoning, and preserve unit-tail safety.

## Scenarios

### Driver untyped if/match value join acceptance

#### lowers the parse_full_frontend_unscoped_selected_v1 if/match join without void Const or Copy defs

- Lower the CompilerDriver untyped val result = if .. else: match .. method shape to MIR
- Verify zero HIR/MIR errors, zero void-slot Const/Copy defs, and a concrete Result join
   - Expected: `report.errors` equals `""`
   - Expected: `report.fn_found` is `true`
   - Expected: `report.void_word_defs` equals `0`
   - Expected: `report.result_locals` is greater than `0`
   - Expected: `report.value_returns` is greater than `0`

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower the CompilerDriver untyped val result = if .. else: match .. method shape to MIR")
val report = lower_and_audit_join(driver_unscoped_join_source, "parse_unscoped")
step("Verify zero HIR/MIR errors, zero void-slot Const/Copy defs, and a concrete Result join")
expect(report.errors).to_equal("")
expect(report.fn_found).to_equal(true)
expect(report.void_word_defs).to_equal(0)
expect(report.result_locals).to_be_greater_than(0)
expect(report.value_returns).to_be_greater_than(0)
```

</details>

#### preserves non-void Result typing across reversed if/elif/else chains with a leading match arm

- Lower an untyped if/elif/else value join whose first arm is an Ok/Err match
- Verify zero errors, zero void-slot defs, and concrete Result join locals
   - Expected: `report.errors` equals `""`
   - Expected: `report.fn_found` is `true`
   - Expected: `report.void_word_defs` equals `0`
   - Expected: `report.result_locals` is greater than `0`
   - Expected: `report.value_returns` is greater than `0`

<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower an untyped if/elif/else value join whose first arm is an Ok/Err match")
val report = lower_and_audit_join(reversed_if_chain_source, "parse_chain")
step("Verify zero errors, zero void-slot defs, and concrete Result join locals")
expect(report.errors).to_equal("")
expect(report.fn_found).to_equal(true)
expect(report.void_word_defs).to_equal(0)
expect(report.result_locals).to_be_greater_than(0)
expect(report.value_returns).to_be_greater_than(0)
```

</details>

### Unsettled expected type normalization and unit-tail safety

#### keeps unit-function tail if/else free of void Const or Copy defs

- Lower a unit-returning function whose tail is an if/else of print arms
- Verify zero errors and zero Const/Copy definitions into Unit locals
   - Expected: `report.errors` equals `""`
   - Expected: `report.fn_found` is `true`
   - Expected: `report.void_word_defs` equals `0`

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower a unit-returning function whose tail is an if/else of print arms")
val report = lower_and_audit_join(unit_tail_control_source, "unit_tail_if")
step("Verify zero errors and zero Const/Copy definitions into Unit locals")
expect(report.errors).to_equal("")
expect(report.fn_found).to_equal(true)
expect(report.void_word_defs).to_equal(0)
```

</details>

#### normalizes unsettled Infer/Error expected join types and merges enum-opaque with concrete Result

- Normalize unsettled HIR Infer and Error expected join types
   - Expected: `mir_expected_join_type_v1(infer_expected).?` is `false`
   - Expected: `mir_expected_join_type_v1(error_expected).?` is `false`
- Merge untyped enum-opaque and I64 fallback arms with a concrete Result arm
   - Expected: `mir_join_slot_is_unit(merged_opaque)` is `false`
   - Expected: `mir_join_slot_is_payloadless(merged_opaque)` is `false`
   - Expected: `mir_join_slot_is_payloadless(merged_i64)` is `false`
   - Expected: `opaque_upgraded` is `true`
   - Expected: `i64_upgraded` is `true`

<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Normalize unsettled HIR Infer and Error expected join types")
val infer_expected: HirType? = Some(HirType(kind: HirTypeKind.Infer(7, 0), span: Span.empty()))
val error_expected: HirType? = Some(HirType(kind: HirTypeKind.Error, span: Span.empty()))
expect(mir_expected_join_type_v1(infer_expected).?).to_equal(false)
expect(mir_expected_join_type_v1(error_expected).?).to_equal(false)
step("Merge untyped enum-opaque and I64 fallback arms with a concrete Result arm")
val concrete_result = MirType.result(MirType.i64(), MirType(kind: MirTypeKind.Opaque("str")))
val enum_opaque = MirType(kind: MirTypeKind.Opaque("enum"))
val merged_opaque = mir_merge_arm_types(enum_opaque, concrete_result)
val merged_i64 = mir_merge_arm_types(MirType.i64(), concrete_result)
expect(mir_join_slot_is_unit(merged_opaque)).to_equal(false)
expect(mir_join_slot_is_payloadless(merged_opaque)).to_equal(false)
expect(mir_join_slot_is_payloadless(merged_i64)).to_equal(false)
val opaque_upgraded = match merged_opaque.kind:
    case MirTypeKind.Result(_, _): true
    case _: false
val i64_upgraded = match merged_i64.kind:
    case MirTypeKind.Result(_, _): true
    case _: false
expect(opaque_upgraded).to_equal(true)
expect(i64_upgraded).to_equal(true)
```

</details>

</details>
