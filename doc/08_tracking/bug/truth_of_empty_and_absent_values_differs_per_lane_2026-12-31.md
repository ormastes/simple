# The truth of an empty or absent value differs per lane

**Status:** open
**Severity:** P2
**Found:** 2026-12-31

What `if x` and `not x` answer. Linux aarch64; seed `fb5428f32c64`, Stage 2 `4e4a27d11abe`, HIR interpreter at bc3d974b8cf5.

| Value | Seed interpreter | Seed JIT | HIR interpreter | Native (Stage 2) |
|---|---|---|---|---|
| `not nil` | true | **false** | true | true |
| `not None` | true | **false** | true | **false** |
| `if []`, `not []` | false, true | **true, false** | false, true | **true, false** |
| `""` in an `any` | false, true | false, true | false, true | **true, false** |
| `""` as `text` | false, true | **true, false** | false, true | refused: E-TYPE-BOOL-TEXT |
| `"{not n}"`, `n` an i64 of 0 | `true` | `true` | not run | **`1`** |

In every lane `not x` is the opposite of `if x`; the lanes disagree on `if x` itself. Nothing is reported.

Program: `test/fixtures/repro/goal_p2/not_of_empty_and_absent.spl`; the last row is the third line of
`test/fixtures/repro/goal_p2/not_of_untested_accessor.spl`. Found in the review of PR #22647, which did not cause any of it.

A rule is needed first: an empty container is false, as in both interpreters, or not a condition, as native already
says for `text`. An absent value is false in any case.

## 2026-12-31 Unambiguous Native Fixes (Stage-2 rebuild pending)

- **`not None` / `if None` / `Option.None` / `any`-boxed `None`:** `lower_cond_operand` (`src/compiler/50.mir/_MirLoweringStmts/control_flow_loops_v1.spl`) now routes `option_none_locals` and `option_value_locals` through `rt_is_some`, `mir_lowering_stmts.spl` propagates `option_value_locals` on both `Let` paths, and `rt_core_value_truthy` (`src/runtime/runtime_native.c`) returns `0` when `rt_is_none(value)` holds on `RT_VALUE_TAG_HEAP`.
- **`"{not n}"` bool coercion:** `HirUnaryOp.Not` (`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`) now emits `MirType.bool()` (using `MirBinOp.Eq` against `0`/`0.0` for numeric operands) and records `HirTypeKind.Bool`, so `"{not n}"` formats `"true"`/`"false"` via `rt_raw_bool_to_string` instead of `"1"`/`"0"`.
- **Verification:** `test/01_unit/compiler/mir/native_not_absent_and_bool_interp_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/mir/native_not_absent_and_bool_interp_prevention_spec.spl` (2/2 PASS), `src/runtime/test/rt_value_truthy_selfcheck.c` (17/17 PASS).
- **Still open:** empty-container `if []` and empty text in `any` (`rt_value_truthy_selfcheck.c` currently pins `rt_value_truthy("") == 1`) await the language-owner rule; Stage-2 rebuild verification pending.

## 2026-12-31 `not` of a present empty text

`val t: text? = Some("")`: `not t` is false natively and true in the HIR interpreter. The value is present, so the answer
follows from the rule this record waits for: presence gives false, the truth of the payload gives true. Measured on
`8af4337580ab`, native LLVM lowered by the seed.
