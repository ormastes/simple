# Native: `==` beside `Ok(..)` / `Err(..)` compared addresses, not contents

- **Id:** native_equality_of_option_result_struct_payload_2026-12-30
- **Severity:** P1: a wrong result without any message
- **Status:** verification_pending (source fixed 2026-12-30, Stage-2 rebuild proof pending)

`f() == Err("E1")` was false for an equal `Err`, and `!=` was true. rc.89 (Linux, `compile --format=native`) was wrong for
`Ok(text)`, `Err(text)`, `Some(struct)`, `[struct]` and `dict.get(k) == Some(struct)`. The interpreter was right for all.

## State on release/1.0.0 at 1de237020e6

| Form | State |
|---|---|
| `Some(struct)`, `[struct]`, `dict.get(k) == Some(struct)` | already right; the commits are newer than rc.89 (4ccabadacfb and its neighbours) |
| `Ok(..)` / `Err(..)`, `==` and `!=` | still wrong; fixed with this record |

This was read from the MIR that the release tip makes for each form. Nothing was run natively.

## Cause

`lower_result_eq_v1` (`src/compiler/50.mir/_MirLoweringExpr/element_equality_v1.spl`) compares two `Result` values by variant and
contents. It was used only when both operands had the same known `Result` type. `Err("E1")` alone does not say what its `Ok`
holds, so it had no type, and the comparison fell through to one integer `Eq` of the two handles. LLVM and Cranelift both emit
that as an integer compare.

## Repair

- `Ok(..)` / `Err(..)` as an operand is built with the `Result` type of the other side (including when the peer is `Result<T, E>?` or a declared `dict.get(k)` read). `Some(Ok(..))` / `Some(Err(..))` likewise receives `Optional(Result<T, E>)` and propagates `Result<T, E>` into the inner `Ok(..)` / `Err(..)` payload (`enum_constructor_payload.spl`).
- The pair gets one type; each payload type comes from the side that knows it. Two operands known as `Result` never reach the
  integer compare.
- `Result<T, E>?` compared with `Result<T, E>` / `Ok(..)` / `Err(..)` (one optional level apart, either operand order, `==` and `!=`) checks absence first via `scalar_optional_is_none_v1` (never dereferencing `None`, returning `false` for `==` and `true` for `!=`), and when present unwraps one `Option` layer via `option_payload_or_self` (`rt_unwrap_or_self`) before comparing the `Result` variant and payload structurally (`lower_result_eq_v1` or `rt_native_eq`).
- A class payload is compared by identity, as in a direct `==`.

## Evidence

- `test/01_unit/compiler/mir/result_constructor_equality_lowering_spec.spl`: 9 of 9 passed (covers `Result` and `Result?` beside `Ok(..)` / `Err(..)` / `Some(Ok(..))` / `None`, unannotated `Some(Ok(..)) == Some(Ok(..))`, both operand orders, `==` and `!=`, struct/list/class/num/option/nested payloads, plus negative fail-closed checks rejecting mismatched `Ok`/`Err` payloads in declared enum `Result`/`Result?` slots).
- `test/01_unit/compiler/mir/optional_result_equality_native_spec.spl`: 1 of 1 passed natively on Linux (compiled via self-hosted MIR -> LLVM IR -> C runtime via `native_program_output`, matching interpreter `Value::nullable_eq` semantics across `Some(Ok/Err)`, `None`, `Some(Ok(0))`, `f64`, `bool`, `()`, struct, `[In]`, `[text]`, nested `Result<Result<text, text>, text>?`, `Option<Result<text, text>?>` (`Some(None)`, `None`, `Some(Some(Ok(..)))`), class identity, `dict.get` hit/miss, unannotated `Some(Ok(..)) == Some(Ok(..))`, both `==` and `!=`, both operand orders).
- Sibling specs passed sequentially: `native_dict_optional_value_eq_repro_spec.spl` (1/1), `native_dict_optional_value_eq_prevention_spec.spl` (1/1), `enum_payload_structural_eq_spec.spl` (5/5), `enum_list_payload_equality_native_spec.spl` (3/3), `contextual_enum_payload_spec.spl` (25/25), `enum_payload_type_evidence_spec.spl` (12/12).

## Open

Resolved in source on 2026-12-30 (`Result<T, E>?` beside `Ok(..)` / `Err(..)` / `Some(Ok(..))` / `Result<T, E>` now guards `None` and compares payloads structurally). Status is `verification_pending` until verified with a fresh Stage-2 native compiler rebuild.
