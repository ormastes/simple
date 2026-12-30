# Native: `==` beside `Ok(..)` / `Err(..)` compared addresses, not contents

- **Id:** native_equality_of_option_result_struct_payload_2026-12-30
- **Severity:** P1: a wrong result without any message
- **Status:** closed: both `Result` and `Result?` fixed in source 2026-12-30, shown natively on linux-x86_64 and linux-aarch64 (rows in the .sdn record)

`f() == Err("E1")` was false for an equal `Err`, and `!=` was true. rc.89 (Linux, `compile --format=native`) was wrong for
`Ok(text)`, `Err(text)`, `Some(struct)`, `[struct]` and `dict.get(k) == Some(struct)`. The interpreter was right for all.

## State on release/1.0.0 at 1de237020e6

| Form | State |
|---|---|
| `Some(struct)`, `[struct]`, `dict.get(k) == Some(struct)` | already right; the commits are newer than rc.89 (4ccabadacfb and its neighbours) |
| `Ok(..)` / `Err(..)`, `==` and `!=` | still wrong; fixed with this record |
| `Result<T, E>?` vs `Ok(..)` / `Err(..)`, `==` and `!=`, both orders | fixed in source 2026-12-30 (Lane F1); shown natively, see the .sdn record |

This was read from the MIR that the release tip makes for each form. Nothing was run natively.

## Cause

`lower_result_eq_v1` (`src/compiler/50.mir/_MirLoweringExpr/element_equality_v1.spl`) compares two `Result` values by variant and
contents. It was used only when both operands had the same known `Result` type. `Err("E1")` alone does not say what its `Ok`
holds, so it had no type, and the comparison fell through to one integer `Eq` of the two handles. LLVM and Cranelift both emit
that as an integer compare.

## Repair

- `Ok(..)` / `Err(..)` as an operand is built with the `Result` type of the other side. Its payload then has the same form as
  the stored one (a `u64`, a decimal number, an optional).
- The pair gets one type; each payload type comes from the side that knows it. Two operands known as `Result` never reach the
  integer compare.
- A class payload is compared by identity, as in a direct `==`.

## Evidence

- `test/01_unit/compiler/mir/result_constructor_equality_lowering_spec.spl`: 1 of 6 without the repair, 6 of 6 with it.
- `Result<T, E>?` vs `Ok(..)` / `Err(..)` repair (Lane F1, 2026-12-30):
  - Fail-before: 6 of 9 passed, 3 failed (all new `Result?` examples returned `"handles"`).
  - Pass-after: 9 of 9 passed, 0 failed (covers `==`/`!=`, both operand orders, params, struct/numeric payloads, typed `Option<Result> == Option<Result>`, `Result? == nil`, and `opt_res_eq_absent` storing `false` with `MirUnaryOp.Not` for `!=`).
  - Run on bootstrap seed test runner (interpreter) because cached Stage-2 slim-core (`/home/yoon/.cache/vp-close-20261230/stage2/bin/simple`) lacks `simple_test_runner` and hits pre-existing `E-HIR-IMPORT-NAME-003` compiling `result_constructor_equality_lowering_spec.spl` natively.
- Native proof: rows of 2026-12-30 and 2026-12-31 in the .sdn record.

## Repair (Result? corner case, 2026-12-30)

- Peeks through `Optional(Result)` in `result_peer_type_v1` (`src/compiler/50.mir/_MirLoweringExpr/element_equality_v1.spl`) and handles `Result<T, E>?` vs `Ok(..)`/`Err(..)` inline in `src/compiler/50.mir/_MirLoweringExpr/expr_binary_ops_v1.spl` (no new `MirLowering` methods, so `compiler_mir` public API is unchanged and no pack version bump is needed).
- Checks presence via `scalar_optional_is_none_v1` (returns `false` for `==` and `true` for `!=` when `nil`/`None`), then unwraps with `option_payload_or_self` and compares contents with `lower_result_eq_v1` (or `emit_runtime_word_eq` when `element_needs_typed_eq_v1` is false).

## Follow-up Observation

- Untyped `Some(Ok("E1"))` compared directly with `Result<text, text>?` also returned `"handles"` in the fail-before run (distinct from direct `Result?` vs `Ok(..)`/`Err(..)`). Not expanded in this fix; typed `val expected: Result<text, text>? = Some(Ok("E1")); opt_ok(k) == expected` passes.
