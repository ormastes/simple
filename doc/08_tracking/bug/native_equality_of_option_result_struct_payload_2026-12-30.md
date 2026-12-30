# Native: `==` beside `Ok(..)` / `Err(..)` compared addresses, not contents

- **Id:** native_equality_of_option_result_struct_payload_2026-12-30
- **Severity:** P1: a wrong result without any message
- **Status:** open (source fixed 2026-12-30, native proof pending)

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

- `Ok(..)` / `Err(..)` as an operand is built with the `Result` type of the other side. Its payload then has the same form as
  the stored one (a `u64`, a decimal number, an optional).
- The pair gets one type; each payload type comes from the side that knows it. Two operands known as `Result` never reach the
  integer compare.
- A class payload is compared by identity, as in a direct `==`.

## Evidence

- `test/01_unit/compiler/mir/result_constructor_equality_lowering_spec.spl`: 1 of 6 without the repair, 6 of 6 with it.
- Not run natively: that needs a Linux host or the next release candidate.

## Open

`Result<T, E>?` compared directly with `Ok(..)` (one optional level apart) still compares the handles.
