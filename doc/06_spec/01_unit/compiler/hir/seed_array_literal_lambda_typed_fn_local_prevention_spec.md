# Array-Literal Lambda Write Into Typed Function Local (Prevention)

**Source Spec:** [seed_array_literal_lambda_typed_fn_local_prevention_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_array_literal_lambda_typed_fn_local_prevention_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`reject_scalar_into_function_local`)
**Tracks:** `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10`

## Overview

Guards the boundary of the tail-only array-literal rule on typed function locals: non-tail early returns and incompatible array element types must still be rejected with signature-aware `E1003` diagnostics.

## Scenarios

1. **Early Return Guard:** Confirms `f = \x: if x > 0: return [1]; []` fails with `error[E1003]` naming `result differs`.
2. **Mismatched Element Type & Clear Signature Formatting:** Confirms `f = \x: [1, 2]` fails with `error[E1003]` and never prints opaque `fn(_) -> _`.