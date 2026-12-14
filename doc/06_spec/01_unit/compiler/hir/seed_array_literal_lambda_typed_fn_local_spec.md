# Array-Literal Lambda Write Into Typed Function Local (Reproducer)

**Source Spec:** [seed_array_literal_lambda_typed_fn_local_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_array_literal_lambda_typed_fn_local_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`reject_scalar_into_function_local`)
**Tracks:** `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10`

## Overview

Verifies that assigning a tail-only lambda returning an empty array literal (`f = \x: []`) or string array literal (`f = \x: ["ok"]`) into a concretely typed function local (`var f: fn(i64) -> [text]`) is accepted without a false `E1003` mismatch.

## Scenarios

1. **Empty Array Literal Write:** Compiles `var f: fn(i64) -> [text] = \x: names` followed by `f = \x: []` with zero `E1003` errors.
2. **Non-Empty Tail Array Literal Write:** Compiles `f = \x: ["ok"]` into the same slot with zero `E1003` errors.