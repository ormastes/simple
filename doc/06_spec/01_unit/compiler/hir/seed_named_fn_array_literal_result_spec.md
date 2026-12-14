# Named Unannotated Function Array-Literal Result Check (Reproducer)

**Source Spec:** [seed_named_fn_array_literal_result_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_named_fn_array_literal_result_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs` (`unannotated_body_result`, `unannotated_result_fits`)
**Tracks:** `seed_named_fn_array_literal_result_false_e1003_2026-12-10`

## Overview

Verifies that passing a named function without an explicit return type whose tail-only body returns an empty array literal (`fn empty_names(x: i64): []`) into `fn(i64) -> [text]` compiles cleanly without a false `E1003`.

## Scenarios

1. **Tail-Only Empty Array Result:** Compiles `gett(empty_names)` and asserts zero `E1003` errors and exit code `0`.