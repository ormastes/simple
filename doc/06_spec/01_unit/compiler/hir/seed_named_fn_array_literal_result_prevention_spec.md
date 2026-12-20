# Named Unannotated Function Array-Literal Result Check (Prevention)

**Source Spec:** [seed_named_fn_array_literal_result_prevention_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_named_fn_array_literal_result_prevention_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs` (`judge_pending_fn_result_checks`, `unannotated_result_fits`)
**Tracks:** `seed_named_fn_array_literal_result_false_e1003_2026-12-10`

## Overview

Confirms the tail-only literal rule handles forward-declared unannotated functions while continuing to reject incompatible non-empty array literals.

## Scenarios

1. **Forward-Declared Tail Empty Array:** Declares `late_empty` after `gett(late_empty)` and asserts deferred checking accepts it.
2. **Mismatched Int Array Literal Rejected:** Passes `fn int_list(x: i64): [1, 2]` into `fn(i64) -> [text]` and verifies `error[E1003]` fails cleanly.