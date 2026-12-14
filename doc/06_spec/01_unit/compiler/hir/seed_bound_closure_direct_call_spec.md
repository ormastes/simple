# Bound Closure Local Direct Call Signature Check (Reproducer)

**Source Spec:** [seed_bound_closure_direct_call_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_bound_closure_direct_call_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs` (`lower_call`)
**Tracks:** `seed_bound_closure_direct_call_not_checked_2026-12-10`

## Overview

Verifies that once an unannotated lambda local (`val e = \x: x`) is bound to a concrete function signature via `api(e)` (`fn(i64) -> i64`), a subsequent direct call with an incompatible scalar (`e(2.5)`) is rejected during HIR lowering with `error[E1003]`.

## Scenarios

1. **Bound Direct Call Float-Into-Int Rejection:** Passes `e` to `api: fn(fn(i64) -> i64)`, calls `e(2.5)`, and asserts `error[E1003]` naming `argument 1 of e`.