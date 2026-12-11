# Bound Closure Local Direct Call Signature Check (Prevention)

**Source Spec:** [seed_bound_closure_direct_call_prevention_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_bound_closure_direct_call_prevention_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`, `src/compiler_rust/compiler/src/hir/lower/context.rs`
**Tracks:** `seed_bound_closure_direct_call_not_checked_2026-12-10`

## Overview

Confirms direct calls matching the bound signature remain accepted while direct calls through aliases share the bound signature enforcement.

## Scenarios

1. **Matching Direct Call Allowed:** Calls `e(5)` after `api(e)` and verifies exit code `0` with no `E1003`.
2. **Bound Alias Direct Call Checked:** Creates `val g = e`, binds via `api(e)`, and verifies `g(2.5)` fails with `error[E1003]` naming `argument 1 of g`.