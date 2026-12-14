# Closure Alias Shared One-Signature Binding (Reproducer)

**Source Spec:** [seed_closure_alias_signature_binding_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_closure_alias_signature_binding_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/context.rs`, `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`
**Tracks:** `seed_closure_alias_escapes_fn_signature_binding_2026-12-10`

## Overview

Verifies that binding an immutable alias `val g = e` to an open lambda closure shares the canonical origin's resolved signature slot so passing `g` to a conflicting signature after `e` was bound fails with `error[E1003]`.

## Scenarios

1. **Alias Shares Origin Signature Binding:** Binds `val e = \x: x` and `val g = e`, calls `api(e)` (`fn(i64) -> i64`), and verifies `apf(g)` (`fn(f64) -> f64`) fails with `error[E1003]`.