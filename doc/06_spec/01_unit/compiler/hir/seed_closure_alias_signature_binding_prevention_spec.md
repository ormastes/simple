# Closure Alias Shared One-Signature Binding (Prevention)

**Source Spec:** [seed_closure_alias_signature_binding_prevention_spec.spl](../../../../../../test/01_unit/compiler/hir/seed_closure_alias_signature_binding_prevention_spec.spl)
**Covers:** `src/compiler_rust/compiler/src/hir/lower/context.rs`, `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`, `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`
**Tracks:** `seed_closure_alias_escapes_fn_signature_binding_2026-12-10`

## Overview

Confirms compatible alias reuse stays accepted and transitive aliases bound via typed local assignments enforce the same one-signature rule.

## Scenarios

1. **Compatible Alias Reuse:** Passes `e` and alias `g` to two `fn(i64) -> i64` functions and confirms exit code `0`.
2. **Transitive Alias Bound Via Typed Write:** Chains `val g = e; val h = g`, writes `s = e`, and verifies `apf(h)` fails with `error[E1003]`.