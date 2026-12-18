# Seed interpreter: `if val _ = <Option>` takes the then-branch on None

**Status:** open. **Found:** 2026-12-19 by
`test/01_unit/lib/scv/compile_source_inventory_batch_differential_spec.spl`.

## Symptom

```simple
val change = CompileSourceInventoryChangeV1(false, "event-invalid", None, false, false)
val a = if val _ = change.inventory: true else: false     # true  (wrong)
val b = if val inv = change.inventory: true else: false   # false
val c = change.inventory.is_some()                        # false
```

Measured on the Rust seed at `2650d416dd2`: `is_some=false ifval_=true ifvalinv=false`.

## Cause

`exec_if` (`src/compiler_rust/compiler/src/interpreter_control.rs:382`) asks
`optional_let_binding_condition` for the Option-unwrapping rule. That rule
only covers `Pattern::Identifier` / `MutIdentifier` / `MoveIdentifier`; a
`_` wildcard returns `LetBind::NotApplicable` and falls to
`pattern_matches`, where a wildcard matches every value, `None` included.
The `while val` path (`:597`) calls the same helper; whether it shows the
same defect has not been measured.

## Fix

Treat `Pattern::Wildcard` in `optional_let_binding` like a bare identifier
without a binding: absent (`nil` / `None`) skips, present enters the branch.
Needs a seed rebuild to verify; the self-hosted compiler's behaviour for the
same form has not been measured.

## Workaround in place

The spec helper `diff_has_inventory` uses `change.inventory.is_some()`.
