# Seed interpreter: `if val _ = <Option>` takes the then-branch on None

**Status:** FIXED (P2). **Found:** 2026-12-19 by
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

Added `LetBind::MatchNoBind` in `src/compiler_rust/compiler/src/interpreter_control.rs`, included `Pattern::Wildcard` in `ensure_optional_binding_condition` (rejecting bare `Result`), handled `Pattern::Wildcard` in `optional_let_binding` (returning `LetBind::Skip` on `Value::Nil`/`Option::None`/`Option::Some(Value::Nil)` and `LetBind::MatchNoBind` on present values), and handled `LetBind::MatchNoBind` across `exec_if`, `exec_while`, `exec_if_core`, `interpreter/expr/control.rs`, and `interpreter_call/block_execution.rs` without binding `"_"` into `env`.

## Verification

Verified at `3f2c6fbd5ae6c8b8398c120e80afb90a76a15fa5` on rebuilt bootstrap seed (`/tmp/carb-hi-H1-target/bootstrap/simple`, sha256 `01533eebc68f236fdebeaa0aa26946a744f1fbfa64837eddbfdb4c8dc3353c47`):
- `cargo test -p simple-compiler --lib interpreter_control`: 18/18 passed
- `cargo test -p simple-compiler --lib interpreter_call::block_execution`: 10/10 passed
- `test/01_unit/compiler/interpreter/if_val_wildcard_option_spec.spl`: 5/5 passed
- `test/01_unit/compiler/interpreter/if_val_wildcard_option_prevention_spec.spl`: 3/3 passed
- `test/01_unit/lib/scv/compile_source_inventory_batch_differential_spec.spl`: 4/4 passed
