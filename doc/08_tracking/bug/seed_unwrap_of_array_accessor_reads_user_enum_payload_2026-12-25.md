# Seed: `pop().unwrap()` on a list of a user enum gives the payload of the element

- Status: verification_pending (`.unwrap()` fixed in `6e1d0252d044`; `.expect(msg)` on array accessors / user `Reply.Ok/Err` and Stage-2 Decision 21 `[Result].pop()` still pending)

```simple
var work: [Node] = kids()      # enum Node: Expr(node: Leaf), Stmt(node: Leaf)
val node: Node = work.pop().unwrap()   # native code got the Leaf
```

## Effect

The Stage 2 compiler built from 47335fd32c0 stops with
`[hir-visit] unhandled HirNode variant at hir_children_of` and exit 1. The caller is
`hir_optional_use_symbols_v1` (`presence_tested_symbols_v1.spl`), the only tree walker that
takes its nodes with `pop().unwrap()`. It runs for each body that uses an array accessor, so
`compiler_cli_build` and `test_runner_build` of the Stage 2 compiler tests both fail.
The disassembly shows `rt_array_pop` followed directly by `rt_enum_payload`.
Reproduced on macOS arm64 with one module (`attribute_schema_v1.spl`) in 80 seconds. The
seed lowering is shared, so it is not specific to macOS.

## Cause

`pop`, `first`, `last` and `remove` are typed as the bare element. For an enum element the
arm for `enum_payload_type_for_builtin_method` ran before the arm for array accessors and
read the payload of the first variant that has one.

## Fix

A user enum that comes from an array accessor goes to the checked unwrap
(`rt_unwrap_or_trap`), which gives a user enum back unchanged. Regression test:
`accessor_unwrap_keeps_a_user_enum_element` in
`src/compiler_rust/compiler/tests/pop_unwrap_checked.rs`.
