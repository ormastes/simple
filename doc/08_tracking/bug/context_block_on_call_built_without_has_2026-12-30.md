# A context block on a call was built without `HirBlock.has`

**Status:** closed (P1, fixed)
**Date:** 2026-12-30

`context make_inner(3): ...` wraps the lowered body in a new `HirBlock`.
`src/compiler/20.hir/hir_lowering/statements.spl` left out the required field
`has` (since fe73c603f31), so a self-hosted build of a program that contains
the compiler stops with `E_ATTR_REQUIRED_UNINIT` (found with `scv/main.spl`),
and run by the seed the trailing value of the block was lost.

Next to it, for a call and for a name, the type came from `if val v = body.value`
and `body.value.?`. `HirBlock.value` is a plain `HirExpr`, so both always held:
a block without a value claimed to have a type.

Fix: pass `has` on; take the type from the value only when `has` is true, and
claim it only when the value itself has one.

Test: `test/01_unit/compiler/hir/context_block_value_spec.spl`. The context
cases of `result_member_chain_stages_spec.spl` all end with an assignment, so
the block has no value and a missing `has` reads as the right answer.

Not run: `scv/main.spl` with a self-hosted compiler built from the fixed tree.
