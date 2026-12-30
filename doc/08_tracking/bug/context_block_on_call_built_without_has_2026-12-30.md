# A context block on a call was built without `HirBlock.has`

**Status:** CLOSED (2026-12-30, P1, fixed — common §9 one-lane closure on `linux_aarch64` interpreter seed)
**Date:** 2026-12-30

`context make_inner(3): ...` wraps the lowered body in a new `HirBlock`.
`src/compiler/20.hir/hir_lowering/statements.spl` left out the required field
`has` (since fe73c603f31), so a self-hosted build of a program that contains
the compiler stops with `E_ATTR_REQUIRED_UNINIT` (found with `scv/main.spl`),
and run by the seed the trailing value of the block was lost.

Next to it, for a call and for a name, the type came from `if val v = body.value`
and `body.value.?`. `HirBlock.value` is a plain `HirExpr`, so both always held:
a block without a value claimed to have a type.

Fix (`7ac48376cc1043995c8f4517b24c69a82050a4cd`): pass `has` on; take the type
from the value only when `has` is true, and claim it only when the value itself
has one.

Tests:
- Reproducer: `test/01_unit/compiler/hir/context_block_value_spec.spl` (6/6 PASS on `linux_aarch64` Rust bootstrap seed interpreter).
- Prevention: `test/01_unit/compiler/hir/context_block_value_prevention_spec.spl` (2/2 PASS on `linux_aarch64` Rust bootstrap seed interpreter; registers `compiler.hir.hir_definitions` surface with `SIMPLE_REQUIRED_INIT_CHECK=error`, confirms `imported_required_init` loads `HirBlock`, checks `statements.spl` produces zero `E_ATTR_REQUIRED_UNINIT` errors, and includes a positive control proving omitting `has:` emits `E_ATTR_REQUIRED_UNINIT`).
- The context cases of `result_member_chain_stages_spec.spl` all end with an assignment, so the block has no value and a missing `has` reads as the right answer.

Evidence: `doc/08_tracking/evidence/rel100_close_p1_context_block_has_2026-12-30.md`.

Not run on this host:
- `scv/main.spl` with a self-hosted compiler built from the fixed tree (no self-hosted `stage2` binary installed on `spark-f0ce`).
- Live native LLVM->clang execution via `test.helpers.native_program_run` (omitted from PR `#22359` because on base `215a3ec8b328f88dd4cd712feec93ba46ae2327f` importing `native_program_run` fails HIR lowering with an unrelated pre-existing `MirInstKind.ConditionProbe` 7-vs-8 slot mismatch in `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl:177`, introduced by `78f7322dd693a`, tracked/fixed separately).
