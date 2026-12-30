# Evidence: `context_block_on_call_built_without_has_2026-12-30` (PR #22359)

**Date:** 2026-12-30
**Assessed by:** `antigravity_pr22359_review_fix`
**PR:** `ormastes/simple#22359` (`work/rel100-close-p1-context-block-has-20261230`)
**Bug shard:** `doc/08_tracking/bug/db/context_block_on_call_built_without_has_2026-12-30.sdn`
**Bug report:** `doc/08_tracking/bug/context_block_on_call_built_without_has_2026-12-30.md`

## Provenance

- **Host:** `Linux spark-f0ce 6.17.0-1032-nvidia #32-Ubuntu SMP PREEMPT_DYNAMIC Wed Aug 19 17:40:46 UTC 2026 aarch64 aarch64 aarch64 GNU/Linux` (`environment_id=linux_aarch64`)
- **Verified base `source_sha`:** `215a3ec8b328f88dd4cd712feec93ba46ae2327f`
- **Compiler fix commit:** `7ac48376cc1043995c8f4517b24c69a82050a4cd` (confirmed ancestor of `215a3ec8b328f88dd4cd712feec93ba46ae2327f` via `git merge-base --is-ancestor`)
- **Executed binary:** `/home/yoon/dev/simple/bin/simple` -> `/home/yoon/dev/simple/bin/local/simple`
  - **Honest binary status:** This is the **Rust bootstrap seed** (`ELF 64-bit LSB pie executable, ARM aarch64`), **NOT** a self-hosted `stage2` binary. No `bin/release/` directory exists on this host.
  - **Version:** `Simple Language v1.0.0-rc.1`
  - **Build commit:** `380c1296513a66266a61d2ea6f57e28aea4a4a12`
  - **`sha256sum /home/yoon/dev/simple/bin/simple`:** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Execution route:** `execution_mode=interpreter`, `backend=interpreter`, `stage=seed` (`[jit-fallback] jit-bail:no-main-fn`)

## Runs

### 1. Reproducer spec (`crit_repro`)

Command:
```sh
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple run test/01_unit/compiler/hir/context_block_value_spec.spl
```

Captured stdout / verdict (6/6 PASS):
```text
a context block on a call
  ✓ keeps a trailing value and its type
  ✓ claims no type for a trailing call whose type is not known yet
  ✓ has no value and no type when it ends with an assignment

3 examples, 0 failures
a context block on a name
  ✓ keeps a trailing value and its type
  ✓ claims no type for a trailing call whose type is not known yet
  ✓ has no value and no type when it ends with an assignment

3 examples, 0 failures
SPEC FILE VERDICT: test/01_unit/compiler/hir/context_block_value_spec.spl outcome=OK declared>=6 executed=6 passed=6 failed=0 skipped=0 blocked=0 dropped=0
```

### 2. Non-vacuous prevention spec (`crit_prev`)

Prior PR revision `0a5eb31a7092c178d5888255e940d569cf08b2cc` called `HirLowering.with_filename(...)` with empty `module_surfaces`, so `HirBlock` (defined in `compiler.hir.hir_definitions`) was never loaded into `imported_required_init` and never checked.

Updated `test/01_unit/compiler/hir/context_block_value_prevention_spec.spl` registers `src/compiler/20.hir/hir_definitions.spl` via `module_surfaces_from_modules` + `hirlowering_for_module`, sets `SIMPLE_BOOTSTRAP=0` and `SIMPLE_REQUIRED_INIT_CHECK=error` (reloaded and restored), asserts `imported_required_init` contains `HirBlock`, checks `src/compiler/20.hir/hir_lowering/statements.spl` produces zero `E_ATTR_REQUIRED_UNINIT` diagnostics (on `HirBlock` and overall), and includes a positive control constructing `HirBlock(stmts: b.stmts, value: b.value, span: b.span)` without `has:` proving `E_ATTR_REQUIRED_UNINIT` is emitted.

Diagnostic probe output (same logic run before removing `native_program_run` import):
```text
DEBUG loaded_block=true uninit_count=0 hir_block_count=0
DEBUG ctrl loaded_block=true uninit_count=1
DEBUG CTRL UNINIT: E_ATTR_REQUIRED_UNINIT: required field `compiler.hir.hir_definitions.HirBlock.has` is not initialized at this construction; it declares no default
```

Direct command:
```sh
SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple run test/01_unit/compiler/hir/context_block_value_prevention_spec.spl
```

Captured stdout / verdict (2/2 PASS, exit code 0, ~4m6s):
```text
context block on call HirBlock.has prevention
  ✓ lowers statements.spl itself without E_ATTR_REQUIRED_UNINIT on HirBlock
  ✓ emits E_ATTR_REQUIRED_UNINIT when HirBlock is constructed without has:
2 examples, 0 failures
SPEC FILE VERDICT: test/01_unit/compiler/hir/context_block_value_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0
```

## Honest Notes & Out-of-Scope Blocks

- **Native LLVM->clang test removed from PR `#22359`:** Earlier `context_block_value_prevention_spec.spl` imported `test.helpers.native_program_run`. On base `215a3ec8b328f88dd4cd712feec93ba46ae2327f` that import fails HIR lowering on this seed with an unrelated pre-existing error introduced by `78f7322dd693a`:
  ```text
  error: HIR lowering error: Unsupported feature: error[E1003] enum pattern payload arity differs from declared variant: MirInstKind.ConditionProbe pattern has 7 slot(s), declaration has 8 [in test/01_unit/compiler/hir/context_block_value_prevention_spec.spl]
  ```
  File: `src/compiler/50.mir/_MirLoweringExpr/expr_equality_and_boxing_v1.spl:177` (7 slots) vs `src/compiler/50.mir/mir_instruction_kinds.spl:124` (8 slots). That unrelated MIR bug is being fixed in a separate PR; PR `#22359` stays strictly scoped to HIR and tracking (Option B).
- **Self-hosted `scv/main.spl` check not run:** No self-hosted `stage2` compiler binary was built or run on `spark-f0ce` for this closure; closure rests on reviewed `common` §9 one-lane acceptance on `linux_aarch64` interpreter seed (`allowed_common_global`, release qualification suites independent).
