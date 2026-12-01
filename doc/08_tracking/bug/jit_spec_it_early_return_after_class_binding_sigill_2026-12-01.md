# JIT spec: early `return` from an `it` block after binding a class value -> SIGILL

- Date: 2026-12-01
- Seed: `bin/local/simple` sha256 `2452139b6d7fa17e`, JIT (`SIMPLE_JIT_SPEC_ENTRY=1 ... run`)
- Status: fixed in the Rust seed (MIR lowering); the in-tree workaround stays until a seed carrying the fix is deployed to `bin/local`

## Symptom

`test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl`, last example, run on a
host with no Vulkan driver (`VK_ICD_FILENAMES=/nonexistent/icd.json`). This form:

```
val cached = vulkan_shared_session()
if not cached.is_valid():
    print "... not exercised (no Vulkan device)"
    return
```

prints its message, then the process dies with `Illegal instruction` (exit 132)
before the spec verdict. Two runs, both 132.

The same file passes 4 of 4 in these three cases:
- under the interpreter (`test --no-session-daemon`);
- under the JIT when the guard is written as `if not cached.is_valid(): print ... else: <body>` with no `return`;
- with the NVIDIA ICD, where the branch is not taken.

The same three lines in a plain `fn` that is called from `main` also do not crash
under the JIT (both ICDs, exit 0). The trigger therefore needs the spec `it`
closure and an early `return` after a class-valued (`VulkanSession`) binding. It
has not been minimised further.

## Workaround in tree

The example uses the `if/else` form. The spec has a comment pointing here.

## Reduction (2026-12-01)

The class binding and Vulkan are incidental. On seed `b71aa5634bc1117e` every
one of these exits 132:
- any bare `return` in an sspec `it` under `SIMPLE_JIT_SPEC_ENTRY=1`, even with
  no locals;
- a bare `return` inside a `\:` lambda passed to a plain `fn`;
- a bare `return` inside a trailing block (`call_it "x": ... return`).

A lambda whose tail is `any` did not crash, which located the trap.

There is also a miscompile with no crash. `return 7` inside a lambda whose
ENCLOSING function is declared `-> i64?` gave the caller 56 (`7 << 3`, boxed
for the parent's slot). Under a `-> f64` parent it gave 4619567317775286272,
the bits of 7.0.

The plain-`fn` control in the note above did not crash because its `return` was
in a real function.

## Root cause

There are two paths, and both reach the same trap. `codegen/instr/body.rs` lowers
`Return(None)` in a function that is neither VOID nor ANY to the fail-fast
`trap` (`ud2`), which raises the SIGILL.

1. **Lambdas.** A lambda body is lowered into the parent's blocks and later
   outlined (`codegen/shared.rs` `create_outlined_function`), which declares the
   outlined function I64 for a `nil`/`void`/`bool` body. `HirStmt::Return`
   lowering (`mir/lower/lowering_stmt.rs`) always used the ENCLOSING
   function's state: its `return_type` for boxing/unboxing, plus its contracts,
   defers and drops. A bare `return` therefore became `Return(None)` in an
   I64-declared function.
2. **sspec `it` on the JIT spec entry.** This is not a lambda.
   `hir/lower/stmt_lowering.rs` inlines the body into `main` between
   `rt_bdd_it_start_rv` and `rt_bdd_it_end`. A `return` there was `main`'s own
   `Return(None)` in a non-void `main`. Without the trap it would still have
   skipped `rt_bdd_it_end` and every later example.

## Fix (Rust seed, MIR lowering)

- `MirLowerer::lambda_frames` records the return type each lambda's outlined
  function declares. One rule, `codegen::lambda_outlined_return_type`, is also
  used by `create_outlined_function`. `lower_lambda_return` types the value by
  that frame and skips the parent's contracts, defers, drops and array
  releases.
- A bare `return` gives tagged nil for a nil/void/`any` body and `0` (false)
  for a bool body. For a raw value body (`i64`, `f64`, a handle) it keeps the
  fail-fast trap, because there is no honest value to return.
- `MirLowerer::example_scopes` reserves an exit block after
  `rt_bdd_it_start_rv`. Lowering continues there before `rt_bdd_it_end`. A
  `return` in the example body jumps to that block (`lower_example_return`).
  When a lambda and an example are nested, the innermost one owns the
  `return`.

Spec: `test/01_unit/compiler/driver/jit_lambda_early_return_spec.spl`, with
fixtures in `test/fixtures/jit_lambda_early_return/`. On `b71aa5634bc1117e` it
passes 1 of 3; on the fixed staged seed it passes 3 of 3.

## Still open

- `test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl` keeps its
  `if/else` form until `bin/local/simple` is redeployed from a seed carrying
  this fix.
- A `return` at `describe` level (outside any `it`) is not handled on the JIT
  spec entry.
- Interpreter divergence, not fixed here: under `SIMPLE_EXECUTION_MODE=interpret`,
  a bare `return` inside a `.filter(\x: ...)` lambda ends `main` silently (exit
  0, later prints missing). The JIT now gives `kept=[2, 4]`.
