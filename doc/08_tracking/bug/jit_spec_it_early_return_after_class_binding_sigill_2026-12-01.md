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
  that frame, runs only the lambda's own defers, and skips the parent's contracts, drops and array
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

## Follow-up fixes (review of #13451)

- **Lambda defers.** A `defer` inside a lambda body was pushed onto the
  function-wide defer stack and never popped. It therefore ran at the PARENT's
  exits, not the lambda's. The baseline printed `lambda-defer` twice and after
  `ld-r=5`. `lower_lambda_expr` now records the defer depth on entry. The
  lambda's own defers run on its tail exit and on each `return`
  (`emit_deferred_blocks_from`), and the stack is truncated before the parent
  resumes.
  - Array releases and drops are deliberately not emitted on a lambda
    `return`. `array_move.rs` disqualifies lambda bodies from the S2 release
    analysis, and return-edge drops are scalar no-ops.
  - The spec pins the order `lambda-defer, ld-r=5, tail-defer, ld-t=7`.
- **Generator/future bodies** are outlined into their own function.
  `lower_outlined_body_expr` hides the enclosing lambda and example scopes
  while lowering them, so a `return` there can never jump to an example exit
  in the parent.
  - Probe: `future(\: ... return 5 ...)` inside an `it` routes correctly,
    because its argument is a lambda.
  - The awaited value is a handle-like integer on both the baseline and the
    fix (todo 703).

## Interaction with block-end object release (#13452)

An `it` body is spliced into the enclosing statement list. An example-scoped
`return` jumps forward to `rt_bdd_it_end`, past `Let`s that the S1 release
walk (`array_move.rs` `ExitReleaseWalk`) assumes have run. With an `it`
inside a loop, the loop body's block-end release then freed `b`'s slot, which
still held the previous iteration's instance, a second time. glibc aborts with
`free(): double free detected in tcache 2` (exit 134) on the seed built
without the deny.

`ExitReleaseWalk::list` now denies the `Let`s declared directly in a statement
list that holds `rt_bdd_it_start_rv`. Those class/array locals are never
released: they leak, as they did before #13452. `Let`s in nested lists are
released only at their own list's end or exits, which the jump skips, so at
worst they leak too.

The returned-struct release plan (`returned_struct_free.rs`
`compute_struct_return_releases`: a `Let` bound to a call that returns a
fresh struct, freed at list end or on a `return`) is a separate mechanism
and had the same hole (reviewer repro: `val b = mk(...)` in the loop, exit
134 on seed `bb02cc54`). It now skips any statement list that holds
`rt_bdd_it_start_rv`. Audit of list-end/exit release paths:
`emit_block_array_releases` (S1/S2 arrays, strings, objects: denied in
`ExitReleaseWalk`) and `emit_block_struct_releases` /
`emit_exit_struct_releases` (denied here). Parameter-copy frees are keyed to
the function's `Return` blocks, which an example `return` never creates.
Fixture: `it_loop_struct_return.spl`.

`SIMPLE_MEM_HARDEN=1` did not reveal the double free: its quarantine refused
a second free of a quarantined block without reporting it. Since todo 704
(2026-12-02) it prints `SIMPLE_MEM_HARDEN: double free of block <addr>` and
exits 86. The spec runs `it_loop_release.spl` both plain and hardened.

## Still open (tracked)

- todo 699: a `return` at `describe` level on the JIT spec entry.
- todo 700: a bare `return` in a lambda with a raw value body (`i64`, `f64`,
  handle) still hits the fail-fast trap.
- todo 701 / bug `interp_lambda_bare_return_ends_main_2026-12-01`: under the
  interpreter, a bare `return` inside a `.filter(\x: ...)` lambda ends `main`
  silently (exit 0). The JIT gives `kept=[2, 4]`.
- todo 702: the interpreter never runs a `defer` registered inside a lambda.
- todo 703: `await(future(\: ...))` prints a handle-like integer under the JIT.
- todo 704 (CLOSED 2026-12-02): `SIMPLE_MEM_HARDEN=1` silently swallowed a second free of a
  quarantined block, so hardened runs cannot detect double frees.
- `test/01_unit/lib/gpu/engine2d/vulkan_named_retry_spec.spl` keeps its
  `if/else` form until `bin/local/simple` is redeployed from a seed carrying
  this fix.
