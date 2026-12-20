# Seed: empty `[]` in an if-arm tuple defaults to `[i32]`

- **Date:** 2026-12-11
- **Status:** CLOSED (2026-12-17; Cargo HIR tests, interpreter specs, seed JIT/interp probe, and Stage-2 LLVM native probe verified on linux_aarch64)
- **Found by:** PR #15946 (Stage 2 blocker E1003 at `src/app/cli/native_build_worker_entry.spl:158`)

## Repro

```
val runner: fn(Task) -> (i64, [text], text) = \t:
    if t.paths.len() > 0:
        (1, [], "failed")
    else:
        (0, t.paths, "")
run_loop(runner)
```

The untyped `[]` gets the default element type `i32`, the if-join keeps the first
arm, so the lambda result is `(i64, [i32], text)` and the argument check reports
E1003 against the declared `(i64, [text], text)`. The empty literal is not typed
from the other arm or from the expected result type.

## Workaround

Bind the literal to a typed local first: `val no_modules: [text] = []` and use
`no_modules` in the tuple (applied in `task_runner`).

## Tests

`fn_arg_mismatch_names_the_differing_result_position` pins the premise with
`expect_err`: when it starts lowering, delete it and close this bug.
`fn_arg_with_typed_empty_array_is_accepted` covers the workaround.
Related: `typed_empty_array_constructor_rejected_2026-08-10.md`.

## Root cause and fix (2026-12-11, Lane 2)

- **Root cause:** `lower_if` (`src/compiler_rust/compiler/src/hir/lower/expr/control.rs`)
  lowered `then_branch` / `else_branch` without propagating `expected_target_type`,
  and `lower_tuple` (`hir/lower/expr/collections.rs`) lowered every element with
  no expected type. Inside an arm tuple `(1, [], "failed")`, `[]` therefore
  defaulted to `[i32; 0]`. The sibling weak-empty join in `lower_if` only
  inspected top-level `[]` arms (`expr_is_empty_array_literal`), never tuple
  elements, so MIR allocated the empty array as a generic `[i32]` word array
  instead of the sibling/expected element representation (e.g. `[u8]` byte
  storage).
- **Fix:**
  1. `lower_if` threads `self.expected_target_type` into both arms (restoring it
     on every exit path), and `lower_tuple` threads matching `HirType::Tuple`
     element types into each element.
  2. Added `retype_tuple_arm_empty_arrays` / `retype_empty_array_against_type`
     in `control.rs`: when one `if` arm is a tuple (possibly through a do-block
     or nested `if`) containing a genuinely empty `[]` at a position where the
     concrete sibling tuple holds an array, the `[]` leaf is retyped to
     `[element; 0]` and the join slot to `[element]`. `[x; 0]` repeats
     (`ast_expr_tail_is_array_repeat`) and populated arrays are never retyped.
- **Tests:** `hir/lower/tests/conditional_empty_array_tests.rs` adds
  `if_arm_tuple_empty_array_takes_sibling_element_type`,
  `if_arm_tuple_empty_array_takes_expected_fn_result_element_type`, and
  `if_arm_tuple_array_repeat_keeps_its_element_and_mismatch_still_fails`;
  `fn_arg_signature_diag_tests.rs` (including the `empty_ok` repro) passes.

## Verification Update (2026-12-17, `carbon-p2w3-verify`, `linux_aarch64`)

- `CODE_SHA`: `003ff180198b623847df63e157525f67b35623f1`
- Rust Cargo `--lib`: `conditional_empty_array_tests` `29/29 PASS`; `fn_arg_signature_diag_tests` `23/23 PASS`.
- Interpreter (`simple-seed-tip` & `bin/local/simple`, `--no-session-daemon --mode=interpreter`):
  - `test/01_unit/compiler/hir/if_arm_tuple_empty_array_repro_spec.spl`: `2/2 PASS`
  - `test/01_unit/compiler/hir/if_arm_tuple_empty_array_prevention_spec.spl`: `2/2 PASS`
- Stage-2 `9320c88e` ARM64 LLVM native build (`bug9_llvm`) & `simple-seed-tip` JIT/interp probe: `rc=1 xs_len=0 ys_len=1 msg=failed` (`exit=0`).
- Closed with Tracking v2 §9/§10 receipts.
