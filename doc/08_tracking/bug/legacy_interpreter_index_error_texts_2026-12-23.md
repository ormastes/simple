# The legacy interpreter has its own index errors and refuses `xs[-1]`

**Status:** VERIFICATION PENDING (P3)
**Date:** 2026-12-23
**Updated:** 2026-12-24 — normalized negative indices and aligned out-of-bounds error text in `access_literal_assign_eval.spl` and `value_places.spl`; verified with `test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl` (`4/4 PASS`) and `test/02_integration/compiler/data/attr_eval_order_parity_spec.spl` (`5/5 PASS`). Pending Stage 2 verification.

Every other lane says "array index out of bounds: index is I but length is N", and `xs[-1]` is the last element there. The legacy
interpreter in `src/compiler/10.frontend/core/interpreter` differs:

| Place | Text |
| --- | --- |
| `_EvalOps/access_literal_assign_eval.spl:514` (read) and `:906` (compound assignment) | `array index out of bounds: I` |
| `value_places.spl:69` (nested write) | `array index out of bounds in mutable path` |

A negative index takes the same error path, so `xs[-1]` is refused. This was read in the source, not run.

**Where it is still used.** The only code in `src` that runs a program with it is `core_interpret` in
`src/app/test_runner_new/inprocess_probe.spl`, and no import of that file was found in `src`, `scripts` or `bin`. 139 files under
`test/` import a module of its directory. The compiler itself uses only helper modules from there (module resolution, hashes, values,
the array method list), not the evaluator.

Repair: the common text and the negative index, or remove the evaluator with its tests.
