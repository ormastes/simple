# Interpreter: min() and max() over an array of optionals answer the first element

**Status:** CLOSED (P1)

val c: [i64?] = [Some(5), Some(2), Some(9)]: on the self-hosted interpreter c.min() and c.max() both answer 5. [Some(1), None, Some(3)]: both answer 1. [Some(3), None, Some(1)]: both answer 3. [None, Some(2)]: both answer nothing. No error, no warning: a wrong value. Cause as read in the source: _interp_minmax_value starts with elements[0] and replaces it only when _interp_value_lt says so, and that comparison is false for two option values, so the first element stays. Native code refuses the call loudly ('mir: unsupported in stage2: array.min() over a non-primitive element type (only integer, float, bool and text elements are lowered); write the loop'). The ruling on decision 38, second point, names min and max among the built-in reads that return the flat T?; what order a None element has is not said there. Until that is said, the interpreter should refuse as native does, or compare the present values and skip None.

## Resolution (2026-12-25)

Fixed in `src/compiler/70.backend/backend/interpreter_control.spl`: `_interp_minmax_value` and array `min()`/`max()` dispatch now fail closed with `BackendError.type_error` when the declared array element type is `Optional` or when any runtime element is optional/non-orderable or heterogeneous, matching native MIR lowering refusal instead of silently returning `elements[0]`. Verified by `test/01_unit/compiler/70.backend/interpreter_minmax_optional_repro_spec.spl` (3/3 PASS) and `test/01_unit/compiler/70.backend/interpreter_minmax_optional_prevention_spec.spl` (3/3 PASS).

## Evidence

2026-12-24: probes ~/.cache/c21f/values4-keep/ifvalnone/o4.spl and o5.spl on the interpreter of branch work/rel100-interp-read-flat-option-c21f (base release 7b46d6b671e; min and max are not touched by that branch): o4 gives 13 13 0 0 0 0, o5 gives 11 11 0 0 15 15, where each entered case returns the value + 10. Native: the refusal above, both files.

The cause is read from the source, not proven by a changed run.
