# Seed evaluates a call argument twice after an unscored overload probe (2026-11-28)

Status: verification-pending (seed fix on `work/seed-arg-eval-once-20261128`).

## Symptom

`reverse_reference_shard_decode_v1` (src/compiler/00.common/cache_contract/reverse_reference_shard_v1.spl)
rejects a freshly encoded, valid shard with `unknown_rr_coverage`:

```simple
val coverage = semantic_coverage_from_tag_v1(reader.read_u8())
```

`reader.read_u8()` runs twice, the offset advances by 2 and the decoder reads
the byte after the tag. Binding `val t = reader.read_u8()` first works.
Red specs: test/02_integration/compiler/cache/generic_rr_edit_rebuild_spec.spl
("a flipped shard byte fails decode closed") and
test/03_system/compiler/feature/generic_rr_hir_variant_obj_spec.spl (REQ-GRR-008),
on seed `simple-local-20261128f.exe`.

## Root cause

`evaluate_identifier_user_call` (src/compiler_rust/compiler/src/interpreter_call/mod.rs),
Priority 4: when `FUNCTION_OVERLOADS[name]` has more than one entry it evaluates
the arguments to score candidates. An imported fn is commonly registered twice
(once per registration pass of its module), so ordinary imported calls take this
path. If nothing scores, the probe fell through to Priority 4.5 / 4.9 / 5 / 6,
which received the unevaluated `args` and evaluated every argument expression a
second time.

Trigger: `read_u8() -> i64` returns a `u8`-typed runtime value, and
`value_matches_type(u8, i64)` is false, so neither the import-bound candidate
nor any overload scores. An `i64`-valued argument, a literal argument, or a fn
declared in the caller's own module does not reach the fall-through.

## Fix

The probe's values are kept (`pre_evaluated`) and every later priority consumes
them: Priority 5 runs `exec_function_with_values_and_writeback`, and the
env-callable priorities go through `call_value_as_callable_once`, which runs
function values via the new `exec_function_with_values_and_captured_env` and
lambdas via `exec_lambda_with_values`. AOP before/after still wraps the call;
mut-container write-back next to a u8 argument was probed green on the fixed seed.

Second source, fixed too: `capture_argument_places` (function_exec.rs) resolves
each argument as a write-back place, and `resolve_place` evaluates index
expressions, so `f(xs[c.next()])` ran `c.next()` twice on EVERY call path.
Places were also resolved for ALL arguments before any was evaluated, so
`f(c.calls, xs[c.next()])` read `c.calls` after `c.next()` ran (pre-existing).
Now one left-to-right pass (`evaluate_argument_with_place`, used by
`bind_args_with_places` and by the overload probe) resolves each argument's
place at its turn (indices run once) and, when an index is impure, reads the
value through that place with the already-computed index values bound to
hidden names. Values and places go to the `_with_values` entry points, so
`f(xs[c.next()])`, `f(g(), grid[grid.len() - 1])` and `f(m[ks[0]])` keep
write-back, an index of any value type works, and source order holds.

Raw-args arms (mock, bitfield, class constructor, context, aliased extern,
`Value::Constructor`) fail closed with an internal error (and a
`debug_assert!`) if reached with pre-evaluated values.

Related, filed separately: seed_return_value_not_coerced_to_declared_type_2026-11-30,
seed_imported_fn_registered_twice_in_function_overloads_2026-11-30,
seed_mut_nested_array_element_write_back_gap_2026-11-30. The self-hosted
eval.spl <-> eval_units.spl import cycle that kept the core twin spec from
loading was fixed upstream by 7f0ab3c4d22 (eval_state leaf module).

## Tests

- src/compiler_rust/compiler/tests/call_arg_single_evaluation.rs
- test/01_unit/compiler/95.interp/call_arg_single_evaluation_spec.spl

## Evidence (2026-11-28, Windows)

- Rust test `call_arg_single_evaluation`: RED on base `4a0811e50b3` (207 / 21),
  GREEN with the fix (107 / 11).
- `call_arg_single_evaluation_spec.spl` (5 original examples): 0/5 on `simple-local-20261128f.exe`
  ("expected 2 to equal 1"), 5/5 on `simple-local-20261128h.exe`.
- Final `-h` (sha256 5d86c441...): call_arg_single_evaluation_spec 6/6 (incl. the index case),
  generic_rr_edit_rebuild_spec 10/10, generic_rr_hir_variant_obj_spec 9/9.

## Self-hosted interpreter

`compiler.frontend.core.interpreter` (eval_calls.spl `eval_call`) resolves the
callee from declaration tables first; `_own_import_score` evaluates only
literal / identifier arguments, and `eval_function_call` evaluates each
argument once. `core_call_arg_single_evaluation_spec.spl` passes 2/2 on
`simple-local-20261128f.exe`. On seeds built from `4a0811e50b3` (with or
without this fix) every spec importing `compiler.frontend.core.interpreter.mod`
fails to load with `circular import: module compiler.core.interpreter.eval ...
cannot provide eval_had_error (imported from eval_units.spl)` -- a separate,
pre-existing loader regression (also reproduced on
`core_bdd_nil_matcher_spec.spl`), not caused by this fix.
