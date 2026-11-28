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
lambdas via `exec_lambda_with_values`. Write-back and AOP behave as before.

## Tests

- src/compiler_rust/compiler/tests/call_arg_single_evaluation.rs
- test/01_unit/compiler/95.interp/call_arg_single_evaluation_spec.spl
