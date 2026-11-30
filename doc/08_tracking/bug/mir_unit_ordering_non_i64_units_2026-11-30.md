# MIR refuses ordering on a `unit` that is not i64-backed

- **Date:** 2026-11-30
- **Status:** open
- **Severity:** P3. No known source hits it; it is a fail-closed refusal, not a miscompile.
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`
  (`binary_operand_i64_unit_symbol_v1` and the not-dispatched arm of struct operator lowering).

## Observation

`unit Ratio: f64` with `a < b` fails MIR lowering with `unresolved method call:
operator overload for struct Ratio`. The same holds for units over `i8`..`u64`
and `f32`. The unit operator matrix (`30.types/units/unit_ops.spl`) allows
comparisons for every unit role, so the type checker admits what MIR refuses.

Pinned as a refusal by "still refuses an ordering on a float-backed unit" in
`test/01_unit/compiler/mir/unit_same_unit_ordering_compare_spec.spl` (Rust seed
interpreter, diagnostic tier).

## Why it was left out

The fix for `arm64_native_unit_ordering_lifecycle_journal_2026-11-29.md`
compares payload words through `unit_div_payload_word`, which loads or bit-casts
an **i64**. A float payload needs a float load and a float compare, and a
narrower integer needs its own width and signedness. Neither was verified, so
only i64 is admitted.

## Related gap, same arm

A unit that declares `__lt__` / `__gt__` gets `<` / `>` through its method, but
`<=` / `>=` have no dunder and are refused. Deriving them from the user's
method is not implemented.

## Next steps

1. Extend the payload helper per underlying type tag (width, signedness, float).
2. Add positive examples per tag to the spec above and flip the float refusal.
