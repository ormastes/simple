# MIR refuses ordering on a `unit` that is not i64-backed

- **Date:** 2026-11-30
- **Status:** partially fixed 2026-12-06 (lane p3-k1) — f64-backed units lower to a float payload compare; f32/narrow-int stay refused (see update below)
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

## Update 2026-12-06 (lane p3-k1) — f64 arm implemented; f32/narrow ints stay refused

Status: partially fixed. The same-unit ordering arm in
`src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` now admits an
f64-backed `unit` pair (same canonical unit symbol, underlying tag
`TYPE_F64`) and lowers it to a float payload comparison:

- `binary_operand_i64_unit_symbol_v1` generalized to
  `binary_operand_tagged_unit_symbol_v1(operand, local, want_tag)`; the i64
  entry point is unchanged for existing callers.
- New `unit_order_f64_payload` (float twin of `unit_div_payload_word`): a raw
  f64 local is itself; a one-field record wrapper is a pointer, so its f64
  field 0 is loaded (an i64 load + compare would order the bit pattern, not
  the value); any other word is bit-cast, preserving payload bits.

Still refused, pinned by the spec: f32-backed and narrow-int-backed units
(their payload needs a width/signedness-correct load, still unverified),
unit-vs-raw-float, and two different f64 units. The user-`__lt__` guard is
unchanged and covers the float arm (it runs before either payload path).

Spec: `test/01_unit/compiler/mir/unit_same_unit_ordering_compare_spec.spl` —
the float refusal example flipped to "lowers an ordering on an f64-backed
unit to an f64 payload comparison" (errors empty, `lt;`, `param lt param`),
plus three new refusal examples (f32, raw-float, mixed f64 units).
Tier unchanged: MIR-shape on the interpreter, the same evidence tier the
i64 fix used; native execution of an f64 BinOp compare is the ordinary
float-`<` backend shape every program already exercises.

Remaining for full closure: f32 + narrow-int payload loads with
width/signedness handling, and the `<=`/`>=` derivation from a user `__lt__`
noted above.

Update 2026-12-06 (lane p3-k1): f32 and narrow-int arms LANDED — the
"Remaining for full closure" line above is resolved except the `<=`/`>=`
derivation. f32 (#14884): f32 has no primitive type tag (parses to
TYPE_NAMED_BASE + id), so the arm matches the unit's resolved underlying
NAME; f32 unit params arrive as inline one-field Struct values (the flat
scalar system has no f32 word), so the payload is an f32 field-0 extract.
Narrow ints (#14891): the fixed-width primitive tags (TYPE_I8..TYPE_U32)
map to the exact MirType, so the emitted compare inherits the declared
signedness (u8 unsigned, i32 signed); same three-shape width-correct
payload (exact-kind scalar passthrough / box-pointer record narrow load /
inline Struct field-0 extract), every other word shape fail-closed.
Spec now 12/12 with u8 + i32 positive pins (shape `field0 lt field0`);
witnesses unit_comparison_plain_bool 7/7, unit_div_remainder_native 8/8,
unit_range_cast_native 14/14. Still open: the `<=`/`>=` derivation from a
user `__lt__` (design question — the total-order assumption needs owner
input).
