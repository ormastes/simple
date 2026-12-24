# The self-hosted HIR interpreter prints a u64 above the i64 range as a negative number

**Status:** VERIFICATION PENDING (P2; repaired on `release/1.0.0` by `#20114` / `7ba8e8d1d91`; awaiting rebuilt Stage-2 / native parity check).

## Symptom

```simple
fn un() -> u64: 5u64
print "{un() - 6u64}"      # self-hosted HIR interpreter: -1; right: 18446744073709551615
```

The interpreter holds every integer as a signed 64-bit `Value.Int`, and text conversion and interpolation format that word as signed whatever the static type of the expression is. Arithmetic, division and ordering of a u64 are right since `selfhosted_u64_divide_and_order_signed_2026-12-23` (they read the HIR type); only the text is wrong. Native code prints the unsigned value.

## Evidence

Reported by the reviewer of decision 12 on the HIR interpreter of `release/1.0.0` (Rust seed running `src/compiler` as source). **Not run again in this batch**: the specs of this lane compare integer answers, which are equal bit for bit, so they do not see it.

## Place

`src/compiler/70.backend/backend/interpreter_expr.spl` (interpolation and `to_text` of a `Value.Int`) with the type of the expression at hand (`expr.type_` is an unsigned 64-bit `Int`). Not small: the value loses its type when it is stored in a local, a field or a container, so a complete fix needs the same route as the narrow stores (`selfhosted_hir_interp_narrow_cast_store_keeps_wide_2026-12-22`).

## Acceptance

A spec that prints `un() - 6u64`, a u64 local, a u64 field and a u64 array element above 2^63 on the HIR interpreter and natively, with equal text.
