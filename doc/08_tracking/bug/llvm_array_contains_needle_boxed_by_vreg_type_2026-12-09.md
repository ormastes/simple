# LLVM native: `xs.contains(t.len() + 8)` misses: the needle is boxed by the vreg map

Status: FIXED 2026-12-09 on branch `work/cranelift-inline-get-20261209`, P2 (db row `BUG-LLVM-ARRAY-CONTAINS-NEEDLE-BOXED-BY-VREG-TYPE-20261209`).
Found 2026-12-09 while fixing
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

```simple
val xs: [i64] = [1, 2, 18]
val t = "0123456789"
print "{xs.contains(t.len() + 8)}"
# interpreter, JIT, Cranelift native: true; LLVM native: false
```

LLVM boxes the `rt_contains` needle in `build_wrap_membership_needle` only
when its vreg map types the needle as int. That map leaves a text `len()`
result untyped, so the raw 18 is compared against tagged elements. The
same happens on release/1.0.0 `f49dc387f90`.

Fix direction: the same as `get`. Decide the needle box in MIR lowering from
the needle's HIR type, then drop the backend guess. Settle the float-needle
contract first: Cranelift passes an f64 needle raw, while LLVM boxes it.

## Fix (2026-12-09)

MIR lowering (`mir/lower/lowering_expr_method.rs`) now lowers an array
`contains` with an int-typed HIR needle to `Call rt_contains(xs, boxed)`.
The needle is boxed by `box_runtime_key_by_hir_type`. Other needle types keep
the generic path, because the float-needle contract still differs between
the backends.

The Cranelift text, dict and tuple `len` I64 stamps were added on this
branch for this same needle. They are no longer needed and are reverted.

The 9-row `contains` probe covers print, `if`, `not`, a method needle, an
untyped needle, u8, u64, text and a lambda. At the tip it had 4 wrong rows on
each compiled lane; after the fix there are 0 on every lane. The
MIR test `get_index_decided_in_mir::array_contains_int_needle_is_boxed_in_mir`
is red at release `ce2d6525921` and green after. The spec probe's
`contains.inline` / `contains.inline_miss` rows were red on the tip JIT.
