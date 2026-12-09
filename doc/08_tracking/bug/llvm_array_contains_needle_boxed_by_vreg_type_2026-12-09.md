# LLVM native: `xs.contains(t.len() + 8)` misses: the needle is boxed by the vreg map

Status: OPEN, P2 (db row `BUG-LLVM-ARRAY-CONTAINS-NEEDLE-BOXED-BY-VREG-TYPE-20261209`).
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
