# An integer literal that f32 cannot hold is rounded natively as the fallback of an `f32?`

**Status:** FIXED (P2, 2026-12-26 rel100-lane-c27, `2e7975c9c8`, `test/01_unit/compiler/20.hir/f32_optional_inexact_int_fallback_spec.spl`)
**Found:** 2026-12-24, review 101 of `work/rel100-f32-literal-c21f`

## What is wrong

```simple
fn big() -> i64:
    val o: f32? = None
    val v = o ?? 16777217
    v as i64
```

`big()` gives 16777217 on the HIR interpreter and 16777216 natively (LLVM IR linked with the C runtime), on release and on the branch. Nothing is refused.

## Expected

By decisions 13 and 26 an integer literal enters an f32 only when f32 holds it exactly (24 significant bits); otherwise it is an error, as `x + 16777217` beside an f32 `x` is (E-HIR-F32-LITERAL).

## Notes

- HIR lowering casts a literal fallback of an `f32?` to f32 only when it is exact; this one is left as it is, and native code rounds it in the merge slot of `??`.
- Not run: Cranelift, a self-hosted binary.
