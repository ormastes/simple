# Integer `**` with a negative exponent differs across lanes

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, open.

```simple
fn ip(b: i64, e: i64) -> i64:
    b ** e
fn main():
    print "{ip(2, -1)}"
```

| lane | result |
|---|---|
| interpreter | error `negative exponent not supported for integers` |
| Cranelift JIT / native | 1 (the `imul` loop never runs) |
| LLVM native (`build_int_pow`) | 1, kept equal to Cranelift on purpose |
| `semantics::int_pow` (const-eval) | 0 |

Needs one owner decision (error, 0 or 1) applied to all four sites.
Recorded in `llvm_integer_pow_returns_base_2026-12-09.md`.
