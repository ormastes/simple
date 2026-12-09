# Interpreter: `u64::MAX as f32` / `as f64` is -1.0

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P2, open.

```simple
fn u2f32(u: u64) -> f32:
    u as f32
fn main():
    val umax: u64 = 18446744073709551615
    print "{u2f32(umax)} {umax as f32} {umax as f64}"
```

| lane | `u2f32(umax)` / `umax as f32` |
|---|---|
| interpreter | `-1.0` (and `2^63 as f32` = `-9223372000000000000.0`) |
| JIT | `18446744073709552000.0` |
| Cranelift / LLVM native | `18446744073709551616.0` |

`semantics::cast_rules::cast_int_to_numeric` converts the signed i64 view
(`value as f32`) for a u64 source. The JIT's digits also differ from the
native lanes (shortest-repr vs exact printing). Pinned out of
`test/fixtures/native/pow_f32_matrix` (it uses u64 values below 2^63).
