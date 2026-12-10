# Cranelift (JIT and native): an f32 enum payload reads 0.0

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-10). Measured on that branch's seed. P2, open.

```simple
enum E:
    A(f32)
    B
fn pay(e: E) -> f32:
    match e:
        E.A(v): v
        E.B: 0.5
fn main():
    val g: f32 = 1.25
    print "{pay(E.A(g))} {pay(E.B)}"
```

Interpreter and LLVM native: `1.25 0.5`. Cranelift JIT and Cranelift
native: `0.0 0.0` (even the `E.B` arm's literal 0.5 reads 0.0, so the
f32 return of the match is lost too, not only the payload). Not
investigated.
