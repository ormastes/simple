# Cranelift native: f32 argument through a trait-typed call is wrong

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P2, open.

```simple
trait Shape:
    fn area(s: f32) -> f32
struct Sqr:
    w: f32
impl Shape for Sqr:
    fn area(s: f32) -> f32:
        self.w * self.w * s
fn use_shape(s: Shape, k: f32) -> f32:
    s.area(k)
fn main():
    val g: f32 = 1.25
    val sq = Sqr(w: 1.5)
    print "{sq.area(2.0)} {use_shape(sq, g)}"
```

`use_shape(sq, g)` is `2.8125` on the interpreter, JIT and LLVM native, and
`1.25` on Cranelift native (the argument `k` comes back unmultiplied, i.e.
the dynamic-dispatch path loses the receiver's field or the f32 argument).
Measured 2026-12-09 on the `work/llvm-pow-f32-20261209` seed (interpreter,
JIT, LLVM `4.5 2.8125`; Cranelift native `4.5 1.25`): the direct call
`sq.area(2.0)` is right, only the trait-dispatched call is wrong. Not
investigated.
