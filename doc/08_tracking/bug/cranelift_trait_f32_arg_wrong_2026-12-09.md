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

## Root cause and fix (2026-12-11, `kimi-win-rel100-sub1-716bd966`)

Reproduced on Windows x86-64 (`x86_64-pc-windows-gnu`): Cranelift JIT printed
`4.5 0.0`. `build_mir_signature` (`codegen/shared.rs`) declares every user
function with the uniform `I64` ABI (`(I64 self, I64 s) -> I64`, promoting
`f32` to `f64` and bitcasting to `I64` on return). `compile_method_call_virtual`
(`codegen/instr/closures_structs.rs`) instead built its indirect-call
signature from `type_id_to_cranelift` (`(I64 self, F32 s) -> F32`), so the
callee read a GP register that never received the argument and the caller read
an XMM register the callee never wrote. The indirect signature now uses
uniform `I64` params/return; `indirect_call_with_result` adapts float args
into `I64` and `body.rs` decodes the `I64` result back to `return_type`.
Regression tests: `compiler/tests/trait_f32_dispatch_jit.rs` and
`test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl`.
