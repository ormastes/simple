# Native: `val r: i64 = <f64 expression>` stores a heap address

- **Filed:** 2026-12-31
- **Status:** open
- **Area:** self-hosted native compile (rc87, linux aarch64, `--format=native --release`)
- **Related:** `float_passed_to_int_typed_param_or_return_engines_disagree_2026-11-24.md`,
  which made parameters and returns a type error. Typed local bindings are not
  covered by it.

## Repro

```simple
fn main():
    val x = 0.7
    val implicit: i64 = (x * 0.25 + 0.15) * 255.0
    val explicit = ((x * 0.25 + 0.15) * 255.0).to_i64()
    print "{implicit} {explicit}"
```

Measured with the same expression stored through a class field and shifted by 8
bits: the implicit form gave 281473013776449 and other values on every call, the
explicit form 21247. No diagnostic. The interpreter of the Rust seed converts
(truncates), so specs pass.

## Effect

`ForwardRenderer3D` converted its four colour channels and the bounding box of
every triangle this way. A natively compiled Phong or unlit image therefore had
addresses for colours and lacked most of its triangles, while all specs passed.
The renderer now uses `.to_i64()`; the compiler still accepts the binding.

`test/05_perf/graphics_3d/bench_forward_reference_3d.spl` shows the difference:
its image hashes must be the same in a native build and in the interpreter.

## Fix direction

Reject a float in a binding with a declared integer type, as already decided for
parameters and returns, in both compilers. A smaller step is to insert the
saturating conversion.
