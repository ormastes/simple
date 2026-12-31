# Native: `val r: i64 = <f64 expression>` stores a heap address

- **Filed:** 2026-12-31
- **Status:** open
- **Area:** self-hosted native compile (rc87, linux aarch64, `--format=native --release`)
- **Related:** `float_passed_to_int_typed_param_or_return_engines_disagree_2026-11-24.md`,
  which made parameters and returns a type error. Typed local bindings are not
  covered by it.

## Repro

```simple
class Holder:
    pixels: [i64]

impl Holder:
    me put(i: i64, x: f64, y: f64):
        val implicit: i64 = (x * 0.25 + y * 0.5) * 255.0
        val explicit = ((x * 0.25 + y * 0.5) * 255.0).to_i64()
        self.pixels[i] = implicit * 256 + 255
        self.pixels[i + 1] = explicit * 256 + 255

fn main():
    var h = Holder(pixels: [0; 8])
    h.put(0, 0.7, 0.3)
    print "implicit={h.pixels[0]} explicit={h.pixels[1]}"
```

Measured: `implicit=281473013776449 explicit=21247`, and another implicit value
at every call. No diagnostic. The interpreter of the Rust seed converts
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
