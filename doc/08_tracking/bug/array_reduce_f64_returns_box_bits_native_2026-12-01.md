# `[f64].reduce` returns float-box bits instead of the folded value (native, seed)

Date: 2026-12-01. Lane: Rust seed `compile --native`, C runtime.
Status: open. Reproduces on `release/1.0.0` @ `8d4ca4bdfbf` with boxed arrays
and is unchanged by the packed `[f64]` lane, which is how it was found
(boxed-vs-packed differential, `doc/03_plan/compiler/native_codegen/unboxed_f64_array_storage.md` § 10).

```simple
fn main():
    var e: [f64] = [0.0, 0.5, 11.0]
    val r: f64 = e.reduce(0.0, \acc, x: acc + x)
    print(r)                                       # a subnormal that changes per run (expected 11.5)
    print(e.reduce(0.0, \acc, x: acc + x))         # <value:0x...>
```

The result prints as a heap address: the accumulator comes back as a float box
and is read as a raw double. Not investigated further. (The sibling defect
found in the same differential, `[f64].contains(x)` always false, was fixed by
PR #13382.)
