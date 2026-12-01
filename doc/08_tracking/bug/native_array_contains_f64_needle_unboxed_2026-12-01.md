# Compiled lanes: `[f64].contains(x)` is always false (needle passed unboxed)

Date: 2026-12-01. Found by: Lane H2 (record on its unmerged branch); refiled
and fixed by Lane O (`work/fix-f64-contains-format-20261201`).
Status: fixed on the branch, pending review (see Fix). Severity: wrong value (JIT and
`compile --native`; the tree-walking interpreter was never affected).

## Repro

```simple
fn main():
    val b = [1.0, 11.0, 3.0]
    val x = 11.0
    print "{b.contains(x)} {b.contains(11.0)} {b.index_of(x)}"
```

Base `5cdbf19f94d`, seed `f43f68c218e` (`compile --native` and `run`):
`false false 1`. Expected `true true 1`. Typed `val a: [f64]` behaves the
same. `SIMPLE_EXECUTION_MODE=interpret` prints `true true 1`.

## Root cause

Not the runtime. Both `rt_contains` twins (`src/runtime/runtime_native.c`,
`src/compiler_rust/runtime/src/value/collections.rs`) already compare floats
by value through `rt_native_eq` / `rt_value_eq`, including two separate
heap/slab boxes of the same double. The needle never arrived as a float:

- `index_of` has a MIR arm (`mir/lower/lowering_expr_method.rs`) that boxes an
  int or float needle for an array receiver, which is why `index_of` worked.
- `contains` had no such arm. The Cranelift method path
  (`codegen/instr/closures_structs.rs`, `box_dict_key`) tags only INT needles
  for `rt_contains`, so a raw f64 bit pattern reached the runtime and was read
  as a tagged word that matches nothing.

## Fix

`lowering_expr_method.rs`: for `contains` on an array receiver with an
`f32`/`f64` needle, emit `BoxFloat` before the call (same as `index_of`).
Ints stay on the existing codegen tagging path (boxing in MIR too would tag
them twice). Dict float keys stay raw by design (the dict `contains` arm
documents why), so the arm is gated on `receiver_is_array`.

## Equality semantics (same as `==`)

Measured with the rebuilt seed on interpret / JIT / native:

- `1.0` is a member of `[1.0]`.
- `-0.0` is a member of `[0.0]` (IEEE equality; `-0.0 == 0.0` is true).
- NaN is not a member when the needle is a fresh or re-boxed value
  (`[1.0, nan].contains(nan)`, `.contains(0.0 / 0.0)`): false on all lanes,
  matching `nan == nan` being false.
- **Known gap, not fixed:** an `any`-held NaN looked up with the very same
  handle (`val held: any = arr[0]; arr.contains(held)`) is found on JIT and
  native (interpret: not found). Both runtimes' equality takes an identity
  fast path (`left == right`, `rt_core_eq_leaf` in C, `value_eq_inner` /
  `rt_native_eq` in Rust) before the float check. Closing it costs a float
  probe on every identical comparison (the Rust probe takes the heap-registry
  lock), so it was left for a separate decision.
- Int needle in a float array: `[1.0, 2.0].contains(one)` with `one = 1` is
  false on all three lanes (no implicit conversion; owner decision: float/int
  mixing is a type error). Note `1.0 == one` itself already diverges: false
  on interpret, true on JIT and native. That `==` divergence predates this fix
  and is not changed by it.

## Note for Lane H2 (packed typed `[f64]`)

Typed `[f64]` passes today because it is not stored packed. Both `rt_contains`
twins route a packed array through a numeric word compare that rejects a
non-integer needle (C `rt_array_index_of` packed arm; Rust
`packed_words().needle`). Once f64 arrays are packed, the boxed float needle
this fix sends will miss. A packed-f64 `contains` / `index_of` must decode the
boxed float and compare as doubles; a bit compare gets -0.0 and NaN wrong.

## Evidence

- Spec `test/01_unit/bugs/f64_contains_and_format_spec_spec.spl`: the test
  runner executes it on the interpreter (12/12 green; base seed 7/12).
- JIT and native evidence is the probe
  `test/01_unit/bugs/f64_contains_and_format_probe.spl`, run with `run` (JIT)
  and `compile --native`: all checks green, base seed red on the contains rows.
- `x in arr` / `not in` with a float needle: true / true on JIT and
  interpret. AOT native still rejects `in` as `CollectionOps`
  (`compilability.rs`), unrelated to this bug.
