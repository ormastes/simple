# Native lanes print an f32 with its f64-widened digits

Found reviewing `work/llvm-pow-f32-20261209` (2026-12-09). P3, open.

```simple
fn twice(x: f32) -> f32:
    x + x
fn main():
    print "{twice(0.1)}"
```

Cranelift native and LLVM native print `0.20000000298023224` (the f32 value
widened to f64 and printed with f64 shortest-repr digits). An f32 should
print the shortest digits that round-trip at f32 precision (`0.2`). Values
exactly representable in f32 (1.5, 7.0) are unaffected, which is why
`test/fixtures/native/pow_f32_matrix` only uses those.

Measured 2026-12-09 on the `work/llvm-pow-f32-20261209` seed: interpreter and
JIT print `0.2`; Cranelift native and LLVM native print
`0.20000000298023224`. Same class: an f32 loop accumulator prints `-0.65` vs
`-0.6499999761581421`, and an f32 `sqrt` result prints `1.118033988749895`
(interpreter, computed at f64) vs `1.1180340051651` (native, at f32) — the
interpreter may not round f32 arithmetic to f32 at all.

## Resolution (2026-12-11, lane `kimi-win-rel100-sub1-lane8`)

Re-measured on the Rust seed at `eb775db7603` (Windows x86_64): the seed JIT
also printed `0.10000000149011612` / `0.20000000298023224` (the pure-Simple
compiler had wired `rt_raw_f32_to_string` in TODO 889, but the Rust seed's MIR
lowering had not).

- Seed MIR lowering (`lowering_expr_builtin.rs`, `lowering_expr_ops.rs`,
  `lowering_expr_method.rs`): `f32` arguments to `print`/`println`/`eprint`,
  `"{expr}"` interpolation (`emit_to_string`), `rt_value_to_string`, and
  `.to_string()`/`.to_text()` now call `rt_raw_f32_to_string` directly instead
  of `BoxFloat` (which widens to `f64`), and its result is classified as fresh
  text (`array_move::is_fresh_string_expr`) so it is released after use.
  `rt_raw_f32_to_string` is registered in `runtime_sffi.rs` and
  `elf_utils.rs`. The LLVM backend (`#[cfg(feature = "llvm")]`, not built on
  this host) consumes the same MIR and declares `rt_raw_f32_to_string` through
  `runtime_sffi::spec_for_target` (`llvm/functions/calls.rs`, `f64_params_as_double`),
  promoting the `f32` argument to C `double`, so it needs no LLVM-specific edit.
- Interpreter `f32` rounding (`node_exec.rs`, `function_exec.rs`, `value.rs`,
  `literals.rs`, `ops.rs`, `primitives.rs`, `method_dispatch.rs`, `math.rs`):
  `f32`-declared locals, parameters, fields, returns and reassignments now
  narrow `Value::Float` to `Value::Float32`; an untyped float literal beside an
  `f32` operand takes `f32` width (matching HIR literal typing); and `f32` math
  methods/builtins return `Value::Float32` narrowed from the same `f64` libm
  entry the native `f32` math lowering uses.
- Verified on Windows x86_64: interpreter, seed JIT and Cranelift native
  (`SIMPLE_NATIVE_BUILD_RUST=1`) all print `direct=0.1`, `call=0.2`,
  `sqrt=1.118034`, `acc=0.6500001` (13 x `0.05f32`).
- Pins: `src/compiler_rust/compiler/tests/f32_shortest_print.rs` and
  `test/01_unit/compiler/interpreter/f32_shortest_roundtrip_spec.spl`.
