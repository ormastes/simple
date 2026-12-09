# LLVM native: `f64.to_int()` and `x as i64` return the raw IEEE-754 bits

Status: FIXED (db row `BUG-LLVM-F64-TO-INT-RETURNS-IEEE-BITS-20261209`), lane
`work/llvm-f64-to-int-20261209`. Found 2026-12-09 while extending the
index-source matrix for
`llvm_array_get_untyped_index_tagged_into_rt_at_2026-12-09.md`.

## Repro

```simple
fn main():
    val fl = 8.7
    print "toint={fl.to_int()} cast={fl as i64}"
```

| lane | output |
|---|---|
| interpreter, Cranelift JIT, Cranelift native | `toint=8 cast=8` |
| LLVM native + C bundle (before) | `toint=4621087282649523814 cast=4621087282649523814` |
| LLVM native + C bundle (after) | `toint=8 cast=8` |

4621087282649523814 is the bit pattern of 8.7. As a result,
`ts.get(fl.to_int())` gave None on LLVM. Measured on aarch64 Linux.

## Semantics (unchanged, now on LLVM too)

The quick reference names no float -> int rule, so the interpreter's
`semantics::cast_float_to_numeric` (Rust `as`) is the contract, as already
pinned for Cranelift on 2026-11-24
(`compiled_float_to_narrow_uint_wraps_or_traps_vs_interpreter_saturates_2026-11-23.md`):
truncate toward zero, saturate to the target range, NaN -> 0. Measured on the
interpreter, JIT and Cranelift native: `1e20 as i64` = i64::MAX,
`-1e20 as i32` = i32::MIN, `inf` saturates high, `-inf` low, `NaN` = 0 for
every target, `300.7 as u8` = 255, `-8.7 as u8` = 0, `3e9 .to_i32()` =
i32::MAX. Implicit float -> int for params/returns stays a type error (owner
decision 2026-11-24); this record covers only the explicit forms.

## Root cause

MIR was right. For `val fl = 8.7` it emits
`MethodCallStatic f64.to_int` (MIR writes the receiver's HIR type into the
owner) and `Cast { from_ty: F64, to_ty: I64 }`. The LLVM backend ignored both
facts:

1. `compile_cast` (`llvm/functions/casts.rs`) had no float -> int arm. Its
   representation-only tail returned the f64 unchanged, so the first i64
   consumer applied `coerce_value_to_type`'s deliberate f64 -> i64 ABI
   bitcast. `as i64`, `as i32` and `as u8` all printed the bits.
2. The numeric cast method arm (`llvm/functions.rs` `MethodCallStatic`, and
   its `emitter.rs` twin) only reshaped integers. An i64 carrier took the
   `rt_to_int_dynamic` identity, and a FloatValue took the same ABI bitcast,
   so `to_int`/`to_i64` returned the bits. `to_i32` used plain `fptosi`
   (`fptoui` in the twin): right on aarch64 only because `fcvtzs` saturates;
   poison on NaN/out-of-range in LLVM IR, and wrong on x86_64.

The 2026-11-24 record `float_method_chain_to_i64_returns_bits_2026-11-24.md`
said LLVM was "not affected"; it was not built with `--features llvm` then.
That line is corrected.

## Fix

`LlvmBackend::compile_float_to_int` (`llvm/functions/casts.rs`) lowers every
explicit float -> integer conversion through `llvm.fpto{s,u}i.sat.iN.fM` at
the target width, then sign- or zero-extends to the runtime int width, so a
narrow result is the same number wherever it flows. It is called from
`compile_cast` (when `from_ty` is F32/F64, or the source is a FloatValue and
`from_ty` is not ANY/text) and from both method arms (when the MIR owner is
`f64.`/`f32.`, via `float_receiver_owner`, or the receiver is a FloatValue).
An i64 carrier of an F64 value is its IEEE bits and is bitcast back to f64
before the conversion, never converted as an integer. Integer receivers,
text `to_int` and erased receivers keep their previous paths.

## Truth table (aarch64, LLVM native + C bundle)

Fixture `test/fixtures/native/f64_to_int_matrix/main.spl`, 25 rows, 131
cells; `expected.txt` is the interpreter's stdout.

| shape (row) | base LLVM wrong | after |
|---|---|---|
| f64 local `8.7` / `-8.7` | 5/6, 6/6 | 0 |
| f64 field `300.7` | 5/6 | 0 |
| array element `8.7` / `3e9+0.5` | 5/6, 5/6 | 0 |
| f32 local `8.75` / `-300.5` | 0/6, 2/6 | 0 |
| f32 array element, f32 fn result | 3/4, 0/2 | 0 |
| expression `(a+b)`, `(a*b)`, `(a-b)` | 6/6 | 0 |
| f64 param: 8.7, -8.7, 0.5, -0.5, 300.7, 3e9, 1e20, -1e20, NaN, inf, -inf | 5-6/6 each (61/66) | 0 |
| user fn result `getf()` | 4/4 | 0 |
| user method result `h.get_v()` | 3/4 | 0 |
| lambda `\y: y as i32` | 0/1 | 0 |
| dict value `d["a"]` | 2/2 | 0 |
| **total** | **104/131** | **0/131** |

stdout md5 after: interpreter, Cranelift JIT, Cranelift native and LLVM
native all `4164c5c44c4eb2e4dbd39691d8961420`; base LLVM
`3ef4c6b097780e653e455d1b6145b43d`.

## Tests

- `casts.rs` `llvm_f64_to_int_cast_and_methods_convert_the_value`: builds
  `MethodCallStatic f64.to_int/to_i64/to_i32/to_u8/to_u64` and
  `Cast f64 -> i64/i32/u8/i16` through `compile_function`, JIT-runs them on
  the host over 11 inputs, and compares with Rust `as`; also asserts the
  `llvm.fpto?i.sat.*` intrinsics and no `rt_to_int_dynamic`. Red on base.
- `casts.rs` `llvm_f64_bits_carrier_cast_reinterprets_before_converting`:
  an i64 carrier of f64 bits casts to the value. Red on base.
- `casts.rs` `float_to_int_targets_and_owners_are_read_from_mir_names`.
- `compiler/tests/f64_to_int_matrix_engines.rs`: native Cranelift and (with
  `llvm`) native LLVM stdout must equal `expected.txt`.
- `test/01_unit/bugs/llvm_f64_to_int_value_conversion_spec.spl` (reproducer,
  3/3) and `llvm_f64_to_int_saturation_spec.spl` (prevention, 1/1), green on
  the self-hosted binary and on the seed. The sspec engine probe cannot drive the
  seed's `native-build --backend llvm`, so it pins the interpreter/JIT only;
  the LLVM carriers are the tests above.

`cargo test --release -p simple-compiler --lib` against base `1ac61bfa31d`
(aarch64; the `--features llvm` runs skip the known-SIGILL
`method_call_static_round_matches_interpreter_half_ties` on both sides):

- Without `llvm`: base 10 failed, head 10 failed, the same 10 (native_project
  runtime-bundle tests, an enum-discriminant MIR test and the parallel-RSS
  `string_eq_does_not_leak_a_runtime_string_per_call` flake).
- With `llvm`: base, with the two JIT tests above copied in, 32 failed; head
  30 failed. Head's 30 are exactly base's 30 pre-existing failures (rv32 tests
  on a host without the riscv32 target, web_compiler, native_project and
  others). The other 2 on base are the new tests, red.
- `cargo test --features llvm --test f64_to_int_matrix_engines`: 2/2 on head;
  the LLVM case fails on base.

## Out of scope, still open on LLVM native (not casts)

- An `f32` parameter or struct field arrives as garbage or 0 (`fn row32(x: f32)`
  prints `x=1.1e-44`; `H32(v: 300.5).v` prints `0.0`), so every conversion of
  it is wrong. Same before and after.
- An untyped parameter holding a float reads garbage (`pass_through(8.7)`
  prints `y=1.4e-307`); `pass_through(8.7).to_int()` was a heap word, now 0.
- `\y: y.to_int()` (erased lambda param) fails to link:
  undefined `to_int_any_opt`. Same before and after.
- `(-8).to_i32()` on an INT receiver prints 4294967288 (the i32 result is
  zero-extended). Same before and after.
