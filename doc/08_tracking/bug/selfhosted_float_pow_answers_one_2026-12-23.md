# Self-hosted compiler: `**` on floats answers 1.0

- **Date:** 2026-12-23
- **Status:** VERIFICATION_PENDING (2026-12-23: right on Stage 2 `e5941fe64de1`; `power_remainder.spl` still stops there at a u64 exponent, `selfhosted_run_u64_pow_large_exponent_refused_2026-12-23`)
- **Severity:** P1, a wrong value without an error
- **Component:** Rust runtime archive `libsimple_native_all.a`

rc.78 (sha256 73715301), `simple run`:

| Expression | rc.78 `run` | right |
|---|---|---|
| `2.0 ** 3.0`, parameters, constants or a local | 1.0 | 8.0 |
| `2.0 ** -1.0` | 1.0 | 0.5 |
| `9.0 ** 0.5` | 1.0 | 3.0 |
| `-2.0 ** 3.0` | 1.0 | -8.0 |
| `2.0 ** 3` (float and int) | 1.0 | 8.0 |
| `3 ** 4` | 81 | 81 |

A program that rc.78 compiles with LLVM gives the right values, also for `f32`. The Rust seed is right in the
interpreter and the JIT.

## Cause

`src/compiler_rust/native_all/src/lib.rs` exported C functions `pow`, `sqrt`, `floor`, `ceil` and `abs` that take
integers. They were aliases for old object files. A program that links the archive uses them in place of the
functions of libm. In rc.78, `rt_math_pow` jumps to this `pow`; it reads the integer registers and leaves 1.0 in the
float register.

Shown without a new compiler: a C program that calls `rt_math_pow(2, 3)`, linked with a Stage 2 archive, prints 1.
Linked with a copy of the archive in which only these five names are hidden, it prints 8. In the first program
`floor(1.5)` is 1.5, `ceil(1.5)` is 1.5 and `sqrt(9)` is 1 as well.

In rc.78 only `rt_math_pow` calls one of the five. The interpreter uses it. The constant folder of the MIR
(`mir_instruction_graph.spl`) uses it too, but a native program with `2.0 ** 3.0` was right, so no wrong constant
was seen.

Affected is a program that links `libsimple_native_all.a`. rc.78 is one: the Rust seed built it. A program or a
compiler built with the bundle `core-c-bootstrap` does not link this archive (`_llvm_bootstrap_native_all_path`).
The Phase 4 binary of 2026-12-10, built by a self-hosted compiler, takes `pow` and `sqrt` from glibc.

## Repair

The five aliases are removed. `native_all_no_libm_names_spec.spl` refuses such a name in every crate of
`src/compiler_rust` and in `src/runtime/hosted`.

All symbols of a Stage 2 archive, with its C objects, were compared with glibc and libm of linux aarch64. Apart from
the five, only weak functions of `compiler_builtins` (`fmod`, `floor`, `fma` and others) have such a name. They have
the C signature.

Found with it: the self-hosted interpreter refused `%` when an operand was a float ("invalid operands for %").
Repaired in `interpreter_binop.spl`; `interpreter_float_pow_remainder_spec.spl` covers both operators.

`**=` is not a part of the language: rc.78 and the seed both refuse it with a parse error.

## Missing

- Done on 2026-12-23: the archive was built from the repaired source, and a C program linked with it gets 8 (1 with the
  old source). See `doc/08_tracking/evidence/vpclean_l4_2026-12-23.md`.
- The proof: a self-hosted binary that links the repaired archive. Its `run` must print
  the right column of the table and pass `test/fixtures/compiler/cranelift_arithmetic/power_remainder.spl`. A binary
  built with `core-c-bootstrap` says nothing about the archive.
- Link lines without libm (wasm, freestanding) were not checked. `simple_core/core_math.spl` declares `sqrt`; without
  libm it now fails to link, where it took the integer function before.
- Second reproducer: `test/fixtures/repro/bugclose_c2/float_pow.spl` must print 5.0625 with Stage 2 `run`.
- In a Stage 2 binary the five names are also in the dynamic symbol table (seen by lane C2), so a loaded library such as
  libLLVM may bind to them. Not tested.
