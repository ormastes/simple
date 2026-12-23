# Stage 2 `run` gives a wrong value for float `pow`

**Status:** OPEN (P2)
**Date:** 2026-12-23

```simple
fn main():
    val x = 2.25
    print("{x.pow(2.0)}")
```

| Lane | Result |
|---|---|
| Rust seed | 5.0625 |
| Native program built by Stage 2 (Cranelift), `math_pow(x, 2.0)` and `x ** 2.0` | 5.0625 |
| Stage 2 `run` | 1.0, exit 0 |

Measured on linux aarch64 with the admitted Stage 2 sha256 `12300caf1aed`, built from `eefba6a212f`.

## Cause

`src/compiler_rust/native_all/src/lib.rs` exports `pow`, `sqrt`, `ceil`, `floor` and `abs` as `extern "C"` functions on
`i64`, described there as temporary aliases for objects built before the `spl_` prefix. The linker uses them in place
of libm. `rt_math_pow` is a jump to `pow`; it reaches the integer version, which puts its result in `x0`, and the caller
reads what is left in `d0`. This was read from the disassembly.

`sqrt`, `floor` and `ceil` are right today only because the runtime compiles them to single instructions.

All five are also in the dynamic symbol table of the binary. A library loaded into the process, such as libLLVM, may
bind to them. That was not tested.

## Proposed fix

Remove the `pow`, `sqrt`, `ceil` and `floor` aliases. Check `abs` first: a caller that passes an `i64` would get the C
`abs(int)` instead. Then build Stage 2 and run `test/fixtures/repro/bugclose_c2/float_pow.spl`.
