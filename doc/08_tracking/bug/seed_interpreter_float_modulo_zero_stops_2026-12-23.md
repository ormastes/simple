# Rust seed: `%` with a float zero divisor stops the interpreter and not the JIT

- **Date:** 2026-12-23
- **Status:** OPEN
- **Severity:** P3
- **Component:** Rust seed interpreter

`5.5 % 0.0` with `f64` parameters, seed sha256 21c05364c248: `run --mode=interpreter` stops with "semantic: modulo by
zero"; `run --mode=jit` gives NaN. The interpreter does not stop on a division by a float zero.
Source: `src/compiler_rust/compiler/src/interpreter/expr/ops.rs`, from line 1304.

Expected: NaN in both, as the self-hosted compiler does it.
