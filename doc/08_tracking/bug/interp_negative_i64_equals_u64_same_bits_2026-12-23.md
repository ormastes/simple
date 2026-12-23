# Interpreter: i64 -1 == u64 2^64-1 is true

**Status:** OPEN
**Date:** 2026-12-23

Decision: i64 -1 and u64 2^64-1 are different values, as in the hosted runtime
(`src/compiler_rust/runtime/src/value/sffi/equality.rs`: a u64 box equals a
signed integer only if that is not negative).

Seen with the seed, `SIMPLE_EXECUTION_MODE=interpret`:

```
fn same(a: any, b: any) -> bool: a == b
fn main():
    unsafe:
        val b: u64 = 18446744073709551615
        val a: i64 = -1
        print "eq {same(a, b)}"          # true, wanted false
        val x: [any] = [b]
        print "contains {x.contains(a)}" # false, right
```

So the interpreter also disagrees with itself.

Cause: `uint64_word_eq` in `src/compiler_rust/compiler/src/interpreter/expr/ops.rs`
compares the bits when a 64-bit unsigned value meets a negative integer. It was
added for literals above `i64::MAX`, which the lexer stores as a negative `i64`
(`interp_u64_above_i64_max_signed_compare_and_print_2026-11-03.md`).

Removing it alone brings that defect back: such a literal has to become a u64
first. Keep `test/01_unit/compiler/interpreter/u64_field_parity_interp_jit_spec.spl`
green and add the program above as a red test.
