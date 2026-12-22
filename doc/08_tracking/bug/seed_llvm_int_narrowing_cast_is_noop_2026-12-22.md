# Seed LLVM native: a narrowing integer cast keeps the high bits
Status: verification_pending


Found 2026-12-22. P1, fixed in d686c39cbb0, waiting for a landed-seed run.

`300 as u8` was 300, `200 as i8` was 200 and `4294967295 as i32` was 4294967295.
The interpreter, JIT and Cranelift give 44, -56 and -1. `compile_cast` returned
the source value unchanged for integer to integer.

Test: `llvm_int_narrowing_cast_drops_the_high_bits`, 26 wrong values before, ok after.
