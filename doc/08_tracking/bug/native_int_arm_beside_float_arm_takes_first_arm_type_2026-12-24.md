# Native: an if or match with an integer arm and a float arm takes the type of the first arm

**Status:** OPEN (P1)

val x = if c: 2 else: 2.5; (x * 2.0) as i64 gives 4 for c false in native code: the value takes the integer type of the first arm and 2.5 is cut. The same with variables (if c: n else: d), a match, a three-way if, the if used directly as an operand, and an arm n + 1. On the interpreter (x / 2) * 4.0 with the integer arm 3 gives 4 for 6: the arm stays an integer and the division is an integer division. An f32 arm beside a computed integer computes in f32 natively (33554432 for 33554434), and f32 beside f64 is row native_f32_with_f64_join_loses_digits_2026-12-24. Decision 26 (a), (d): the value is an f64 and each arm is converted in HIR lowering.

## Evidence

2026-12-24: int_arm_join_type_spec on release 90fb49bb3a2, expected 4 5 5 4 6 5 5 6 6 5 6 5 14 6 5 8 5 6 5: interpreter 4 5 5 4 6 5 5 6 6 5 6 5 14 6 5 8 5 4 5, native 4 4 5 4 6 4 5 6 6 4 6 4 14 6 4 8 4 4 4. Repaired on work/rel100-arm-join-float-c21f by float_join_blocks_v1 (the arms of an if, if chain or match are converted to f64 and the value is stamped); spec 12 of 12 after.
