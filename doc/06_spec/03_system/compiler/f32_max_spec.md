# LLVM typed f32 maximum

REQ-SSPEC-SYSTEM covers the numeric result of a floating-point method assigned
to an explicitly typed local. Regression BUG-LLVM-F32-MAX-RETURNS-BITS-20261210
printed the integer encoding of 1.25 after this assignment.

Run `bin/simple test test/03_system/compiler/f32_max_spec.spl` on a Unix host
with LLVM available. Set `SIMPLE_BIN` to select the native compiler under test.

1. Build `test/03_system/native/f32_max.spl` with LLVM and stub fallback disabled.
2. Require successful execution and compare both output lines. The first line
   includes the original minimum and absolute-value controls. The second checks
   reversed inputs and the maximum of two negative numbers.

```text
1.25 -0.375 0.375
1.25 -0.375
```
