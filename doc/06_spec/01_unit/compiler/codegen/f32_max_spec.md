# Typed f32 extrema

Run `bin/simple test test/01_unit/compiler/codegen/f32_max_spec.spl`.
REQ-SSPEC-UNIT checks that typed maximum and minimum locals retain 1.25 and
-0.375 and that subtracting the stored values gives 1.625.
