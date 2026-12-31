# Native code refused math methods of an f64 that the interpreters accept

Status: repair in source 2026-12-30; no self-hosted compiler has run it.
Seen with 1.0.0-rc.87 on Linux x86_64, in a program outside this repository.

    fn main():
        val v: f64 = 0.5
        print("{v.pow(2.4)}")

`simple compile pow.spl --format=native` stopped with `unresolved method call: pow
route=runtime-fallback key=::pow`. No wrong number was produced.

Cause: `try_lower_numeric_builtin` (`builtin_method_extras.spl`) knew only `abs`,
`floor`, `ceil`, `round`, `sqrt`, `min` and `max` of a decimal number.

Repair: `pow`, `powf`, `powi`, `exp`, `ln`, `log`, `log2`, `log10`, `cbrt`, `hypot`
and the trigonometric and hyperbolic methods call the `rt_math_*` function of the same
meaning. A signed whole-number exponent, literal or not and of any width, is converted,
as in the interpreter. An unsigned one is refused: write `u.to_f64()`. An f32 receiver is
widened for the call and the result narrowed, as for `sqrt`. Any other argument that is
not a decimal number is refused with the text that `min` has.

Still refused natively, though the interpreter accepts them: `clamp`, `fdiv`,
`log(base)`, `trunc`, `sign` and the `is_*` questions of a decimal number.

Checked 2026-12-30 with the seed running this compiler: the program of the spec, built and
run on Windows x86_64, gives the expected values. On Linux x86_64 the LLVM IR of that
Windows build, with only its two target lines changed, was linked with the C runtime and
printed the same. That shows the runtime calls there, not a separate lowering for Linux.

Checked 2026-12-31 on release/1.0.0 (4a8ea016e86): 20 small native programs, one or two
for most methods and the program above among them, all stopped with "unresolved method call"
before the repair and all print the expected values with it. On 0eab4e92fa9, 22 programs that use `abs`,
`min`, `sqrt` or a user's own `pow`, `log` and `cos` are the same before and after.

Workaround before the repair: `math_pow` of `std.common.math.math`.

Spec: `test/01_unit/compiler/50.mir/native_float_math_methods_spec.spl`.
