# An untyped module lambda is refused for a parameter `fn(T) -> T`

**Status:** closed (fixed) (2026-12-30, Wave 6A-4a)

```simple
fn ag<T>(f: fn(T) -> T, v: T) -> T: f(v)
val UP = \s: s + "!"
fn main():
    print ag(UP, "x")
```

Expected: `x!`. The native build refuses the program: "the function type of the module lambda `UP` is not known where it is
used: write the type, ...".

| Program | Release 865e737ea64 | 62e0adfe2c3 | Now |
|---|---|---|---|
| `ag(UP, "x")`, `\s: s + "!"` | prints a number and `!` | refused | refused |
| `ag(UP, 4)`, `\s: s + 1` | prints `<value:0x21>` | refused | refused |
| `val R: text = ag(UP, "x")` in the module | prints a number | refused | refused |

A local `val g = \s: ..` gets `T` from the other arguments (`settle_passed_lambdas_v1` in
`lambda_variable_signature.spl`). A module value has no such pass: its uses stand in many functions, and they can disagree.

Writing the type does not help yet when the program calls such a generic function: `val UP: fn(text) -> text` ends in the clang
error of `native_module_function_value_direct_call_does_not_build_2026-12-25`, on release as well. A local lambda works.

## Stage-2 Closure Verification (2026-12-30, Wave 6A-4a)

- Verified on genuine managed `stage=stage2` compiler (`source_sha=6092edd06d1c694e8d178b9288e4bdf03f578e97`, `sha256=e7dde9c10790da5638e07460a7118c809b0bdc1778104e88af08ccdcff694bad`, `linux-x86_64`, `--backend llvm`, `MALLOC_PERTURB_=170`): scalars + module initializer `val R: text = ag(UP, "x")` (`x! x! hi! 5 3.0`), polymorphic `SAME` + `GET_N` across `text`/`i64`/`f64`/`Box`/`Holder` (`ok 7 2.5 7 7 9`), and 4/4 fail-closed refusals (`solo`, `conflict`, `T?`, `U`) all PASS.
- Fresh seed replay: `test/01_unit/compiler/mir/untyped_module_lambda_generic_param_native_spec.spl` 3/3 PASS, `test/01_unit/compiler/mir/untyped_lambda_place_type_native_spec.spl` 15/15 PASS.
- Evidence: `doc/08_tracking/bug/evidence/wave6a4a_stage2_p2_vp_closures_2026-12-30.md`.
