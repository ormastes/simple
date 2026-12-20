# Retained Stage 2 interpreter preserves excess precision in an f32 literal

- Status: open

Save this standalone program as `f32-rounding.spl` and run it with the pure Stage 2 compiler's default `run` command.

```simple
fn main() -> i64:
    val values: [f32] = [16777216.0f32]
    val needle: f32 = 16777217.0f32
    print values.contains(16777216.0f32)
    print values.contains(16777217.0f32)
    print values.contains(needle)
    print needle == 16777216.0f32
    0
```

At 2²⁴ the next larger binary32 value is 16777218. The literal
`16777217.0f32` lies halfway between these values and rounds to 16777216
under round-to-nearest, ties-to-even. All four lines should print `true`.

On retained Linux AArch64 Stage 2 from `da64002e0314a7df3d943b2e5dcba2c479ffc38a`
(executable SHA-256 `32e5997db410beca5bc286bdb8f15c6bf5ef3fe4c8af5d5c28bb89f7c63efcc1`),
the program printed `true`, `false`, `false`, `false` and exited 0.
The last line compares scalars without an array lookup. The fixture SHA-256
is `fb851067496f7824460d41ebbb2fb5e2df6a54d8dfcace45e19fc7778f46876e`.

At release `ab6ba0fc8861`, the FlatAst bridge in `convert_nodes.spl`
represents a suffixed float as a cast of the float lexeme to the named
suffix type. HIR lowering emits a cast, and the interpreter dispatches it
to `eval_cast` in `interpreter_optional.spl`. For a floating-point target,
that function ignores the target width and returns a floating-point operand
unchanged. These source observations identify a width conversion to check.
The retained run establishes the outputs; its internal expression path was
not traced. A fresh release binary still needs to run the fixture.

The existing native mixed-arithmetic precision report concerns promotion
when evaluating an arithmetic expression with an unsuffixed operand. This
fixture uses an explicit f32 suffix and performs no arithmetic. The lookup
cases also use f32 needles, so they do not exercise the packed array's
integer-to-float comparison guards.


## Verification & Closure (2026-12-17, `carbon-bugclose-20261217`, `linux_aarch64`)

- **Status:** `closed` (`fixed`)
- **SEED (`7822808a`):**
  - `test/01_unit/compiler/backend/interpreter_f32_rounding_spec.spl`: `4/4 PASS`
  - `test/01_unit/compiler/interpreter/core_float_suffix_spec.spl`: `5/5 PASS`
- **`STAGE2-8056804` (`519d0a72`) direct `run`:**
  - Verified standalone `f32` literal/variable rounding and array `contains` (`true` x6 including `16777217.0f32 == 16777216.0f32`, integer-to-f32 cast above `2^53`, and `f64` control).
  - Verified explicit `f32`/`f64` float and integer suffixes (`16777217.0f32 == 16777216.0`, `16777219.0f32 == 16777220.0`, `16777217.0f64 == 16777217.0`, `16777217f32 == 16777216.0`, `16777217f64 == 16777217.0`, `4611686293305294849f32 == 4611686568183201792.0`).
