# Self-hosted LLVM backend: a float used in a later block loses its value

**Status:** FIXED 2026-12-24. Verified with an admitted Stage 2 that contains the repair (source `cdc0412cf66`); see `doc/08_tracking/evidence/rel100_c21f_stage2_cdc0412_2026-12-24.md`.
**Date:** 2026-12-22

```simple
fn f(x: f64, c: bool) -> f64:
    x * 1.5 + (if c: 1.0 else: 2.0)
```

`f(3.0, true)` is 5.5. A program built by rc.78 `native-build` (LLVM) gives 4.0, with no error.

## Extent on rc.78

`test/fixtures/repro/llvm_f64_cross_block/main.spl`, LLVM `native-build`:

| Value used across blocks | Right | LLVM |
|---|---|---|
| `f64` `*`, `-`, `/`, negation | 5.5, 4.75, 2.5, 0.5 | 4.0, 5.0, 2.0, 1.0 |
| `f32` `*` | 5.5 | 4.0 |
| value rewritten in a loop | 7.625 | 3.5 |
| struct field | 3.25 | raw bits |
| indirect call result | 1.75 | raw bits |
| direct call, array element, `as f64`, integers | right | right |

`compile --backend=cranelift` and the interpreter are right.

## Cause

`ssa_alloca_transform_blocks` gives such a value a stack slot and computes it into a new temporary.
The temporary was not in the function's list of locals, so the emitter used its default type, `i64`.
Integers survive that, because `i64` arithmetic truncated into the slot gives the same bits.
(Narrow integers that overflow have a separate bug, with or without a slot.)

## Fix

`remember_float_slot_temps` in `_MirToLlvm/core_codegen.spl` gives each temporary stored into a float
slot the type of the slot. Constants keep their own type: the lowering seeds float slots with integer 0.

Test: `test/01_unit/compiler/backend/llvm_float_slot_across_blocks_spec.spl`, 2/8 before and 8/8 after.

## To close

Build and run the fixture with a self-hosted compiler that contains the fix.

Met on 2026-12-23: a Stage 2 built from `92c632e24ed` (sha256 `c977f89e6f12…`, not admitted), which contains the
fix `2db85905710`, prints every value right. Receipt `rcpt_bcc1_float_native_20261223`, details in `doc/08_tracking/evidence/bugclose_c1_2026-12-23.md`.

## 2026-12-30: seen again in rc.89

`(v / step).to_i64()` died with SIGFPE in 1.0.0-rc.89, and `*`, `+`, `-` before `.to_i64()` or `.to_int()`
lost their fraction. Same cause: those two conversions branch, so the result of the last operation is used
in a later block. rc.89 was cut from `bb99504482e`, which does not contain `2db85905710`. `as i64`, the other
widths and a named local do not branch or are copied, and were right. The forms are now in
`test/01_unit/compiler/50.mir/text_to_fixed_width_int_spec.spl` and `test/fixtures/native/text_and_float_to_int`.
