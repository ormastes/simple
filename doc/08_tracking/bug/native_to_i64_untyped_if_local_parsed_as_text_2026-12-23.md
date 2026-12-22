# Native `.to_i64()` on an untyped `if`/`match`/`??` local parses the integer as text

Status: OPEN (P1) - workaround in the affected library code (WA-NATIVE-TOI64-TEXT), compiler fix open

- **Date:** 2026-12-23
- **Compiler:** 1.0.0-rc.71, native-build, LLVM backend, target x86_64-pc-windows-gnu
- **Area:** `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl` (text arm `"to_i64": "rt_string_to_int_lenient"`)

## Symptom

`EXPR.to_i64()` and `EXPR.to_int()` give 0 for an integer below 65,536. Above that
the integer is used as an address, and the program can crash. There is no
diagnostic. In the renderer this gave rows of a CSS opacity group all drawn on row
0, empty region readbacks, and font sizes in em and % of 0.

## Reproduction

```
fn repro(a: i32) -> i64:
    val n = if a < 0: 0 - a else: 0
    (n + a).to_i64()          # repro(24): 0, expected 24
```

The same happens for a local whose value comes from `match` or `x ?? 0`, for the
bare local, for `local.items.len().to_i64()`, for `ch.len().to_i64()` with `ch`
from `for ch in text`, and for a field of an array element,
`(rs[0].w * b).to_i64()`. i32, i64 and u32 are all affected.

Not affected (68 receiver forms measured natively): parameters, typed locals,
locals with a plain initialiser, loop variables, plain fields and call results;
and `.to_i32()`, `.to_u32()`, `.to_u8()`, `.to_u64()`, `.to_f64()` on any of the
forms.

## Cause

The local has no recorded type, so the receiver is erased and the text arm of the
method table is chosen. The generated code is `rt_interp_cstr` ->
`rt_string_new` -> `rt_string_to_int_lenient` with the integer as the argument.

## How to find it

Reading the source is not enough: many places that look alike are right. Check the
generated LLVM IR: follow the argument of every `rt_string_to_int*` call back to
its source; an integer there is this fault. In a program with 673 modules this
found 88 places in 33 functions. In the source, look for `.to_i64()` or `.to_int()`
whose receiver uses a local assigned from `if`, `match` or `??` without a type.

## Workaround

`(EXPR as i64)`, or a type on the local (`val n: i32 = if ...`). The meaning is the
same for integers. Do not rewrite f64 or text receivers. The places are tagged
`WA-NATIVE-TOI64-TEXT`.

## Verification

- Reproducer: `test/01_unit/browser_engine/css_opacity_group_rows_spec.spl`, native.
  Before the fix three cases fail and the fourth ends the program with a
  segmentation fault. With the fix all four pass.
- Region readback and glyph count: copies of both code places in a small native
  program gave 0 with `.to_i64()` and the right values with `as i64`.
- The other tagged places are rewritten by the same rule and are not each proven
  by a native run.

## Remaining

- Compiler fix, with a compile error when a numeric method has an erased receiver.
- Places in frozen paths (`src/os`, `src/app/browser`, `src/app/office`) are not
  changed here.
