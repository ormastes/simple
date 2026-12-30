# Native code stores integer literals in a float array as raw integer bits

**Status:** CLOSED 2026-12-25 (native build with the rc.83 compiler right, S2C without the repair wrong; `doc/08_tracking/evidence/vpclean_r3a_2026-12-25.md`)
**Found:** 2026-12-23, review 74 of `work/rel100-typewarn-fix-c21f` (programs in the handover folder, `matrix74/`)

## What happens

```
fn f() -> [f64]:
    [200, 7]          # plain tail
val a: [f64] = [3; 2]
```

The interpreter gives 200.0 and 3.0. Native code (LLVM IR, clang, C runtime) stores the integer bits: an f64 prints a denormal near 0.0.

Native code converts the integers only when the array of bare literals is the operand of a `return [..]` statement (`lower_expr_for_slot` -> `hir_float_collection_literal`, `src/compiler/50.mir/mir_lowering_stmts.spl`): also early, in a loop, in an arm.

| form, `[f64]` and `[f32]` | default build of release | explicit check | native |
|---|---|---|---|
| plain tail, `if`/`elif` tail, integer `match` tail, method tail, lambda | silent | refused | wrong |
| fill tail `[3; 2]`, `val a: [f64] = [3; 2]` | silent | silent | wrong |
| `return if`, `return match`, `return [200; 3]`, `return [1 + 1, 6]` | W-TYPE-ARRAY-ELEM (return) | refused | wrong |

The existing spec case `val a: [f32] = [0; 4]` does not show it: zero has the same bits.

## Not a blocker, named here

`return [-1]` where `[u64]` is declared is silent since the return-position literal rule; release warned. A declaration `val a: [u64] = [-1]` is silent on both.

A computed element as a tail (`fn b() -> [u8]: [200 * 2, 1]`) is 400 in the interpreter and 144 natively; an explicit check refuses it, a default build is silent, on release too.

## Repair

2026-12-23 (lane-b25): Fixed in `src/compiler/50.mir/mir_lowering_stmts.spl` and `src/compiler/50.mir/_MirLowering/function_lowering.spl`:

- `hir_float_collection_literal`: handle `HirExprKind.ArrayRepeat` so `[3; 2]` and `return [200; 2]` convert unsuffixed integer fill literals to float literals for `[f64]` and `[f32]`.
- `lower_expr_for_slot`: set `thread_cond_slot` and `expected_float_array_slot` for `HirTypeKind.Array(Float(_), _)` so `return if` and `return match` thread the float-array slot into every arm.
- `lower_function`: add `fn_tail_into_float_array` and thread `tail_plain_expected` into `lower_block_expected` for `-> [f64]` / `-> [f32]` functions (plain tail, `if`/`elif` tail, `match` tail, fill tail, method tail).
- `lower_block_expected`: add `tail_float_array_expected`, thread `expected_type` into desugared `Block` tails, wrap `slot_value` through `hir_float_collection_literal` before `int_slot_value_v1`, and try `lower_packed_f64_array_lit_v1` alongside `lower_packed_u8_array_lit_v1`.

Regression test: `test/01_unit/compiler/mir/float_array_int_literal_native_spec.spl` + `test/fixtures/compiler/float_array_int_lit/main.spl`. Rebuilt Stage-2/native compiler verification and the non-blocking items above remain pending.

## One conversion in HIR, every declared slot (2026-12-24, decision 26)

The repair above converted in MIR, and only in the forms it names. On release with it (and with the list change #20289) the fixture `test/fixtures/compiler/float_array_int_lit/slots.spl` gave, for 14 forms that each want 108 (or 106): interpreter `slots 8 8 8 8 | calls 8 6 8 8 8 | fields 8 8 | more 8 8 8` (the integers are added as integers), native: lowering stops with `mir: enum payload array element type mismatch` at a struct field.

Now an integer literal that enters a declared `[f64]` or `[f32]` slot is converted once, in HIR lowering (`hir_float_slot_literal_v1`, `types.spl`), so both lanes read floats: a declared binding, a plain tail and a tail `if`, an assignment, an argument (literal and fill), a struct field at construction and a field assigned later, `return` and tail where `[f64]?` is declared, `push`, `extend`/`+` with a literal, and the tail of a lambda whose type is declared at the binding. Only literals; exact (53 bits for f64, 24 for f32) or an error.

The MIR conversion of #20131 (`fn_tail_into_float_array`, `tail_float_array_expected` and the slot threading in `function_lowering.spl` and `mir_lowering_stmts.spl`) is removed: with the HIR conversion its spec `float_array_int_literal_native_spec` stays 1 of 1, and `int_literal_float_slot_coercion_spec` 12 of 12.

`float_array_int_literal_slots_spec`: 0 of 2 before, 2 of 2 after (interpreter and native, 14 forms each).

Of the 17 forms of review 74, 14 are right. Open, in `float_array_int_literal_in_lambda_with_own_return_type_2026-12-24`: a lambda with its own return annotation (`fn() -> [f64]: [3, 4]`), in tail and in block form, and a block lambda typed at the binding with `return [3, 4]`.

Computed elements are not literals and are not converted: `[200 * 2, 1]` and the fill `[200 * 2; 3]` into `[f64]` stay as they are (decision 26: a computed integer into an f64 slot is converted at the slot, not done here).

## Related

- `array_element_type_invariance_warning_2026-12-23`
- `llvm_f32_plus_f64_literal_in_f32_2026-12-10` (decision 13)
