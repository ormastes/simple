# Native code stores integer literals in a float array as raw integer bits

**Status:** VERIFICATION PENDING (P1)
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

## Related

- `array_element_type_invariance_warning_2026-12-23`
- `llvm_f32_plus_f64_literal_in_f32_2026-12-10` (decision 13)
