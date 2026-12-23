# Native code stores integer literals in a float array as raw integer bits

**Status:** OPEN (P1)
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

Not done. Candidate: the store rule of decision 13 (a value that enters a float slot is the float value), extended to the elements and the fill of an array literal in every position.

## Related

- `array_element_type_invariance_warning_2026-12-23`
- `llvm_f32_plus_f64_literal_in_f32_2026-12-10` (decision 13)
