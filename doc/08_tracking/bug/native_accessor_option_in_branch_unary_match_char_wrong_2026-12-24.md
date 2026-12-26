# Native: the option of `first`, `last`, `pop` is used as the element in four places

**Status:** FIXED (P1)
**Severity:** P1, silent wrong value
**Found:** 2026-12-24, review 144 of 99202c640ee; the same on release a36bddec0b3

| Program, `e = [1, 2]`, `t = [3, 2]`, `cs = ['a', 'b']` | Prints | Expected |
|---|---|---|
| `val x: i64 = if c: e.first() else: 9`, `c` true | an address | `1` |
| `print -e.first()` | an address | `-1` |
| `match t.first():` with `case 3:` and `case _:` | the `_` arm | the arm of `3` |
| `use_(cs.pop())` with `fn use_(c: char)` | nothing | `b` |

The first two are places of type `T` (decision 21, rule 2): `lower_plain_operand_v1` is not asked for the value of a
branch and for a unary operand. The argument of type `char` should be refused like the other types
(decision 21, amendment 1).

## A binding that is kept as an option, used in a plain place

`val p = xs.get(1)` with another use of `p` as an optional. Such a use has to be converted, with the check
(decision 21, addition). These do not, on release and with the native half of decision 21 (second round of review 144):

| Use of the present `p` | Result |
|---|---|
| `-p`, `for i in 0..p`, `z = p` then `z += p`, `[p, 1]` without a type, `val z = if c: p else: 0` | an address |
| `Ok(p)` for `Result<i64, _>`, `Some(p)`, `id(p)` with a generic `id` | an address |
| `p + "x"` on a text | an address in front of the text |
| `pl(p)` with a parameter `i64`, `p` absent | passes 3 and does not stop |

## Remeasured 2026-12-25 on the option-operand branch (release 42a87131305 merged)

Right in both lanes now: the first three rows of the first table; `-p`, `0..p`, `z = p`, `z += p`, `[p, 1]`,
`val z = if c: p else: 0` (also as a `match`, beside nil and for texts), `id(p)`, `p + "x"`. Specs: option_number_places_native_spec,
interpreter_option_number_places_spec.

Still wrong natively, the interpreter is right:

| Program | Native | Interpreter |
|---|---|---|
| `Ok(p)` for `Result<i64, text>`, then `.unwrap()`, with `p = xs.get(1)` tested and 6 | an address | `6` |
| `val s = Some(p)`, then `s.is_some()` | does not compile (unresolved method) | `true` |
| `pl(p)` with a parameter `i64`, `p` absent | passes 3 | stops, "unwrap called on None" |
| `use_(cs.pop())` with `fn use_(c: char)` | no output | `b` |

The first and the third are P1, silent wrong numbers, and next to repair:

```simple
fn r(xs: [i64]) -> Result<i64, text>:
    val p = xs.get(1)
    if p.is_none(): return Err("none")
    Ok(p)
fn main():
    print "{r([5, 6]).unwrap()}"      # 6; native 212529123214145
```

```simple
fn pl(n: i64) -> i64: n + 1
fn main():
    val xs = [5, 6]
    val p = xs.get(7)
    val h = p.is_none()
    print "{h} {pl(p)}"               # stops, "unwrap called on None"; native: true 4
```

## 2026-12-26 resolution (Lane C43, `3cc3fa8269`)

Combined with prior option-operand and wrapper fixes (`42a87131305`, `58ef0afdd3`, covering branch value `if c: e.first() else: 9`, `-e.first()`, `Ok(p)`, and absent `pl(p)`), the remaining three defects from this report are now fixed in pure-Simple MIR lowering:
- **Match on direct accessor option (`match t.first(): case 3: ... case _: ...`)**: Added `match_option_int_payload_v1` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` and wired it into `emit_switch_dispatch`, `emit_if_chain_dispatch`, and `lower_guarded_scalar_match`. When an integer-literal match scrutinee is an `Option<Int>`/`Option<Char>` handle (or presence-word optional), absence branches straight to the default/next block while present values unwrap the scalar payload before comparing against literal cases.
- **Direct char accessor argument (`use_(cs.pop())`) and bound `char?` slot**: In `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl`, `lower_expr_for_char_slot_v1` preserves un-opened Option handles from direct `.pop()`/`.first()`/`.last()`/`.min()`/`.max()` calls so `call_arg_optional_into_non_optional_message` and `ctor_arg_optional_into_non_optional_message` (`src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl`, now also handling `Optional(Str)` from `['a', 'b']` into `char`) refuse them at compile time per Decision 21 amendment 1; `coerce_local_to_char_v1` now unwraps bound `char?`/`text?` optionals via `rt_unwrap_or_trap` before checking `is_runtime_value_local`.
- **Untyped `val s = Some(p); s.is_some()`**: Extended `lower_enum_construct` (`src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl`) to retain `Optional(inner)` HIR types when `inner` is `Optional(_)`, `Result(_, _)`, or `Tuple(_)`, and taught `method_receiver_is_option` (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`) to recognize `option_value_locals`.

Evidence:
- Reproducer: `test/01_unit/compiler/50.mir/accessor_option_branch_unary_match_char_repro_spec.spl` (2/2 PASS: HIR interpreter + native LLVM covering all rows of both tables)
- Prevention: `test/01_unit/compiler/50.mir/accessor_option_branch_unary_match_char_prevention_spec.spl` (2/2 PASS: sparse/dense/guarded matches, char arg/field refusals, bound `char?` present+absent, untyped `Some(p)` present+absent)
- Regressions: `test/01_unit/compiler/mir/option_payload_places_native_spec.spl` (17/17 PASS), `test/01_unit/compiler/mir/some_of_optional_place_native_spec.spl` (14/14 PASS)
