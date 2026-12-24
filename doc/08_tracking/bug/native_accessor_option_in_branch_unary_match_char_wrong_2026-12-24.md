# Native: the option of `first`, `last`, `pop` is used as the element in four places

**Status:** open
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
