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
