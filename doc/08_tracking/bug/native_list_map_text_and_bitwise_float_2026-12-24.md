# Native: `map` to a text on a `list`, and a bitwise operator on a float element, give addresses

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

| Program | Native | Interpreter |
| --- | --- | --- |
| `val xs = d.map(\x: x + "!"); xs[0]` on `["ab", "cd"]`, as text | an address and `!` | ab! |
| `d[0] & 3` on `[2.5]` | 1 | 2 |

Measured on release 21577677e0e and on 247401d315b (`work/rel100-list-any-land-c21f` merged with it): the same class of value on both.

- `map`: not looked into. The element takes part as a word whose text is not read (`{address}!`), so the operand `x` inside the closure is a likely place.
- `&`: the operands are decoded as integers without the check of an integer place. The interpreter takes the float as 2; by the owner's decision of
  2026-11-24 a float in an integer place is an error, so stopping would be right in both lanes.
