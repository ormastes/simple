# Native: a `char` parameter, `match` or stored `char` loses the character

**Status:** OPEN (P1), belongs to `char_literal_lexer_switch_staged_2026-11-03`
**Date:** 2026-12-23

Measured with the lowering of 82861d236f7 and the C runtime; the seed is right in every line.

| Program | Native |
| --- | --- |
| `fn show(c: char)` printing `<{c}>`, called with `'a'` | `<>` |
| `fn is_a(c: char) -> bool: c == 'a'` with `cs[0]` | false |
| `match c: case 'a': 1; case 'b': 2; case _: 3` in a function that takes a `char` | 3 |
| `var o: [char] = []; o.push('a'); o[0] == 'a'` | false; the array prints right |
| `for c in cs` over a `[char]`, first use of `c` | the process dies |
| `cs.push(98 as char)`, then the array printed | `[a, 98]` |

A character literal is still a text in both compilers, so the word is a text handle. The type `char` is lowered to a 32-bit code point,
which cuts the handle. The lexer switch of the row above decides which of the two it will be.

Repaired on 2026-12-23 for the methods that take an element out of an array: `remove`, `first`, `last`, `get`, `pop` read the slot as
text (`array_element_native_reads_spec`, `chars.spl`). `first` and `get` killed the process before.
