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

## What it waits for

There is no interim repair. The row waits for the lexer switch (`char_literal_lexer_switch_staged_2026-11-03`) and for the character
box of decision 2: then a literal is a code point, and `char` has one representation. Until then the table above holds for native code.

No known site depends on it. A search on 2026-12-23 for `char` as parameter, result, field, element and cast in `src/compiler` and
`src/lib` found: the HIR codec (`CharLit` is only made with the switch on), `RuntimeValue.as_char` (no caller), code points cast with
`as char` in `encoding/unicode_scalar.spl`, `external_text.spl` and `sosix/text_boundary.spl` (they are numbers, never literals), and
one `[char]` comparison in `editor/services/diagnostics.spl`, whose native result was measured right.

## Generic struct field (2026-12-26)

`struct Box<T>: v: T`, `fn has(b: Box<char>, a: char) -> bool: b.v == a` is false for equal values, and
`for b in xs: d = b.v; if d == a` kills the process. The field keeps the whole text handle and the read of a `char` shifts it right
by three; the parameter is the same handle cut to 32 bits. The generic field is not the cause: `fn isb(a: char) -> bool: a == 'b'`
is false for `'b'` too. `fn same(a: char, b: char) -> bool: a == b` is right for one-byte literals only because they share one handle;
`same(t[1], 'b')` with `t = "abc"` is false. A repair of the field alone would compare cut handles.
