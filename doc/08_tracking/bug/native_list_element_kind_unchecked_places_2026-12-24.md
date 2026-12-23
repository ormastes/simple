# Native: some places take an element of a `list` without asking for its kind

**Status:** OPEN (P1, silent wrong value)
**Date:** 2026-12-24

An element is a tagged word. A place declared as an integer, and `var s = 0; s = d[0]`, stops for nil, a bool, a text, a float and a list ("list element is not an
integer") since `work/rel100-list-any-land-c21f`. These do not. Measured on that branch.

| Program | Native | Interpreter |
| --- | --- | --- |
| `fn f(d: list) -> i64: d[0]` with a struct element | an address divided by 8 | the struct |
| `match d[0]: case 0: "zero"` on `[nil]` | zero | other |
| `match d[0]: case 1: "one"` on `[true]` | one | other |
| `val b: bool = d[0]` on `[5]` and `["x"]` | false | seed: 5, x; self-hosted: true |

Why each one:

- Struct: `rt_alloc` gives a plain pointer that goes into the list without a tag, so its low three bits are 0 like those of a small
  integer. The word alone cannot tell them apart. The list has to store a tagged handle, or the check has to look the address up.
- `match`: `decode_match_word_v1` decodes without a check. It has to compare the kind before the number.
- bool: the word is compared with the word of true, everything else is false.

Release 2f27e95dcbb decodes these places the same way (read; the struct in an i64 place not run there). The narrow integers and `**` are in
`native_list_element_narrow_integer_and_power_2026-12-24`.

The stop message names no file or line: `rt_panic` gets the text only.
