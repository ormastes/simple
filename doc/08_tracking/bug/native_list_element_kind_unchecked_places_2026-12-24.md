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

Repaired on `work/rel100-list-kind-c21f` (fixture `list_match_kinds`, 18 elements through nine forms of `match` and `==`):

- `match`: a key takes an element of its own kind only. Small integer keys are compared as the tagged word `key << 3`, in a chain and in a jump
  table, so a hit costs less than before. false matched `case 2` in a jump table as well.
- A place declared `bool` stops for everything but true and false: "list element is not a bool".
- A struct element was read as a C text beside a text: `d[0] == ""` and `case ""` were true for `Pt(x: 0)`, `case "ab"` for `Pt(x: 25185)`. Now they are false.

Still open: the struct in an integer place. `rt_alloc` gives a plain pointer that goes into the list without a tag, so its low three bits are 0
like those of a small integer, and the word alone cannot tell them apart. A tag at the store is not enough: `array_value_abi_contract.md` says
that struct and class pointers are stored unshifted, and a `[Pt]` passed as `list` shares its slots with the caller, so the typed readers would meet the tag.
The possible ways are a tag in every array of records (seed, MIR, runtime and every field read change together), or a kind header on record blocks that
the check can look up. Both change the ABI and need a decision.

Release 2f27e95dcbb decodes these places the same way (read; the struct in an i64 place not run there). The narrow integers and `**` are in
`native_list_element_narrow_integer_and_power_2026-12-24`.

The stop message names no file or line: `rt_panic` gets the text only.
