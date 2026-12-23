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
A kind header on record blocks is ruled out by the owner's decision of 2026-12-05, and a check against live addresses is slow and refuses right integers.

Decision 33 (2026-12-24): the static way. In safe code a struct or class value never enters an element of type `Any`: `[Pt]` where `list` is expected, a
record in a literal that is or becomes a `list`, and `push`, store, `insert` or concat of one are refused by type inference on every lane. Generic `[T]`
and `unsafe` stay allowed. It narrows rule 3 of decision 20. Stages: a counted warning `W-ANY-RECORD-ELEMENT`, then the repair of the code, then the
error. Until the error is active this row stays P1.

Two more uses of a struct element give a wrong answer in native code while both should be refused, `Pt(x: 25185)` holding the bytes of "ab":
`d[0] < "b"` and `d[0].starts_with("a")` are true; the interpreter stops. `!=`, `==` of two elements and a dictionary lookup by an element are right.

An enum value is told from an integer, with or without a payload, also out of a typed `[E]`: its word has the heap tag. It stops at an integer place and
matches no number or text. So decision 33 needs to refuse struct and class values only (class: read, not run).

Release 2f27e95dcbb decodes these places the same way (read; the struct in an i64 place not run there). The narrow integers and `**` are in
`native_list_element_narrow_integer_and_power_2026-12-24`.

The stop message names no file or line: `rt_panic` gets the text only.
