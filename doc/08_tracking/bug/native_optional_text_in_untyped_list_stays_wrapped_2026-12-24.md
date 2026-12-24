# Native: an untested accessor value put into a list is stored as an option

**Status:** open (P2). Decision 21, addition 2: `w` is a `T` at the binding, so the list gets the element and the interpreter is right.

`xs` is `["p", "q"]`, `val w = xs.last()` in every line, `w` is never tested.

| program | interpreter and seed | native, both trees |
|---|---|---|
| `var out: list = []`, `out.push(w)`, then `out[0] == "q"` | true | false |
| the same, then `out.push("z")`, `out.join(",")` | `q,z` | stops: join needs text elements |
| `val out: list = [w, "z"]`, then `"{out}"` | `[q, z]` | `[Option::Some(25273473953628), z]` |
| `var out: [text] = []`, `out.push(w)` | `[q]` | `[q]` |

A direct `out.push(xs.last())` keeps its present result until its places are counted; it is refused later.

`"{out[0]}"` alone prints `q` in both lanes, which hides it.

native_optional_in_plain_slot_stores_address_2026-12-23 repaired a push of an optional that is read with `get`; reading by index, comparing, joining and printing the list still see the wrapper.

## What was run

Two trees, the pure-Simple compiler run from source, its interpreter and native LLVM on linux aarch64: 0fc016da2a0 (release/1.0.0 with the join check) and ef8753b3616 (with the native half of decision 21, PR #20467).
