# Native: a bound text? put into a list stays a wrapped option

**Status:** open (P2)

`xs` is `["p", "q"]`, `val w = xs.last()` in every line.

| program | interpreter | native |
|---|---|---|
| `var out: list = []`, `out.push(w)`, then `out[0] == "q"` | true | false |
| the same, then `out.push("z")`, `out.join(",")` | `q,z` | stops: join needs text elements |
| `val out: list = [w, "z"]`, then `"{out}"` | `[q, z]` | `[Option::Some(25141941302108), z]` |
| `var out: [text] = []`, `out.push(w)` | `[q]` | `[q]` |

`"{out[0]}"` alone prints `q` in both lanes, which hides it.

native_optional_in_plain_slot_stores_address_2026-12-23 repaired a push of an optional that is read with `get`; reading by index, comparing, joining and printing the list still see the wrapper. By decision 34 the push itself may turn out to be the error; what must not stay is the address in the output.

## What was run

Measured on 51358deddd0 (release/1.0.0 with the join check 0fc016da2a0), the pure-Simple compiler run from source: its interpreter, and native LLVM on linux aarch64.
