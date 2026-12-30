# Native: a value from `pop`, `first` or `last` of a `[u64]` reads as an address

**Status:** VERIFICATION PENDING (P1)
**Date:** 2026-12-24

`var f: [u64] = [5u64, 6u64, 7u64]`, native code. `run` is right on every line.

| Program | rc.78 | Stage 2 of cdc0412cf66 (sha e03240e2) | Release source 476aa20ce43, from source |
|---|---|---|---|
| `[u64]`: `val k: u64 = f.pop()`, then `k + 1u64` (8) | wrong, by the finder | 218351220441810 | 188321821287090 |
| `[u64]`: `"{f.first()} {f.last()} {f.pop()}"` (5 7 7) | three addresses | three addresses | three addresses |
| `[u64]`: `var y = f`, then `y[1]` (6) or `y.pop()` | not run | not run | an eighth, an address |
| `[u8]`: first, last, pop printed (5 7 7) | pop 0, by the finder | 0 0 0 | right, commit not found |
| `[char]`: first, last, pop printed (x z z) | three addresses | three addresses | right |
| `[f32]`: `val x: f32 = f.pop()` | not run | not run | clang refuses the program |
| `[u64]`: `first() ?? 0u64`; `val h: u64? = f.last()`, `h.unwrap()` | right | right | right |
| `[i64]`, `[u32]`, `[f64]`, `[text]` | right | right | right |
| `[i8]`, `[u16]`, `[bool]`: first, last, pop printed | right | right | right |

A `pop` shortens the array rightly, also on `[bool]`, and a later `push` lands in the right place: only the value read is wrong.
src/compiler was searched for pop, first, last, remove, min, max, find and get on `[u8]`, `[u64]`, `[i8]`, `[u16]` and `[bool]`: no place uses the
value. Seven `pop()` on `[bool]` drop it. The search is by text and reading, not by type checker.

## Cause and repair

- A `u64?` handle holds its number in a heap box, an `f32?` handle holds the bits of an `f64`. `option_scalar_payload_via` cast the word.
  It now reads the payload with `enum_payload_value`, as `??`, `unwrap` and `match` do. So every `u64?` is repaired that goes into a plain
  `u64`, into an operator or into text, not only one from an array.
- The binder of `if val v = o` was an `i64`: 18446744073709551000 printed as -616. The word of `.?` over a `u64?` is now a `u64`.
  An absent `u64?` no longer takes the `if val` branch: `native_if_val_absent_integer_option_enters_2026-12-24`.
- `var y = xs` over a `[u64]`: a fault of its own, `native_u64_array_copy_reads_an_eighth_2026-12-24`.

## Not repaired here

- `k += xs.pop()` adds the address, for every element type; a `[text]` accessor as a direct operand of `+` or `==` too. Decision 21, native.
- `[char]` in a typed binding, as an Option and in a comparison: `native_char_value_is_text_handle_2026-12-23`.
- A `u64` above 2^63 prints negative when a whole `[u64]` is printed, and in `if val v = f(xs)` with `f<T>(xs: [T]) -> T?`. The word is right.
- `min`, `max` and `find` on `[u8]` and `[u64]` are refused with a message; `run` answers.
