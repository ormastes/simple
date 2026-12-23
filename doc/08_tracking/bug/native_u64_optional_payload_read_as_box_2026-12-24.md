# Native: a value from `pop`, `first` or `last` of a `[u64]` reads as an address

**Status:** OPEN (P1)
**Date:** 2026-12-24

`var f: [u64] = [5u64, 6u64, 7u64]`, native code. `run` is right on every line.

| Program | rc.78 | Stage 2 of cdc0412cf66 (sha e03240e2) | Release source 476aa20ce43, from source |
|---|---|---|---|
| `[u64]`: `val k: u64 = f.pop()`, then `k + 1u64` (8) | wrong, by the finder | 218351220441810 | 188321821287090 |
| `[u64]`: `"{f.first()} {f.last()} {f.pop()}"` (5 7 7) | three addresses | three addresses | not run here |
| `[u8]`: first, last, pop printed (5 7 7) | pop 0, by the finder | 0 0 0 | right, commit not found |
| `[char]`: first, last, pop printed (x z z) | three addresses | three addresses | not run here |
| `[u64]`: `first() ?? 0u64`; `val h: u64? = f.last()`, `h.unwrap()` | right | right | right |
| `[i64]`, `[u32]`, `[f64]`, `[text]` | right | right | right |
| `[i8]`, `[u16]`, `[bool]`: first, last, pop printed | right | right | not run here |

A `pop` shortens the array rightly, also on `[bool]`, and a later `push` lands in the right place: only the value read is wrong.
src/compiler was searched for pop, first, last, remove, min, max, find and get on `[u8]`, `[u64]`, `[i8]`, `[u16]` and `[bool]`: no place uses the
value. Seven `pop()` on `[bool]` drop it. The search is by text and reading, not by type checker.
