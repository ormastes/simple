# Native: a repeated struct store takes a new block and drops the old one

- **Id:** native_struct_store_leaks_old_block_2026-12-30
- **Severity:** P1: memory grows without bound in an ordinary loop
- **Status:** open (step one in source; steps below open)

Native code copies a struct on every store (see native_struct_assignment_shares_value_2026-12-30.md). The copy is a new
block, the slot is pointed at it, and nothing gives the old block back.

## Before (native, LLVM, C runtime, d657b9eea7f8, RSS growth over 3 million rounds, aarch64 Linux)

| Form | Growth |
|---|---|
| loop with no struct store (control) | 0.1 MB |
| `f = e; f.a = i` | 403 MB |
| `f = e`, only read afterwards | 402 MB |
| `h.s = e; h.s.a = i` | 403 MB |
| `h1 = h2`, a struct with a struct inside | 756 MB |
| `f = e` with a text field | 596 MB |
| `best = xs[i % 2]` | 154 MB |
| a function called each round that does `f = e; f.a = i` once | 1451 MB |
| the same function without `f.a = i` | 959 MB |
| `val e = S(..); f = e; f.b = i`, `e` not used again | 1136 MB |
| `f = S(..); f.b = i` | 161 MB |
| `val e = S(..); f = e`, `e` not used again | 0 |
| `f = S(..)` | 0 |

The last two are released by the ahead-of-time ownership pass. All printed values were right.

## Step one: refill the block the slot made itself

`plan_struct_refill_v1` (`returned_struct_free_v1.spl`) names, per function body, the local and the direct struct
fields whose block nothing else can hold: every mention is a store, a field chain or a `return`, and no expression reads the
whole field. A field counts only when this function made the holder with a struct literal and never stores it as a whole:
a holder from a call, a place or a class may have another name, and the plan sees no reader that comes through it. (The
readers tried through a second name do copy today, native and JIT: `val k = other.s`, `return other.s`, a struct literal
and a call argument. `list.push(other.s)` copies natively but shares with the JIT passes, see
native_struct_assignment_shares_value_2026-12-30.md, open 2. The narrower rule keeps the
refill from depending on every reader copying.)
Only structs of scalars and texts: an inner struct, list or dict would be shared. Such a slot gets a hidden word that names the block its last store made. The next store from a place copies
the fields into that block when the slot still holds it; otherwise it takes a new block, as before. A text field is stored as an ordinary
field store does it (the word is copied, the old text is not released).

Not covered, stores as before: list elements as target; a field of a class object (`self.s = x` too), of a holder from a
call or of a holder that is also stored as a whole; a target that is captured, passed, stored elsewhere or read into
another name, parameters, module variables, structs with an inner struct, list or dict, optional and enum
payloads, generic structs, functions that suspend.

## After step one (the same compiler sources lowering one program, clang, C runtime; growth over 3 million rounds)

| Form | Before | After |
|---|---|---|
| `f = e; f.a = i` | 402,884 kB | 120 kB |
| `f = e`, only read afterwards | 402,804 kB | 40 kB |
| `h.s = e; h.s.a = i` | 402,808 kB | 32 kB |
| `h.s = e`, only read afterwards | 402,784 kB | 8 kB |
| `f = e` with a text field | 618,048 kB | 12 kB |
| `best = xs[i % 2]` | 140,628 kB | 8 kB |
| `h1 = h2`, a struct with a struct inside | 758,672 kB | 758,676 kB: step two |
| a function called each round that does `f = e` once | 946 to 1,470 MB | 1,208 MB: step two |
| `val e = S(..); f = e; f.b = i`, `e` not used again | 1,189 MB | 141 MB: step two |
| `f = S(..); f.b = i` | 141 MB | 665 MB, see below |

Differences of a multiple of 256 MB in the last rows are the allocation table doubling, not more blocks: the compiled
functions make the same number of allocation and release calls before and after.

Cranelift JIT passes: `f = e` and `h.s = e` do not grow. Cranelift marks a struct address with tag 1 and LLVM does not, so
the test for "the source is a struct" depends on the backend; a boxed option has tag 1 as well, so the JIT asks
`rt_enum_id` first.

Speed, native, user + system time of the growth programs (3 million rounds for each form), medians of the alternating
runs at load 30 to 55: 2.1 s after, 4.5 s before; second program (with the step-two forms) 7.9 s after, 10.8 s before. Peak 885 MB against 2,632 MB and
3,723 MB against 5,374 MB.

The JIT made no copy for `f = e` before (both names had one block), so `f = e; f.a = i; t = t + e.a + f.a` over 30
million rounds gave 899999970000000 instead of 450000015000000. The right value costs about 45 ns for each store.

A program without a struct store is lowered to the same MIR as before, byte for byte, in the JIT and in the
ahead-of-time passes (three programs compared: loops with field stores, calls that take and return structs, a mutable copy).

Two examples of `rc_stage3_struct_field_release_spec` fail with and without this change: "keeps its own count when a
callee stores it into a global" and "survives as an element of the struct's array field".

## Compiled by a compiler with the change (Stage 2, 2026-12-31)

Two compilers from the same sources (release at f949fe3db6fe), without and with the change, built the same programs. Every form ran alone in
its process, three alternating runs, native LLVM, C runtime, aarch64 Linux. All printed values were equal.
Growth of the resident memory over 3 million rounds and median user + system time:

| Form | Memory before | after | Time before | after |
|---|---|---|---|---|
| `f = e; f.a = i` | 393 MB | 0 | 2.18 s | 0.10 s |
| `f = e`, only read afterwards | 393 MB | 0 | 2.16 s | 0.09 s |
| `h.s = e; h.s.a = i` | 393 MB | 0 | 4.47 s | 0.15 s |
| `f = e` with a text field | 346 MB | 0 | 3.41 s | 0.05 s |
| `best = xs[i % 2]` | 393 MB | 0 | 2.76 s | 0.29 s |
| `f = e; f.a = i`, then `break` | 393 MB | 0 | 3.35 s | 0.13 s |

Still growing, the same with and without the change (3 million rounds): a function called each round that does `f = e` once 1,178 MB;
`self.s = x` in a method 786 MB; a struct with a struct inside 740 MB; `[e]` 733 MB; a struct with a list inside 687 MB; and 393 MB
each for a field of a class local, a holder from a call, a target passed to a call, `xs[i] = e`, `list.push(e)`, `d[k] = e`, `f = S(..); f.b = i`
and `val e = S(..); f = e; f.b = i`.

A struct of lists of structs of lists, four levels, through a parameter, a field, a local and a call result (20,000 rounds): the same
memory, peak and native code size with and without the change. The program with all forms grew from 206,864 to 211,488 bytes.

## Open: step two

- the last block of a local when its function returns;
- structs with a struct or list inside: the inner block or list is still new on each store;
- `best = xs[i]`, list `push`, dict values and return values.
