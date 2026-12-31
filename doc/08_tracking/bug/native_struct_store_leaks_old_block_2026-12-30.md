# Native: a repeated struct store takes a new block and drops the old one

- **Id:** native_struct_store_leaks_old_block_2026-12-30
- **Severity:** P1: memory grows without bound in an ordinary loop
- **Status:** open (steps one and two in source; step three forms below open)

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

## Step two: exit-free, initial adoption, M6 `SetField` drops, and deep nested-struct/list refill (2026-12-31)

Implemented in `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (wired through
`returned_struct_free_v1.spl`, `returned_struct_free_structs_v1.spl`, `function_lowering.spl`,
`module_lowering.spl`, `assignments_v1.spl`, and `array_move/mir_m6_ownership_v1.spl`):

1. **Exit-free & overwrite-free of refill-owned locals and holder fields:**
   - All planned refill `own` and `scope` locals are allocated and zero-initialized at function
     entry (`init_struct_refill_slots_v2`) so early returns before `Let` always see `0`.
   - Provably-fresh initial blocks (`var f = S(..)`, `var f = copy`, `var h = H(s: S(..))`) are
     adopted into `own` + `rt_object_unscoped` right at `Let` (`start_struct_refill_v2`), so even
     a single `f = e` in a per-call function refills that initial block in place instead of
     abandoning it; loop-local `Let`s and non-refilled overwrites (`forget_own_block_v2`) free
     the previous live `own` block before resetting.
   - `emit_struct_refill_exit_frees_v2` rewrites every `Ret` block (tail and early returns) to
     free `own` when `own != 0`, `(keep & -8) != (ret & -8)` (for returned locals/holders), and
     `scope == 1 or rt_object_release_ok(scope) == 1`. Functions returning through `S?` / `any` /
     traits stand down from exit-free safely.
   - Confirmed refill source reads (`f = e` / `h.s = e`) are credited in `rsf_param_copy_exit_plan_v1`
     and `scan_literal_struct_let_v1` so by-value struct parameter entry copies and non-dead-moved
     local struct literals are also freed on exit.
2. **M6 `SetField` drops (`f = S(..); f.b = i` and `val e = S(..); f = e; f.b = i`):**
   - `plan_struct_refill_v2` only plans slots with at least one non-dead place store, leaving
     pure `f = S(..)` and dead-moved `val e = S(..); f = e` to M6 ownership.
   - `mir_m6_ownership_v1.spl` now admits `u.is_set_field_base` on `M6_DROP_RECORD` locals (with
     `m6_record_array_field_private` conservatively refusing array-field frees if any non-writeback
     `SetField` occurs on the base).
3. **Deep refill for nested value structs (`h1 = h2`) and structs with scalar/text list fields (`sl1 = sl2`):**
   - `rsf_struct_deep_refill_ok_v2` + `rsf_deep_refill_uses_safe_v2` admit non-generic value
     structs containing nested value structs (up to depth 4) and (under AOT M6 value ownership)
     typed `[scalar/text]` list fields when no nested struct or list field is replaced as a whole
     or escaped outside leaf field chains / safe list indexing and builtin methods.
   - Pre-probes every nested struct and list pointer (`emit_deep_refill_probe_v2`) before entering
     `struct_deep_refill` (falling back to `copy_block` on null/nil/self), refills nested structs
     recursively and list fields via `rt_array_clear` + `rt_array_extend_i64(dst, src, -1)`, and
     frees inner structs and list buffers (`rt_array_clear` + `rt_array_free`) on `forget` and
     function exit (`emit_free_deep_struct_v2`).

### Measured after step two (native LLVM, OptLevel.Speed, C runtime, Linux, 3,000,000 rounds each, `MALLOC_PERTURB_=165`)

| Form | Before (growth) | After Max RSS (`HARDEN=0`) | Time (`HARDEN=0`) | After Max RSS (`HARDEN=1`) | Time (`HARDEN=1`) |
|---|---|---|---|---|---|
| Control (no struct store) | 0.1 MB | 1,960 kB (0 MB growth) | 0.00 s | — | — |
| Per-call `fn step_once(e): f = e; f.a = i` | 1,178 MB | 2,016 kB (0 MB growth) | 0.68 s | 1,980 kB (exit 0) | 1.10 s |
| Per-call `fn step_field_once(e): h.s = e; h.s.a = i` | ~1,178 MB | 1,956 kB (0 MB growth) | 1.03 s | 1,696 kB (exit 0) | 1.64 s |
| `f = S(..); f.b = i` | 393 MB | 1,984 kB (0 MB growth) | 0.28 s | 2,236 kB (exit 0) | 0.51 s |
| `val e = S(..); f = e; f.b = i` | 393 MB | 2,044 kB (0 MB growth) | 0.28 s | 2,236 kB (exit 0) | 0.52 s |
| `h1 = h2` nested struct (`H(s: S, n)`) | 740 MB | 1,964 kB (0 MB growth) | 0.10 s | 1,984 kB (exit 0) | 0.10 s |
| `sl1 = sl2` struct with list (`SL(xs: [i64], n)`) | 687 MB | 1,956 kB (0 MB growth) | 0.16 s | 2,016 kB (exit 0) | 0.16 s |

Reproducer & prevention specs:
- `test/01_unit/compiler/mir/native_struct_store_step2_repro_spec.spl`
- `test/01_unit/compiler/mir/native_struct_store_step2_prevention_spec.spl`

## Open: step three

- `self.s = x` in a method, fields of a class local, fields of a holder from a call, and targets passed to a call;
- container element/value stores: `xs[i] = e`, `list.push(e)`, `d[k] = e`, `[e]`, and return-value stores;
- structs containing `Dict` fields or `[Struct]` list fields.
