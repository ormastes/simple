# Native: a repeated struct store takes a new block and drops the old one

- **Id:** native_struct_store_leaks_old_block_2026-12-30
- **Severity:** P1: memory grows without bound in an ordinary loop
- **Status:** closed (steps one through four in source; Step-3 soundness blockers `blk_dict_shallow_copy_v3` and `blk_index_elem_borrow_v3` resolved)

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

## Step three: field `self.s = x`, owned container stores (`xs[i] = e`, `list.push(e)`, `[e]`, `d[k] = e`), `#22816` push/literal block isolation, and `[Struct]`/`Dict` `#deep` refill (2027-01-01)

Implemented in `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (with minimal hooks in
`returned_struct_free_v1.spl`, `returned_struct_free_arrays_v1.spl`,
`assignments_v1.spl`, `method_calls_array_ops_v1.spl`,
`method_calls_collection_literals_v1.spl`, `method_calls_resolution_v1.spl`, and
`method_calls_literals.spl`):

1. **Positive-freshness copy isolation for container/slot stores (`#22816` fix):**
   - `ensure_owned_struct_for_slot_v3`, `ensure_owned_pushed_struct_v3`,
     `ensure_owned_array_lit_struct_v3`, and `ensure_owned_dict_lit_struct_v3`
     guarantee every value struct entering `xs.push(...)`, `xs.insert(...)`, `[...]`,
     `{k: v}`, `box.s = ...`, `xs[i] = ...`, or `d[k] = ...` gets its own independent
     heap block unless it is on the positive provably-fresh allowlist (direct struct
     constructor, call in `fresh_struct_returns`, already-copied temp, returned array
     literal param move, or dead-movable local pre-verified in `#fresh_struct_let`).
   - Strips `presence_word_locals` before copying `??` coalesce results and avoids
     forcing `mode = 5` when `all_owned` is false, so values read via `src.first()`,
     `src.last()`, `src.get(0)`, `src.pop()`, `d.get("k") ?? fallback`, `.unwrap()`,
     `if val`, `u[0] as S`, or non-fresh helper calls never alias or corrupt across
     `xs.clear()`, list overwrite `xs = [...]` / `xs = []`, or `d.clear()`.
2. **`self.s = x` (class/struct `me` receiver), `c.s = x` (class local), `holder.s = x` (holder from call/param), and `self.s = S(..)`:**
   - `try_emit_field_inplace_refill_v3` refills existing value-struct field blocks in
     place (`field_struct_refill`) for flat and `#deep` value structs (excluding structs
     containing `Dict<K, Struct>` because `mir_copy_dict_value_v1` is shallow), frees
     temporary literal/call RHS blocks in the refill arm while preserving fresh-RHS
     direct adoption in `copy_blk`, and credits place sources for `param_copy_free`.
3. **`xs[i] = e` and `xs[i] = S(..)` on exclusively-owned `[Struct]` arrays:**
   - `try_emit_array_index_struct_refill_v3` (`arr_struct_refill`) refills elements in
     place on exclusively-owned local `[Struct]` arrays (`#arr_clear`, typed or inferred
     from `[]`) and `#deep` struct `[Struct]` fields with zero whole-element borrows.
4. **`list.push(e)` (with `.clear()`, overwrite, or scope exit) and `[e]` (loop-local, overwrite, unnamed `[e]` / `[e].len()`, per-call):**
   - `rsf_ix_push_scan_v3`, `rsf_infer_pushed_struct_layout_v3`,
     `rsf_array_lit_struct_layout_v3`, `rsf_ix_struct_array_extra_events_v3`,
     `maybe_free_struct_array_elems_before_clear_v3`, and `maybe_free_discarded_array_call_v1`
     reclaim struct elements and array buffers across `.clear()`, `xs = [e]` / `xs = []`
     overwrites, loop-local `val xs = [e]`, unnamed `[e]` / `[e].len()`, and per-call
     `step_lit` / `step_push`.
5. **`d[k] = e`, `d.clear()`, and owned local `Dict<K, Struct>` exit-free:**
   - `plan_dict_struct_v3` (`#dict:Layout[#deep]`, typed or inferred from `{}`),
     `try_emit_dict_index_struct_refill_v3` (`dict_struct_refill`),
     `maybe_free_dict_struct_values_before_clear_v3`, and `emit_free_owned_dict_v3`
     (with `#val_scope` transient-arena generation guard and empty-dict fast-skip)
     keep owned `Dict<K, Struct>` loops flat while standing down for shallow-copied,
     passed, aliased, or element-borrowed dicts.
6. **`[Struct]` and `Dict<K, V>` (`V` scalar/text or `Struct`) fields inside `#deep` refill & exit-free:**
   - `emit_deep_refill_struct_array_v3` (`deep_sarr_shrink_body`) and
     `emit_deep_refill_dict_v3` (with Pigeonhole in-place struct refill when key sets
     match, `deep_dict_inplace_refill`) plus deep element/value freeing keep `SArr`,
     `SDict`, and `SDictS` `q = p` loops flat across 3,000,000 rounds.

### Measured before vs after step three (native LLVM, OptLevel.Speed, C runtime, Linux `x86_64`, 3,000,000 rounds each, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`)

| # | Form (3,000,000 rounds each, 4-`i64`-field `struct S`) | Before Max RSS | Before Wall | After Max RSS | After Wall |
|---:|---|---:|---:|---:|---:|
| 0 | Control (no struct store) | 1,276 kB | 0.01 s | 1,244 kB | 0.00 s |
| 1 | `self.s = x` (class `me` method) | 767,736 kB | 1.28 s | 1,404 kB | 0.65 s |
| 2 | `self.s = x` (struct `me` method) | 767,664 kB | 1.31 s | 1,404 kB | 0.63 s |
| 3 | `box.s = e` (class local field) | 384,308 kB | 0.71 s | 1,244 kB | 0.08 s |
| 4 | `h.s = e` (holder from call) | 384,308 kB | 0.79 s | 1,244 kB | 0.08 s |
| 5 | `xs[i % 2] = e` on owned `[S]` | 384,324 kB | 0.69 s | 1,240 kB | 0.11 s |
| 6 | `xs.push(e); ...; xs.clear()` on owned `[S]` | 384,304 kB | 0.68 s | 1,404 kB | 0.66 s |
| 7 | Loop-local `val xs = [e]` | 718,680 kB | 1.74 s | 1,564 kB | 0.88 s |
| 8 | `xs = [e]` overwrite on owned `[S]` | 714,036 kB | 2.03 s | 1,564 kB | 0.92 s |
| 9 | `d["k"] = e` overwrite on owned `Dict<text, S>` | 384,228 kB | 0.91 s | 1,396 kB | 0.33 s |
| 10 | `d["k"] = S(..); d.clear()` on owned `Dict<text, S>` | 384,204 kB | 0.83 s | 1,564 kB | 1.14 s |
| 11 | `#deep` `SArr(items: [S], n)`: `q = p` | 1,052,588 kB | 2.31 s | 1,232 kB | 0.19 s |
| 12 | `#deep` `SDict(m: Dict<text, i64>, n)`: `q = p` | 1,584,316 kB | 2.92 s | 1,404 kB | 0.63 s |
| 13 | `#deep` `SDictS(m: Dict<text, S>, n)`: `q = p` | 1,981,112 kB | 3.44 s | 1,404 kB | 0.71 s |

Reproducer & prevention specs:
- `test/01_unit/compiler/mir/native_struct_store_step3_repro_spec.spl`
- `test/01_unit/compiler/mir/native_struct_store_step3_prevention_spec.spl`

## Step four: deep `Dict<K, Struct>` copy, copy-on-read + exit-free for element reads, `mut`-param container refill, and borrowing call summaries (2027-01-01)

Implemented in `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (with minimal non-overlapping hooks in
`mir_lowering_stmts.spl`, `assignments_v1.spl`, `calls_lambda_capture_v1.spl`, `returned_struct_free_v1.spl`,
`returned_struct_free_arrays_v1.spl`, `returned_struct_free_structs_v1.spl`, and `returned_struct_free_objects_v1.spl`):

1. **Deep value-struct cloning on `Dict<K, Struct>` copies (`blk_dict_shallow_copy_v3` resolved):**
   - `emit_copy_dict_value_v4` (`rsf_resolve_dict_value_struct_layout_v4` / `rsf_local_is_value_struct_dict_v4`)
     clones every value-struct entry via `emit_copy_raw_struct_word_v3` when copying `Dict<K, Struct>` handles
     (`var d2 = d1`, `val d2 = d1`, `val m = box.ds.m`, `d2 = d1`, global dict stores, and inline lambda captures),
     while delegating to `mir_copy_dict_value_v1` for scalar/text/class/enum dicts.
   - `plan_dict_struct_v3` (`#dict4:Layout[#deep]`) and `maybe_free_overwritten_planned_dict_v4` admit `Dict<K, Struct>`
     locals initialized from `DictLit` or deep-copied dict places, copied into other bindings, reassigned, or passed to
     verified borrowing callees (`#dict_val_borrow#`), emitting `dict_s4_refill` and `owned_dict_s4_free_do`
     (`struct_refill_s4_exit_free`).
   - `try_emit_field_inplace_refill_v3` (`field_s4_refill`) and `rsf_refill_store_source_count_v2` now admit `#deep`
     value-struct fields containing `Dict<K, Struct>` (`SDictS`).
2. **Copy-on-read + scope-exit release for container element reads and `mut`-param container refill (`blk_index_elem_borrow_v3` resolved):**
   - `rsf_should_copy_val_container_record_v4` copies non-recursive refillable value structs read out of runtime
     containers (`val b = xs[i]`, `val b = d[k]`, `.first().unwrap()`, etc.) under AOT M6 value ownership (leaving
     recursive tree structs O(1) zero-copy and keeping `W-RECORD-ALIAS` verification intact), while
     `scan_literal_struct_let_v1` (`#m6_val_copy_let` / `#m6_val_copy_deep`) releases non-escaping copies at block/loop/function exit.
   - Enables in-place refill and release on element-borrowed `[Struct]` (`#arr_clear4` -> `arr_s4_refill`, `sarr_s4_elems_free_body`),
     element-borrowed `Dict<K, Struct>` (`#dict4` -> `dict_s4_refill`), `#deep4` structs (`struct_deep_s4_refill`) with
     element reads or verified `#arr_val_borrow#` / `#dict_val_borrow#` calls, and verified `mut xs: [Struct]` /
     `mut d: Dict<K, Struct>` parameters (`plan_mut_param_containers_v4`, with `copy_on_self_assign` protecting
     `fn(xs, xs[0])` self-argument aliasing and compile-time rejection when a second `Struct`-bearing parameter is read after the store).

### Measured before vs after step four (native LLVM, OptLevel.Speed, C runtime, Linux `aarch64`, 3,000,000 rounds each, `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`)

| # | Form (3,000,000 rounds each, 4-`i64`-field `struct S`) | Before Max RSS | Before Wall | After Max RSS | After Wall |
|---:|---|---:|---:|---:|---:|
| 0 | Control (no struct store) | 1,292 kB | 0.00 s | 1,256 kB | 0.00 s |
| 1 | `copied_dict_store` (`var d2 = d1; d1["k"] = e; d2["k"] = e`) | 767,796 kB | 1.47 s | 1,416 kB | 0.41 s |
| 2 | Per-call `copied_dict_once(d0, e)` (`var d2 = d0; d2["k"] = e`) | 2,026,108 kB | 3.73 s | 1,576 kB | 3.71 s |
| 3 | `passed_dict_store` (`d["k"] = e; peek_dict(d)`) | 384,328 kB | 0.71 s | 1,416 kB | 0.23 s |
| 4 | Per-call `passed_dict_once(e)` (`var d = {...}; d["k"] = e; peek_dict(d)`) | 2,165,944 kB | 3.66 s | 1,576 kB | 2.53 s |
| 5 | `borrowed_list_store` (`val b0 = xs[0]; xs[i % 2] = e`) | 384,240 kB | 0.65 s | 1,400 kB | 0.08 s |
| 6 | Loop-local `val b = xs[i % 2]; xs[i % 2] = e` | 384,312 kB | 0.65 s | 1,416 kB | 0.72 s |
| 7 | `borrowed_dict_store` (`val b0 = d["k"]; d["k"] = e`) | 384,332 kB | 0.71 s | 1,240 kB | 0.24 s |
| 8 | `param_list_store(mut xs: [S], i % 2, e)` (`mut` array param) | 767,692 kB | 1.24 s | 1,416 kB | 0.66 s |
| 9 | `param_dict_store(mut d: Dict<text, S>, "k", e)` (`mut` dict param) | 767,784 kB | 1.30 s | 1,412 kB | 0.78 s |
| 10 | `box.set_ds(src)` (`me set_ds(x: SDictS): self.ds = x`)* | 3,934,276 kB | 6.47 s | 1,628,284 kB | 4.05 s |
| 11 | `#deep4` `SArr`: `val b0 = q.items[0]; q = p; peek_list(q.items)` | 1,050,992 kB | 2.13 s | 1,400 kB | 0.11 s |
| 12 | `#deep4` `SDictS`: `val b0 = q.m["k"]; q = p; peek_dict(q.m)` | 1,974,120 kB | 3.29 s | 1,416 kB | 0.50 s |

\* Row 10 (`box.set_ds(src)`) eliminates the entire 2.31 GB `self.ds = x` field-store + outer-`x` leak via `field_s4_refill`; the remaining entry-container clone on by-value `x: SDictS` belongs to `struct_param_read_only_v1.spl` (Wave-9 Lane 1 boundary). Direct `box.ds = src` refills in place with zero container allocation.

Reproducer & prevention specs:
- `test/01_unit/compiler/mir/native_struct_store_step4_repro_spec.spl`
- `test/01_unit/compiler/mir/native_struct_store_step4_prevention_spec.spl`

Remaining intentional soundness stand-downs (pinned by prevention specs):
- untyped `list` stores, struct locals passed directly to arbitrary callees (`native_struct_store_step2_prevention_spec.spl`), `Dict<K, Struct>` escaping via `.values()` / non-primitive `.get()` / mutating callees, whole-field container replacement on `#deep` locals, and exit-free on `Optional`-wrapped returns.
