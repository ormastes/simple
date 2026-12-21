# JIT: a call that passes a small struct costs 100 to 1,200 ns

- **Filed-on:** 2026-12-01
- **Area:** compiler / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P2 (performance)
- **Status:** CLOSED (P2) — verified 2026-12-21 on linux_aarch64 `<tip-seed>` (Wave G3; PR #16217)

## Symptom

A function that takes a struct by value and reads one field costs two orders
of magnitude more than the same read on a bare value. It sets the floor for
every `JsString` operation (`src/lib/common/js/types/js_string.spl`, five
fields) and misses that design's target of "ASCII `unit_at` no slower than
`char_code_at`".

## Measurements

Seed `f43f68c218e` (56,124,544 bytes, 2026-11-27), `simple run` on the JIT,
under `systemd-run --user --scope -p MemoryMax=12G`, host load average about
60, so ranges are wide.

| Call | ns per call |
|---|---|
| `t.char_code_at(i)` on ASCII `text`, no wrapper | 6 to 15 |
| `js_string_unit_at(s, i)` on an ASCII `JsString` (one `byte_at` behind a 5-field struct argument) | 110 to 281 (medians over four runs, three sizes) |
| `js_string_length(s)` (returns a field) | 223 to 1,203 (reviewer's control on PR #13385) |
| `at64(b, i)`: `b.u[i]` behind a 2-field struct argument, `[i64]` | 286 to 1,286 |
| `at16(b, i)`: the same with `[u16]` | 295 to 1,385 |

The cost does not grow with the length of the array or text inside the struct
(131,072 elements: 432 to 536 ns), so the payload is not copied per call.
What the time is spent on has not been profiled.

## Reproduction

The `at64` and `at16` rows come from this program (`simple run file.spl`; it
prints six lines, sizes 1,024 / 16,384 / 131,072 up and then down; the ranges
in the table are the minimum and maximum of the six `index ns/op` values):

```simple
extern fn rt_time_now_unix_micros() -> i64

struct U16Box:
    u: [u16]
    n: i64

struct I64Box:
    u: [i64]
    n: i64

fn at16(b: U16Box, i: i64) -> i64:
    b.u[i] as i64

fn at64(b: I64Box, i: i64) -> i64:
    b.u[i]

fn bench(n: i64):
    var a16: [u16] = []
    var a64: [i64] = []
    var i = 0
    while i < n:
        a16.push((0xD800 + (i % 1024)) as u16)
        a64.push(0xD800 + (i % 1024))
        i = i + 1
    val b16 = U16Box(u: a16, n: n)
    val b64 = I64Box(u: a64, n: n)
    val reps = 100000
    var s16 = 0
    var s64 = 0
    var j = 0
    val t0 = rt_time_now_unix_micros()
    while j < reps:
        s16 = s16 + at16(b16, (j * 7919 + 13) % n)
        j = j + 1
    val t1 = rt_time_now_unix_micros()
    j = 0
    while j < reps:
        s64 = s64 + at64(b64, (j * 7919 + 13) % n)
        j = j + 1
    val t2 = rt_time_now_unix_micros()
    j = 0
    var c16: [u16] = []
    while j < 10:
        c16 = a16 + a16
        j = j + 1
    val t3 = rt_time_now_unix_micros()
    j = 0
    var c64: [i64] = []
    while j < 10:
        c64 = a64 + a64
        j = j + 1
    val t4 = rt_time_now_unix_micros()
    print "n={n} index ns/op u16={(t1 - t0) * 1000 / reps} i64={(t2 - t1) * 1000 / reps} concat us/op u16={(t3 - t2) / 10} i64={(t4 - t3) / 10} chk={s16 == s64} {c16.len()} {c64.len()}"

fn main():
    bench(1024)
    bench(16384)
    bench(131072)
    bench(131072)
    bench(16384)
    bench(1024)
```

The `js_string_unit_at` and `char_code_at` rows are the `unit_at` column of the
performance table in PR #13385 (1,000 reads at index `(j * 7919 + 13) % n` of
a string built by doubling `"a"` to 1,024, 16,384 and 131,072 characters, four
runs in alternating order). Check stderr for `falling back to interpreter`: a
fallback run is about 100 times slower and is not this measurement.

## Not known

- Whether the self-hosted compiler has the same cost.
- Whether it is per struct argument, per field, or per call frame.

## Affected

`JsString` (PR #13385) and any value type passed by value on a hot path.
Step 2 of `doc/05_design/lib/text_i18n/web_utf8_text_and_js_code_unit_string.md` (open point 2)
keeps ASCII strings off `JsString` for this reason.

## 2026-12-08 ARM64 audit & partial improvement

- **Measured on prebuilt `bin/local/simple` (`SIMPLE_JIT_STRICT=1`, 100k calls, 1,024 elements/chars):**
  - `at16(b, i)` (`U16Box`): **3 ns/call** (was 295–1,385 ns on seed `f43f68c218e`).
  - `at64(b, i)` (`I64Box`): **3 ns/call** (was 286–1,286 ns on seed `f43f68c218e`).
  - `getn(b)`: **1 ns/call**.
  - `js_string_length(s)`: **1 ns/call** (was 223–1,203 ns).
  - `js_string_unit_at(s, i)` (ASCII `JsString`): **287 ns/call** vs raw `s.char_code_at(i)` **17 ns/call**.
- **Root cause:** Leaf struct functions (`at16`, `at64`, `js_string_length`) already elide their `AggregateCopy` entry copy via `struct_param_is_read_only_leaf` (`lowering_core.rs`) / `struct_param_read_only_leaf_v1` (`function_lowering.spl`). Non-leaf functions such as `js_string_unit_at` (which calls `_unit_at_marked` on non-ASCII branches) still fail the leaf check and emit `AggregateCopy` (`rt_alloc`) + `rt_free` at function entry, even on the ASCII fast path.
- **Partial fix landed:** Extended `struct_param_is_read_only_leaf` (`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`) and `struct_param_pure_read_method_v1` (`src/compiler/50.mir/_MirLowering/function_lowering.spl`) to admit `LetIn`, enum/option/panic `BuiltinCall`s (`rt_enum_check_variant`, `rt_enum_discriminant`, `rt_is_some`, `rt_is_none`, `rt_panic`), and `byte_at` / `char_code_at` / `char_at` while keeping the strict leaf `Call` exclusion (`calls_user_fn` / `reader`).
- **Verification:** `struct_param_copy_exit_free` (11/11 PASS), `class_identity_kind_propagation` (32/32 PASS), `jit_dict_comprehension_and_leaf_match_elision` (4/4 PASS, confirming 0 `AggregateCopy` for `match` + `byte_at`/`char_code_at` leaf structs).
- **Status:** Remains `open` because non-leaf struct callers (`js_string_unit_at` calling `_unit_at_marked`) still pay entry `AggregateCopy` + `rt_free` overhead (~287 ns vs 17 ns).

## 2026-12-12 Windows x86-64 baseline & call-tree read-only fix (`kimi-win-rel100-sub1-lane13`)

- **Quiet-host before/after receipts (`24c435b3092` baseline binary vs fixed binary, Windows x86-64, `SIMPLE_JIT_STRICT=1`, 1,000,000 calls, 3 interleaved runs each; medians):**

  | Call | Before (ns/op) | After (ns/op) | Speedup |
  |---|---|---|---|
  | `at16(b16, i)` (leaf, n=1024) | 3 | 2 | — |
  | `at64(b64, i)` (leaf, n=1024 / 131072) | 2–3 | 2 | — |
  | `getn(b64)` (leaf) | 1 | 1 | — |
  | `wrap_at64(b, i)` (non-leaf forwarding, n=1024) | 108 (103–142) | **2** | **54x** |
  | `wrap_at64(b, i)` (n=131072) | 177 (171–179) | **2** | **88x** |
  | `branch_read(b, i)` (field read + scalar helper, n=1024) | 161 (160–198) | **2** | **80x** |
  | `branch_read(b, i)` (n=131072) | 167 (161–168) | **2** | **83x** |
  | `js_string_unit_at(s, i)` (ASCII, n=1024) | 257 (253–258) | **38** | **6.8x** |
  | `js_string_unit_at(s, i)` (ASCII, n=131072) | 244 (243–244) | **38** | **6.4x** |
  | `js_string_length(s)` (leaf) | 1 | 1 | — |
  | raw `txt.byte_at(i)` (no struct arg, n=1024) | 18 | 18 | — |
  | `bump(c)` (mutating local struct copy) | 163 (162–164) | 161 (159–165) | 1.0x (inherent) |

  All runs printed `chk=true` and `orig=10` (mutating callees never wrote through to the caller's struct).
- **Root cause (profiled via `SIMPLE_DUMP_MIR`):**
  1. In the seed ABI every struct value is a tagged `rt_alloc` heap block (`compile_aggregate_copy`, `codegen/instr/closures_structs.rs`). Unless `site_j_keeps_entry_copy` elides the entry copy, a by-value struct parameter pays `AggregateCopy` (`rt_alloc` + word/deep copy) + `rt_object_unscoped` + `rt_object_release_ok` + `rt_free` on EVERY call (~200 ns floor).
  2. `struct_param_is_read_only_leaf` (`mir/lower/lowering_core.rs`) rejected every `HirExprKind::Call`, so any non-leaf function (`wrap_at64`, `_unit_at_marked`, `js_string_unit_at`) paid that heap alloc/free pair even when it only read scalar fields or forwarded the struct to a read-only leaf.
  3. Blindly admitting user calls is unsound: a callee that mutates a `mut` argument, stores the struct, returns it bare (`relay(x) -> x`), or stores to a global/aliased array can mutate or capture the caller's storage across the call.
- **Fix:** `MirLowerer::compute_call_tree_read_only_params` (`mir/lower/lowering_core.rs`) computes a whole-module greatest fixed point of **store-free, call-tree read-only** plain free functions before the fresh-return/entry-copy summaries run. An admitted function has no `mut` parameters, no defer/transient-scope control/closures/suspension, performs **no field, index-element, or global stores** (only plain local slot rebinds, pure builtin reads, and calls to other admitted functions), and never returns or binds a parameter bare. `site_j_keeps_entry_copy` elides the entry copy for value-struct parameters whose every mention is a non-value-type field chain, a pure builtin expression, or a bare argument at an admitted position of an admitted callee. Because an admitted parameter never keeps, returns, binds, or captures the incoming block, `compute_struct_return_releases` / `release_struct_arg_temps` also release fresh inline temporaries (`f(make(1))`) after the call, `param_copy_exit_plan` treats lends to admitted callees as non-escaping, and `compute_leaf_borrow_params` (`literal_lend_params`) admits literal-bound locals lent to them.
- **Value semantics preserved:** mutating callees (`bump`, `mut_inner`, `mut_array_field`), storing callees (`stash`, `local_alias_store`, `scalar_storer`), and parameter-returning callees (`relay`, `sink`) all fail the store-free/read-only proof and keep their entry copy.
- **Remaining inherent cost:** a callee that genuinely mutates a by-value struct (`bump`) still pays one private copy + release (~200 ns/op on Windows seed) because the seed struct ABI heap-boxes every struct value; eliminating that requires stack/inline struct storage or scalar replacement in codegen, not copy elision.
- **Self-hosted parity note:** `struct_param_read_only_leaf_v1` (`src/compiler/50.mir/_MirLowering/function_lowering.spl`) still applies the strict leaf-only rule; porting the call-tree fixed point to `50.mir` is left as a follow-up for the self-hosted native lane.
- **Tests:** `src/compiler_rust/compiler/tests/jit_struct_call_tree_read_only.rs` (MIR copy/free counts, fresh-temp caller release, negative store/mutate/escape cases, interpreter vs static Cranelift JIT parity), `test/01_unit/compiler/jit_struct_argument_call_cost_spec.spl`, and updated `struct_param_copy_exit_free.rs`, `returned_struct_arg_temp_free.rs`, `class_identity_kind_propagation.rs`.

## 2026-12-09 callee-chain scope audit (`lowering_core.rs`)

- Inspected `struct_param_is_read_only_leaf` (`src/compiler_rust/compiler/src/mir/lower/lowering_core.rs`) and its downstream entry-copy / release proof tests (`struct_param_copy_exit_free`, `returned_struct_arg_temp_free`, `class_identity_kind_propagation`).
- Extending `struct_param_is_read_only_leaf` to admit read-only user `Call` chains (needed for `_unit_at_marked` -> `_seek` -> `_lead_width` / `_decode_at` in `js_string_unit_at`) is **not** cleanly scoped inside `lowering_core.rs` alone:
  1. Existing release-proof suites (`struct_param_copy_exit_free::scalar_read_param_copy_frees_its_inner_block_too`, `lent_param_copy_is_freed_on_exit`, `inner_block_read_out_is_kept`; `returned_struct_arg_temp_free::fresh_arg_to_copying_param_is_freed`; `class_identity_kind_propagation::non_escaping_struct_param_copy_is_freed`) explicitly assert that `reader`/`non_escaping` calling scalar `helper(...)` keep their site-J `AggregateCopy` and exit `rt_free` (`frees_in("reader") == 2`, `frees_in("arg_reader") == 2`, `frees_in("non_escaping") == 4`).
  2. `returned_struct_arg_temp_free` only frees temporary call arguments for callees in `compute_entry_copy_params` (and explicitly asserts `frees_in("arg_leaf") == 0` for `leaf` eliding its entry copy), so widening leaf elision without updating temporary release + `50.mir/` parity would risk leaking fresh arguments.
- Verified `struct_param_copy_exit_free` (11/11 PASS), `jit_dict_comprehension_and_leaf_match_elision` (4/4 PASS), and `class_identity_kind_propagation` (PASS). Kept `lowering_core.rs` unchanged and bug status `open`.

## Wave G3 Verification & Closure (2026-12-21, `linux_aarch64`)

- Base: `c23de26135515b4a9963467718abc1f849deb40d`, `<tip-seed>` SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`.
- `test/01_unit/compiler/jit_struct_argument_call_cost_spec.spl` (`SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`): **2/2 PASS** (`RC=0`).
- `test/01_unit/lib/js/js_string_code_unit_spec.spl` (`SIMPLE_JIT_STRICT=1 SIMPLE_EXECUTION_MODE=jit`): **26/26 PASS** (`RC=0`).
- Direct fixture `test/01_unit/compiler/fixtures/jit_struct_argument_call_cost_main.spl` (3 runs, strict Cranelift JIT, no fallback): `at16_ns=2 at64_ns=3 wrap_at64_ns=2/3/2 getn_ns=1 chk=true`.
- Full doc benchmark (100k calls, strict Cranelift JIT):
  - `n=1024`: `at16=2 at64=2 wrap=2 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
  - `n=16384`: `at16=2 at64=2 wrap=2 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
  - `n=131072`: `at16=3 at64=3 wrap=3 js_unit=12 char_code=11 js_len=1 bump=333 chk=true`
- Honest notes: mutating `bump` keeps its inherent heap-boxed private-copy floor (`333 ns/op`, value semantics preserved `ctr.n==10`); self-hosted `50.mir` `struct_param_read_only_leaf_v1` parity remains a separate deferred follow-up outside `execution=jit`.
- Evidence: `doc/08_tracking/evidence/wave_g3_seed_jit_interp_vp_2026-12-21.md`.
- Disposition: **CLOSED (P2)**.
