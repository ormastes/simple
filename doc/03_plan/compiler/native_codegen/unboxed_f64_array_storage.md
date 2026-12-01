# Unboxed `[f64]` array storage — scope and plan

Date: 2026-12-01 (trap decision and first-slice sequencing added the same day).
Base of the measurements: `release/1.0.0` @ `0ec534d056b`. Host: aarch64 Linux.
Status: **plan only — nothing implemented.** The storage change is too large to
land safely in one session (reasons in § 4); this file is the scope it produced.

## 1. Problem

After the float slab (#13065 / #13086) a float box is cheap, but every f64
written to an array is still a fresh 16-byte immortal box.
`test/05_perf/cross_language_suite/workloads/nbody/bench.spl`, compiled with the
interim seed `f43f68c218e` (`compile --native`) against this tree's runtime:
**0.42 s, 236 MB RSS** (C peer: 9.9 ms). 15 M array stores x 16 B = 240 MB, which
is the whole RSS.

## 2. Where f64 is boxed today

Only **array elements** are boxed. Locals, temporaries, call arguments and
struct/class fields already hold raw doubles in the seed; do not spend work
there.

| surface | array literal | `a[i]` read | `a[i] = v` write |
|---|---|---|---|
| Rust seed (`src/compiler_rust/compiler/src`) | `mir/lower/lowering_expr_collection.rs:401-447` — `BoxFloat` per element, then `ArrayLit` | `mir/lower/lowering_expr_struct.rs:656-662` `rt_array_get`, then `UnboxFloat` `:784-791` | `mir/lower/lowering_stmt.rs:1070-1105` — `BoxInt` index, `BoxFloat` value, `rt_index_set` |
| pure-Simple (`src/compiler/50.mir`) | `_MirLoweringExpr/method_calls_literals.spl:7518-7619` — `box_runtime_value` per element | `_MirLoweringExpr/expr_dispatch.spl:5381-5866` — `rt_array_get`, then `decode_runtime_value` (`rt_value_as_float`) | `mir_lowering_stmts.spl:3176-3215` — `box_runtime_value`, `rt_array_set` |

- `BoxFloat` / `UnboxFloat` become calls to `rt_value_float` / `rt_value_as_float`
  (`codegen/instr/mod.rs:1608-1626`, `:1664`; pure-Simple
  `cranelift_codegen_adapter.spl:2116-2118`).
- Both compilers know the static element type at every one of these sites
  (seed: `type_registry` -> `HirType::Array { element }`; pure-Simple:
  `index_result_hir_type`, `noted_runtime_elem_type`,
  `declared_container_read_type`). Today the type only selects the decode.
- Seed f64 fields are raw: `codegen/instr/fields.rs:93-127`. Pure-Simple fields
  take their MIR type from the declared field type
  (`mir_lowering_stmts.spl:4108`); the store path was **not** traced to the
  backend and must be confirmed before anyone claims field storage is raw there.
- Runtime: `RtCoreArray` (`src/runtime/runtime_native.c:1466`) holds `int64_t`
  tagged words in `data`. Two packed kinds exist: `RT_CORE_ARRAY_FLAG_BYTES`
  (0x08) and `RT_CORE_ARRAY_FLAG_U64_PACKED` (0x10), with the typed entry points
  `rt_typed_words_{u32,u64,i64}_{at,set,push}` (`:12671-12753`) and inline seed
  codegen (`codegen/instr/calls.rs:2221-2760`). There is **no f64 lane**;
  `rt_f64_array_alloc` (`:10085`) fills boxed `0.0`.

## 3. Measurement that decided the slice

A C replay of nbody's exact operation mix (about 48 M element reads, 15 M
writes), clang 23.1.0 `-O2`, linked against this tree's runtime with three
prototype accessors appended to a scratch copy of `runtime_native.c`. Three
alternating rounds, all three variants print the same energy
(`e=0.177946227`):

| variant | time (3 rounds) | max RSS |
|---|---|---|
| today's sequence: `rt_array_get` + `rt_value_as_float`; `rt_value_float` + `rt_index_set` | 0.50 / 0.65 / 0.45 s | 236 MB |
| one typed call per access, storage still boxed | 0.48 / 0.57 / 0.44 s | 236 MB |
| raw doubles in `data`, one out-of-line call per access, array validity check kept | 0.19 / 0.17 / 0.17 s | 1.8 MB |

Conclusions:

1. **A typed entry point over boxed storage is not worth landing** — about 3 %,
   and it does not touch RSS. It was the only candidate with no layout change.
2. **Raw storage is the fix**: about 2.6x faster and the leak disappears.
3. Raw storage with an out-of-line call is still about 17x C. The remainder is
   the per-access call plus `rt_core_as_array_checked` (`:3585`, registry
   membership). Reaching C needs the inline path with a hoisted data pointer
   that the `[i64]` lane already has in the seed — a second step, not the first.

## 4. Why the storage flip is not a one-session change

- **Audit set is every raw `->data` access, not the packed-flag sites.**
  `runtime_native.c` has about 138 raw element accesses (grep of `->data` element forms) and 48 `U64_PACKED` checks.
  For integers a missed site yields a wrong number; for f64 a missed site reads
  double bits as a tagged word and may dereference them as a heap pointer
  (`rt_core_deep_free_run`, `core_rc_child_count`, `rt_transient_heap_promote`
  / `_adopt`, `rt_core_dict_array_hash`, `rt_core_array_eq`,
  `rt_core_format_array_like`).
- **`rt_array_get` returns the raw word for packed arrays** (`:11691`, pinned by
  `rt_array_packed_reverse_index_enumerate_selfcheck.c`). Code paths that bypass
  typed lowering (for-in, `.push`, methods, closures, `[any]` aliases, the LLVM
  backend) emit `rt_array_get` + `rt_value_as_float`, so for an f64-packed array
  the generic get must box and the generic set must unbox.
- **Four surfaces must move together**: C runtime; Rust runtime twin
  (`src/compiler_rust/runtime/src/value/{collections,heap,numeric_kernels}.rs`,
  `sffi/equality.rs` — `check-rt-dual-implementation-ratchet.shs` fails a new
  C-only `rt_*`); seed lowering + codegen + `common/src/runtime_symbols.rs` +
  interpreter extern registry; pure-Simple lowering for both backends.
- **Two builds to measure**: the suite's `simple_native` column runs a prebuilt
  seed, so it needs a cargo seed rebuild; the pure-Simple side needs a Stage 2.
  A seed-only change is not acceptable by policy.
- **The generic array get/set hot path changes** (`rt_array_get`,
  `rt_array_set`, `rt_index_get`, `rt_index_set`, `spl_core_store_element`,
  `spl_core_array_value_at`), on top of #13222, which reworked the typed-word
  accessors.

## 5. Design

`RT_CORE_ARRAY_FLAG_F64_PACKED = 0x20`: `data` holds raw `double`s. The flag is
a storage optimisation: type-checked safe code cannot observe it.

1. **Static `[f64]` is not proof of representation.** A `[f64]`-typed variable
   can hold a boxed array (result of `.map`, `rt_f64_array_alloc`, a cast from
   `[any]`). Typed accessors check the flag and fall back to box/unbox, as
   `rt_typed_words_i64_at` does.
2. **Generic accessors box on read and unbox on write** when the flag is set.
3. **A non-float store into a packed array traps** (owner decision 2026-12-01).
   Any generic write (`rt_array_set`, `rt_index_set`, `rt_array_push`,
   `rt_array_insert`, fill/extend/concat into it) whose value is not a float
   raises a runtime type error through one dual-lane entry,
   `rt_typed_f64_store_type_trap`, shaped like `rt_typed_words_byte_write_trap`.
   An integer is not a float here: this follows the 2026-11-24 owner rule that
   float <-> int mixing is a type error, so there is no implicit int -> f64
   conversion on store. Safe code is already type-checked, so the trap is
   reachable only across an `unsafe` / `any` boundary. The array is never
   de-specialised: once packed, it stays packed.
4. New entry points, each with a Rust twin: `rt_array_new_with_cap_f64`,
   `rt_typed_f64_at`, `rt_typed_f64_set`, `rt_typed_f64_push`,
   `rt_typed_f64_store_type_trap`.
5. Compilers create a packed array only for a literal or `[]` whose declared
   element type is exactly `f64`, and emit the typed entry points only where the
   static element type is `f64`.

## 6. Steps

Sequencing: #13222 (typed-word element access skips the registry probe on a
recent hit) is merged on `release/1.0.0`. Every step below branches from a base
that contains it, and the f64 accessors use the same recent-hit validity path
as the `[i64]` accessors instead of calling `rt_core_as_array_checked` cold.

| step | content | proof |
|---|---|---|
| S1 | Characterisation selfcheck of **today's boxed** behaviour: `==`, `contains`, `index_of`, `sort`/`sorted`, `min`/`max`, `sum`, hash-as-dict-key, `to_string`, slice, concat, copy, insert/remove/pop, for NaN, -0.0, +/-inf, subnormal. Test only, no runtime or compiler code. | new `src/runtime/test/rt_f64_array_semantics_selfcheck.c`, green on the unmodified runtime |
| S2 | **First implementation slice, end to end, one PR**: runtime flag + the five entry points in C and the Rust twin, with every one of the ~138 element-access sites classified (handles packed / cannot receive packed, with the reason); seed lowering for literal, read, write and `.push` (`runtime_symbols.rs`, interpreter extern registry); pure-Simple lowering for the same four sites on both backends. Accessors are out-of-line calls. | below |
| S3 | Inline read/write with a hoisted data pointer, mirroring `compile_inline_typed_words_*`, in both compilers. | nbody ratio to C; S2's whole proof set again |

**Why S2 is one PR.** A runtime lane that no compiler emits is unused code, and
a seed-only lowering is a seed-only perf fix; neither may land alone. S2 is
therefore the smallest unit in which every new runtime symbol has an emitting
call site in both compilers. Nothing in S2 may be left for a follow-up: a site
that cannot be finished is a reason to hold the PR, not to split it.

**S2 proof set.**
- Red first: the S1 selfcheck extended to run every case over a packed array
  fails to link (no entry points), then passes and matches the boxed results
  byte for byte, except the one decided difference — a non-float store traps.
- Trap: a string, an integer, `nil` and a bool stored through `rt_array_set`,
  `rt_index_set` and `rt_array_push` each raise the type error; the array is
  unchanged afterwards. Same cases in the Rust lane.
- ASan and TSan builds of the selfcheck; deep-free, transient promote/adopt and
  fork-freeze selfchecks over a packed array.
- Seed rebuild: nbody / matmul / spectral_norm and all 17 workloads, time and
  RSS, 5 alternating runs, binary identity, identical checksums.
- Stage 2 build from the rebuilt seed: the same table; the compiler's own
  `[f64]` code now takes this lowering, so a Stage 2 -> Stage 3 pass is part of
  the proof.
- Gates: `check-c-runtime-compiles-push.shs` (base vs branch),
  `check-runtime-api-regression-push.shs`,
  `check-rt-dual-implementation-ratchet.shs`, `check-dual-run-shadow.shs`,
  `rt_typed_words_hot_path_selfcheck.c` still green, lint of each changed
  `.spl` one file at a time.

Expected from § 3: about 2.6x on nbody and RSS from 236 MB to under 2 MB after
S2; the remaining gap to C is S3's.

## 7. Negative cases every step must keep green

- NaN payload, -0.0, +/-inf, subnormal round-trip bit-exact through store/load.
- Aliasing: `val b = a` then `a[0] = x` is visible through `b`; `a.copy()` is
  not. `val x: any = a[0]; a[0] = 2.0` leaves `x` unchanged.
- A packed array passed to untyped / `[any]` code: read, float write, float
  `push`, for-in, `len`, `to_string`, equality with a boxed array of the same
  values.
- A non-float written to a packed array from untyped code traps (§ 5 item 3)
  and never corrupts a slot.
- A boxed array reaching `[f64]`-typed code.
- An `[f64]` array reaching an `[i64]`-typed parameter through `any`: no memory
  unsafety (the inline `[i64]` readers test only `U64_PACKED`).
- FFI: anything that takes the `data` pointer (`rt_array_write_span`,
  `rt_array_fill_span`, `runtime_packed_span.c`, SDL / numeric kernels).
- Accounting: registry count, total allocs and the allocation observer move as
  documented; a transient-scope packed array is reclaimed; `rt_rc_release` of a
  packed array frees no element.
- Threads: packed arrays under `run_parallel`.

## 8. Not in scope

Struct/class f64 fields (already raw in the seed; pure-Simple to be confirmed),
`[f32]`, nested `[[f64]]` beyond the leaf arrays, dict values, tuples.
