# A dropped array of structs is never freed (seed native / JIT)

- **Status:** smallest slice fixed in the Rust seed 2026-12-05, branch
  `work/native-array-drop-free-20261205` (a fresh `[S]` local or discarded call
  result that dies without escaping); the rest is listed under "Remaining"
- **Found:** 2026-12-05, while measuring PR #14249 (`[x, x]` stored one
  pointer twice)
- **Lane:** Rust seed, `native-build` (cranelift, C runtime); JIT shares the
  MIR lowering
- **Severity:** memory leak, 4 blocks per call, unbounded in a loop
- **Related:** `native_struct_arg_per_call_leak_2026-12-01.md` (struct locals),
  `generic_fn_returns_struct_arg_as_alias_native_2026-12-01.md` (#14249)

## Reproducer

```simple
struct Memo:
    length: i64

fn pairc(x: Memo) -> [Memo]:
    [x, x]

fn main():
    var a = Memo(length: 1)
    var i = 0
    var s = 0
    while i < 100000:
        val pc = pairc(a)
        s = s + pc[1].length
        i = i + 1
    print "sum={s}"
```

Live blocks from an `LD_PRELOAD` malloc shim (live set; reports unknown frees),
`SIMPLE_NATIVE_BUILD_RUST=1 simple native-build`:

| lane | live blocks | note |
|---|---|---|
| seed before #14249 | 300,134 | the two slots shared one block |
| seed with #14249 | 400,134 | two distinct element blocks (the shim run prints 60 more than the 400,074 the probe was first measured at: startup allocations) |
| this change | 11 | 0 unknown frees |

Per call: array header, array data buffer, and one outer block per element
(the first `x` is a snapshot, the last is the callee's entry copy handed over
by `array_literal_param_moves`).

## Root cause

No pass ever released an array of structs on the all-lanes path:

- `returned_struct_free` frees struct results (`StructReturnReleases`:
  `release_locals`, `literal_locals`, `bind_locals`, `param_copy_exit_plan`),
  but a call returning `[S]` was not a fresh struct, and a local holding it was
  not a candidate.
- The array release in `array_move.rs` (S1, `block_release_locals`) is JIT-only
  (`block_array_release`) and admits scalar elements only
  (`is_release_scalar`), so it never covers `[Memo]`, and never runs on native.
- `rt_array_free_deep` cannot be the primitive: its classifier refuses any
  heap word that is not a registered array or string, so a `[Memo]` returns 0
  and frees nothing.

## Fix (2026-12-05)

`returned_struct_free.rs`, `lowering_stmt.rs`, `lowering_core.rs`; all lanes,
same gates as the struct releases (`releases_ok`: no `defer`, suspension or
transient-scope control).

- **Fresh-array callees** (`compute_fresh_array_returns`): a function whose
  every result leaf is a non-empty array literal of the element type, each
  element owned: a struct literal of that type, a fresh-struct call, or a
  value struct read from a named place (the literal snapshots those since
  #14249, `lower_array_expr`; the last mention of a parameter moves its entry
  copy, still a private block). Excluded like the struct summaries (extern,
  overloads, `rt_*`, generics, methods). An array built by `push`, returned
  from a field, a global or a parameter is not fresh.
- **Caller plan** (`StructReturnReleases::array_locals`,
  `discarded_array_calls`): `val r = <fresh-array call or array literal>` where
  every other mention is `r.len()` or a scalar field read/write through an
  index (`r[i].f`, `array_read_exempt`), all after the `Let` in its list.
  Anything else (returned, bound, stored in a field, global or collection,
  captured, a bare `r[i]`, another method, reassigned) keeps the array. The
  flag says whether the elements are owned: a value-struct literal whose every
  element is owned, or any fresh-array call; an array of classes, or a literal
  with an element that may alias, frees its buffer only.
- **Lowering**: confirmed only when the stored register is the plain call
  result (`last_plain_call`) or the `ArrayLit` just emitted. The release rides
  `struct_release_ready`, so it runs at list end and on every `return` after
  the `Let` (`break`/`continue` edges leak, never a wrong free). A discarded
  call is released right after the call. `emit_fresh_array_release` emits a
  loop (`rt_array_len` / `rt_array_get`, synthetic `__array_release_index`
  local) freeing each element's outer block behind the heap-tag check, then
  `rt_array_free` (it unregisters and untracks from an open transient scope;
  both runtimes already define it, no new `rt_*`).

Only the OUTER block of each element is freed. Inner value-struct blocks of an
element (`Memo` with an `Inner` field) are not (no `InnerFree` proof for
array elements yet); text and array fields are never freed. That leaves the
old leak for those inner blocks, never a new free.

## Evidence

Same shim and probe as above, 100,000 calls: **400,134 -> 11 live blocks,
0 unknown frees**. 2,000,000 calls, alternating run order, 3 rounds, binaries
`99b503541b2f385b` (before) and `dbe84e4f192941c9` (after):

| | wall | max RSS |
|---|---|---|
| before | 1.31-1.35 s | 477 MB |
| after | 0.46-0.47 s | 1.1-1.3 MB |

A 20,000-iteration negative probe (arrays returned, stored in a field, a
global and a collection, an element bound to a local, a class array, a place
literal whose source is also bound, `push`-built and aliasing callees, early
returns, allocator churn between free and read) prints the same result on the
before and after seeds in plain native, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`
and `SIMPLE_MEM_HARDEN=1`, and the shim reports 0 unknown frees on both
(live blocks 1,306,824 -> 646,814: the escaping shapes still keep theirs).

Tests: `compiler/tests/fresh_array_local_release.rs` (red first: 5 of 7
failed on the base lowering; positives, one row per negative, class buffer
only), `driver/tests/jit_error_paths_parity.rs`
`fresh_struct_array_drop_and_escapes_match_interpreter`. One count changed
intentionally: `returned_struct_free.rs` `result_in_array` 0 -> 1 (`[r]` holds a
snapshot of `r`; its death frees that copy, `r` itself is still not freed).

## Edges follow-up (2026-12-05, `work/fresh-array-edges-20261205`)

- **`break` / `continue`**: a fresh array local is also released on every
  `break` / `continue` after its `Let` that leaves the list holding the `Let`
  (nested through `if` arms, never through a loop nested in that list: such a
  jump targets the inner loop and the array stays live). Planned in
  `exit_releases` (`collect_loop_exits`); lowering already ran
  `emit_exit_struct_releases` on those edges. A jump before the `Let`, or one
  that only leaves a loop nested inside the array's scope, adds nothing.
- **`for e in r`** over the local: the iterable mention is exempt when the loop
  variable only reads scalars (`e.f`), never bare, bound, passed, returned,
  stored or captured (`array_read_exempt`). The array is freed at list end,
  after the loop; `return` inside the body is an exit edge as before.
- **Inner value-struct blocks of an element** (`Outer` with an `Inner` field):
  for an array LITERAL whose elements are all struct literals or fresh-struct
  calls, the inner blocks every element lists (intersection of
  `literal_inner_fields` / `fresh_inner_fields`) are freed under the outer block
  (`array_inner`, `emit_guarded_struct_free_with_inner`). A place element
  (snapshot) or an element without the field empties the intersection. Safe
  because every other mention is `len()` / a scalar read, so no inner block
  is read out.

Evidence (shim = `LD_PRELOAD` live-set malloc counter, `native-build`, seed
binaries `8463d20bb9d67920` before, `4c82fe3a191895f4` after, 0 unknown frees
throughout):

| probe (100,000 iterations) | live before | live after |
|---|---|---|
| continue/break + `for` over a fresh `[Memo]` | 400,134 | 11 |
| `[Outer(.. Inner(..)), make_outer(i)]` + `for` | 600,133 | 10 |
| negative mix (field push in `for`, early return in `for`, continue/break) | 110,099 | 30,059 (the pushed elements) |

All three print the same result before/after, also under
`MALLOC_CHECK_=3 MALLOC_PERTURB_=165`. 2,000,000 iterations of the first
probe, alternating run order, 3 rounds: before 1.36-1.76 s / 477 MB RSS, after
0.46-0.70 s / 1.1-1.3 MB.

Tests: `compiler/tests/fresh_array_local_release.rs` (red first: 2 of 11 failed
on the base lowering for edges/`for`; the inner-block test failed 1 of 14 with
the `array_inner` insert disabled; 14 pass), `returned_struct_free.rs` (15),
`driver/tests/jit_error_paths_parity.rs` `fresh_*` (2).

## Remaining

- An array built by index set, returned from a field, or one whose `push` receives a place is not fresh (buffer-only for a local); `push`-built arrays of fresh blocks are done, see the last section.
- `Option`/`Result` wrapping a fresh array whose payload the caller BINDS (`if val Some(a) = r`, `match`, `.unwrap()`, `?`): kept unfreed; only variant-test reads and discarded calls are freed (see "Option / Result of a fresh array" below). Arrays of text.
- Inner blocks of elements of a fresh-array CALL result (the callee summary
  `compute_fresh_array_returns` lists no inner fields yet) and of place
  elements.
- A `break` / `continue` inside a block EXPRESSION in the array's scope (not a
  statement-list `if`) still leaks rather than frees.
- **Pure-Simple twin: MIR-level port landed 2026-12-05, Stage 2 not run.** `compute_fresh_array_returns_v1`,
  `scan_array_release_let_v1`, `maybe_register_array_let_v1`, `emit_fresh_array_release_v1` and
  `maybe_free_discarded_array_call_v1` in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`
  (same opt-in, `free_returned_structs`); the literal marks its elements owned in `lower_array_lit`
  (`array_lit_owned`), and an element whose snapshot is not confirmed frees the buffer only. Narrower than
  the seed: a callee's elements are admitted only as struct literals, fresh-struct calls or a parameter that
  keeps its entry copy (field / global / index place elements are not), and an Index place element is not
  snapshotted at all (`maybe_copy_struct_value` declines a decoded `i64` element). Spec:
  `test/01_unit/compiler/50.mir/array_literal_release_spec.spl`.
  **Edges follow-up (twin of #14325, 2026-12-05):** `break` / `continue` release a fresh array whose frame sits
  inside the innermost loop (`emit_pending_struct_releases_for_loop_exit_v1`, now also run under
  `free_returned_structs` alone, restricted to array syms); `for e in r` with a scalar-only loop variable is an
  exempt mention (`rsf_array_read_exempt_count_v1`); a literal local whose elements all list an inner block
  (struct literal / ctor via `rsf_leaf_inner_indices_v1`, fresh-struct call via `fresh_inner_fields`; intersection
  in `rsf_array_literal_inner_v1`) frees it under each element block (`array_release_inner_syms`). A literal
  local of fresh-struct calls is now admitted (it was not before). Stage 2 still not run; inner blocks of a
  fresh-array CALL result remain unfreed, as in the seed.
  **Shapes follow-up (twin of #14363 / #14411 / #14443, 2026-12-05, `work/twin-array-shapes-20261205`):**
  a primitive layout (`RSF_PRIM_LAYOUT_V1`, buffer only, no element loop) for literal locals, fresh calls
  (kept or discarded) and push-built locals; `var r: [S] = []` whose every `r.push(x)` is a fresh block of
  `S` owns its elements (`rsf_push_scan_v1`, `rsf_pushed_leaf_local_ok_v1`), a pushed place frees the buffer
  only; a parameter's single bare mention in a returned literal moves its entry copy in
  (`rsf_literal_moves_param_v1`); bare `r[i]` and `for e in r` of a primitive array are read-only. Untyped
  flat-HIR primitive elements (`n`, `n + 1`, `not a`) are recognised by `rsf_elem_is_prim_v1`.
  `r.push(x)` evaluates to the array handle, so a push whose value is used (returned, bound, stored, a
  tail) hands the array out: `rsf_dropped_push_count_v1` must count every push as dropped (statement,
  loop-body value, or an `if` / `if`-chain / block arm in either position) or the local is kept.
  The prim `r[i]` exemption excludes a literal range index (conservative: `rt_slice` copies; a range held
  in a local still goes through the plain index read), and mode >= 4 registration needs
  an owned literal.
  `array_literal_release_spec` 36/36 (28/34 before); 11 other 50.mir release specs and
  `test/02_integration/compiler/if_val_optional_text_array_spec.spl` green. Stage 2 not run.

## Moved param element is owned again (2026-12-05, `work/seed-param-move-fresh-array-20261205`)

#14348 narrowed array-literal place snapshots to real duplicates, so
`fn wrap(x: Memo) -> [Memo]: [x]` left `compute_fresh_array_returns` and its
callers leaked the header and buffer (wrap x100k: 300,134 live blocks).
`array_element_owned` now also accepts a bare by-value param element that
`array_literal_param_moves` moves (non-mut, non-self, keeps its site-J entry
copy, every mention a bare element of the returned literal, no lambda or
hazard): the last mention hands the private entry copy to the array. The
`keeps_entry_copy` predicate is threaded into `compute_fresh_array_returns`
(both callers). Field, global and local places mentioned once stay unowned;
a local `[x]` literal (not a return leaf) passes an empty move set.

Evidence (shim from above, wrap x100k, `native-build`, 0 unknown frees):
seed `2262a817c45bdaae` (base a8c4192307f) 300,134 live; seed
`3011a7426017507e` (this change) 12 live. `t4.spl` prints `a=7 n=3` on both.
Tests: `fresh_array_local_release` 17 -> 18 passing (red first:
`moved_param_element_makes_the_callee_fresh` got (0,0), wanted (1,1)); negatives
`wrap_used_after`, `wrap_mut`, `one_field_callee` stay unfreed.

## Primitive arrays and push-built arrays (2026-12-05, `work/seed-fresh-array-shapes-20261205`)

- **Arrays of `i64`/`i32`/`f64`/`bool`** (`release_primitive_elem`, `release_array_elem` in
  `lowering_core.rs`): a fresh literal local or fresh-array call result that dies without escaping
  frees its buffer only (`rt_array_free`, no element loop; the flag is `false`). Allowed reads
  besides `len()`: `r[i]` of a primitive element (also an element store) and `for x in r`
  (`array_read_exempt`, `prim_elems`). A callee whose every leaf is a non-empty literal is fresh. The
  packed `[f64]` literal (`rt_array_new_with_cap_f64`) is confirmed as stored in `fresh_array_stored`;
  a discarded call releases with the element flag of its type (it was hard-coded `true`). `u8`, `u64`
  and text keep their own constructors/ownership and are not admitted.
- **Arrays built by `push`** (`push_receivers`, `pushed_leaf_local`): `var r: [S] = []` whose other
  mentions are `r.push(arg)` receivers (arg does not mention `r`), `len()` and scalar reads is
  released at list end and on exits. Elements are owned only when EVERY push argument is a struct
  literal of the element type or a fresh-struct call; otherwise (or for a class `S`) the buffer only.
  `push` stores its argument as-is (no snapshot, unlike an array literal), so a pushed PLACE aliases
  even when pushed twice: it is never owned. A callee `var r = []; r.push(make(i)); r` (top-level
  `Let`, all pushes owned, `r` only returned) is a fresh-array callee, so its callers release the
  header, buffer and elements. Prims are not admitted for push-built callees (typed push lanes are
  not confirmed at lowering).
- **`Option`/`Result` wrapping a fresh array: skipped.** `wrapped_locals` / `compute_fresh_wrapped_returns`
  model a scalar-or-single-struct payload (`rt_enum_release_fresh` then one guarded outer free); an
  array payload needs the element loop, the owned flag and a callee summary keyed by payload kind, i.e.
  a new release path, not a mapping onto the existing machinery.

Evidence (`LD_PRELOAD` live-set shim, `native-build`, 100,000 iterations, 0 unknown frees; seeds
`3c819352b6543cb7` before = base `162058e882f` + test file, `607967e068509e6d` after):

| probe | live before | live after |
|---|---|---|
| primitive: `[i,i+1,i+2]` local, fresh `[i64]` call kept + discarded, `[f64]` literal and call, `[bool]` | 1,200,136 | 20 |
| push: local push of literal + fresh call, pushing callee (kept and discarded) | 1,200,133 | 14 |
| negatives (pushed place, escaping return, field store; 20,000 iterations) | 200,141 | 160,141 (the pushed-place buffers only) |

All three print the same result before/after and under `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`;
`t4.spl` prints `scope=true a=7 n=3`.

Tests: `fresh_array_local_release` 24 passing, was 21 on the base lowering with the new fixtures (red first: `primitive_array_is_freed_buffer_only`,
`array_pushed_only_with_fresh_structs_is_freed_with_its_elements`,
`pushed_place_never_makes_the_array_own_elements` failed on the base; the escape and non-fresh
negatives were green on both). `jit_error_paths_parity` `primitive_and_pushed_array_drop_and_escapes_match_interpreter`.

Still open: prim `for x in r` with a non-prim-typed pattern, push into a prim array, `var r = []` with
an inferred element type (`[any]` slot), `Option`/`Result` of arrays, text arrays.

## Inferred element type `var r = []` (2026-12-05, `work/seed-array-inferred-20261205`)

Finding: no lowering change is needed. HIR types `var r = []` as `[Memo]` once its pushes are checked
(`local.ty` is not ANY), so the typed admission (`push_receivers`, `pushed_leaf_local`, requiring
`push_arg.ty == elem_ty` and every push a struct literal or fresh-struct call) already covers the local
form and the `fn build(): var r = []; r.push(make(i)); r` callee form. A mixed-type push (`Memo` and `i64`) or a
pushed place frees at most the buffer. The three added test groups were green on the base, so they pin the
shape rather than drive a fix (no red phase).

Evidence (shim from above, `native-build`, 100,000 iterations of the callee and local forms, 0 unknown frees,
`MALLOC_CHECK_=3` clean): seed `3c819352b6543cb7` (pre-#14411) 800,133 live; seed `40aafd16edd38ddc` (base
with #14411) 13 live. Negative probe (pushed place, stored-in-global, returned; 20,000 iterations,
`MALLOC_CHECK_=3 MALLOC_PERTURB_=165`): same result, 140,141 live (the stored and returned arrays keep theirs).
`t4.spl` prints `scope=true a=7 n=3`.

Tests: `fresh_array_local_release` 24 -> 27 passing (`inferred_pushed_*`).

Still open: pushing primitives into an inferred array (typed push lanes are not confirmed at lowering).

## Push into a primitive array (2026-12-05, `work/seed-array-primpush-20261205`)

`var r: [i64] = []` (also `[f64]`, `[bool]`) filled by `push` now frees its buffer: the local release
(`compute_struct_return_releases`) and the fresh-return lane (`compute_fresh_array_returns` via
`pushed_leaf_local`) no longer exclude primitive element types. Elements are scalars, so it is buffer-only;
the release goes through the array handle, so a buffer moved by `push` reallocation is the one freed.
Escapes (returned, stored, passed, captured, reassigned, self-read push, alias returned) keep the array.

Evidence (`live.so` shim, `native-build`, 100,000 iterations of a 20-push `[i64]` callee plus a 20-push
`[f64]` local, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`): 600,015 allocs, 14 live, 0 bad frees, output
`s=4000000` correct. Tests: `fresh_array_local_release` +3 (`pp_*`); `returned_struct_*`, `struct_*`,
`closure_call_copy_free`, `generic_struct_specialization`, `jit_struct_array_field_leak` green.

Still open: `Option`/`Result` of arrays, text arrays, primitive push into an inferred `var r = []`.

## Option / Result of a fresh array (2026-12-05, `work/seed-array-optwrap-20261205`)

A function whose every result leaf is `Some([..])` / `nil` (`[S]?` or `Option<[S]>`) or `Ok([..])` /
`Err(..)` (same `Err` rule as the struct lane), with every payload a non-empty array literal of owned
value-struct elements or of primitives (the `compute_fresh_array_returns` literal leaf rule), is now a
fresh wrapped-array callee (`compute_fresh_wrapped_array_returns`, shape from
`MirLowerer::wrapped_release_array`, which also accepts the optional-pointer form of `[S]?`). Its result
is released by the caller when it is a discarded statement call, or a `val r = f(..)` whose every other
mention is `r.is_some()` / `is_none()` / `is_ok()` / `is_err()` (`variant_test_exempt`; even a field
chain is rejected by a mention count). `emit_wrapped_array_release` reads the payload word and
`rt_enum_check_variant(r, Option=1 | Result=0, Some | Ok)` while the box is alive, calls
`rt_enum_release_fresh` (frees the box only, never the payload; refuses interned/unit/scoped boxes), and
only in the `Some` / `Ok` branch runs `emit_fresh_array_release` (element loop when owned, then
`rt_array_free`). A `None` / `Err` payload never reaches `rt_array_len`.

Still open: a bound payload (`if val Some(a) = r`, `match`, `.unwrap()`, `?`) is an escape and leaks;
`Some(local)` / push-built payloads and inner element blocks are not admitted.

Evidence (`live.so` shim, `native-build` with `SIMPLE_NATIVE_BUILD_RUST=1`, 100,000 iterations of an
`Option` struct-array, a `Result<[Memo], text>`, an `Option<[i64]>`, and a discarded call of each,
plus 10 bound-payload calls; `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`; seeds `d43ba1a438f259b6` before =
`617daa441e0`, `32f7425aea22af5d` after):

| probe | output | live before | live after | bad_free |
|---|---|---|---|---|
| Some / Ok path (`n > 0`) | `acc=700000 b=20` both | 2,300,185 | 109 | 0 |
| None / Err path (`n < 0`) | `acc=0 b=0` both | 18 | 18 | 0 |
| early `return` edges + `return r.is_ok()` (mixed Some/None, Ok/Err) | `acc=50618700` both | 500,086 | 24 | 0 |

The 109 live after include the 10 bound-payload calls (`if val Some(a) = r`), which keep theirs.

Allocations also drop (2,300,650 -> 1,800,113, 5 boxes per iteration): consistent with the C runtime's
enum intern table handing back the interned box for a reused payload address (that box is refused by
`rt_enum_release_fresh` and stays live, bounded by the intern table). The JIT lane (Rust runtime, no
interning, so the box itself is freed) is covered by `jit_error_paths_parity`
`wrapped_fresh_array_drop_matches_interpreter` (Some/None, Ok/Err, early returns, bound payloads).

Not covered: `var r = find(n); r = ..` does not compile (W1003, a `[S]?` slot cannot be reassigned).
The struct lane's `wrapped_value_struct` matches the name `Option` only, so `S?` (optional-pointer
form) is probably not released there either; not changed here.

Tests: `wrapped_array_return_free` (new, 5 tests; red on the base: the three positive groups failed,
the two negative groups passed), `returned_struct_free`, `returned_result_free`,
`fresh_array_local_release` (30), `closure_call_copy_free` (6), driver `jit_error_paths_parity` (95).

## Push value escapes (2026-12-05, `work/seed-pushvalue-20261205`)

`r.push(x)` evaluates to `r` (`lowering_expr_method.rs` returns `receiver_reg`). `push_receivers`
exempted every push receiver by pointer wherever the push sat, so a push whose VALUE was returned,
bound, stored, or was the list value (`last_expr_value`) handed the array out while the local release
(`compute_struct_return_releases`) still freed it, and `build_leaky` (`KEEP_ALL.push(r.push(..)); r`)
was listed as a fresh-array callee whose caller freed the stored array. Fix: `push_receivers` only
recognises a push in `discarded_pushes`, an expression statement whose list value nothing reads, by the
same rule as the discarded fresh calls (`collect_discarded_calls`: a later `Expr`/`Return` in the list
ends the value; a trailing `Let`, a loop or an `if` statement passes it on; a void function's end is
dead). Any other push is an escaping bare mention, so the array is kept.

A first, purely syntactic rule ("not the last statement of a value list") was wrong: native-build
accepts `fn f() -> [i64]: r.push(n); val k = 1` and a `-> [i64]` body ending in a `while` whose body
ends in a push (the interpreter rejects both with "missing return"), and returns the push value, so
the syntactic rule still freed it (rows `trailing let` / `loop tail` below, column "syntactic").

MIR (`fresh_array_local_release`, `(rt_array_free, element loops)`): before, `pv_returned` (2,0),
`pv_tail`/`pv_bound`/`pv_stored`/`pv_if_tail`/`pv_if_bound`/`pv_match_tail` (1,0),
`pv_struct_stored`/`pv_inf_stored`/`pv_inf_bound` (1,1), `pv_inf_returned` (2,2), and callers
`drop_build_leaky`/`drop_build_leaky_inf` (1,1), `drop_pp_build_leaky` (1,0); after, all (0,0), as are
`pv_trailing_let`, `pv_loop_tail`, `pv_struct_trailing_let` and `pv_lit_tail` (`var r: [i64] = [n]`
with a tail push; the `array_move.rs` scalar lane never released it). Positive pins (push ending a
`while`/`for` body or a non-tail `if` branch, followed by another expression) are (1,1)/(1,0) before
and after.

Native probe (`native-build`, one shape per binary, 200-iteration allocation churn after the call,
`MALLOC_CHECK_=3 MALLOC_PERTURB_=165`, `live.so` shim, 0 bad frees in every run; seeds
`2607ec21519a4e45` before, `8402496a37982854` syntactic rule, `efb24de4b04cd5ce` final):

| shape | interpreter | before | syntactic | final |
|---|---|---|---|---|
| `return r.push(n + 1)` | `2:10:11` | `4291940112436444850:0:0` | `2:10:11` | `2:10:11` |
| tail `r.push(n + 1)` | `2:20:21` | `-1012856067905324526:0:0` | `2:20:21` | `2:20:21` |
| `val q = r.push(n); q` | `1:30` | `-3703631112015639932:0` | `1:30` | `1:30` |
| tail `if`/`else` push | `1:60` | `-7924938000256683717:0` | `1:60` | `1:60` |
| `KEEP_INTS.push(r.push(n))` | `1:1:40` | `1:5334585166316885946:0` | `1:1:40` | `1:1:40` |
| `KEEP_ALL.push(r.push(make(n)))` | `1:50` | `7909597379118799220:1179407409` | `1:50` | `1:50` |
| `drop_build_leaky` (fresh callee) | `1:70` | SIGSEGV | `1:70` | `1:70` |
| trailing let (`1:10` expected) | rejected | `-7401676769392051815:0` | `212265800982409314:0` | `1:10` |
| loop tail (`3:1:3` expected) | rejected | `8470393485693850993:0:0` | `-6046974357387810107:0:0` | `3:1:3` |
| `[n]` literal + tail push | `2:5:6` | `2:5:6` | `2:5:6` | `2:5:6` |

Positive regression probe (100,000 iterations of a push-built `[Memo]` callee and a local `[i64]` with a
non-tail `if` push): `s=5000449999` on interpreter, before and final; 12 -> 11 live.

Still open: a void function whose last statement pushes into its local keeps the array (MIR (0,0) on the
final seed although the value is dead) -- a leak, not a use-after-free; not investigated.

Fixed (2026-12-05, `work/seed-deadpush-leak-20261205`; known leak from the review of #14496): a dead
push whose list value was ended only by a tail `if`/`else` or tail `match`, or a chained push
statement, kept the array (0.67 KB per call). `collect_discarded_calls` now also counts a later `if`
WITH an `else` as ending the value (`if_ends_value`) when every arm's LAST statement is a `return`, a
nested `if` that ends the value, or an expression that is not a `Call`, `MethodCall` or
`BuiltinCall` (the diverging match-exhausted `rt_panic` excepted). Calls and method calls are refused because a discarded fresh call and a dead-append `push`/`append`
lower to no value, and when both arms leave no value lowering restores the value before the `if`
(`lowering_stmt.rs`, `If` arm). A one-armed `if`, an arm ending in a `Let`/loop, or any arm that may
lower to none keeps the push value alive. A statement `match` lowers to an `if`/`else` chain (wildcard
body = final `else`; a non-exhaustive chain ends in the diverging `rt_panic` expression), so it is
covered by the same rule. `push_receivers` accepts a discarded chain `l.push(a).push(b)` whose
innermost receiver is `l` (every pushed argument checked for ownership and for not mentioning `l`).
The rule is shared by every `collect_discarded_calls` user (fresh struct/array/wrapped/object calls,
closure snapshots), which only gains discards that the same lowering fact proves dead.

MIR (`(rt_array_free, element loops)`), pins in `dead_push_before_tail_if_match_or_chain_is_freed`:
`lk_tail_if`/`lk_loop_tail_if` (0,0) -> (1,1), `lk_tail_match`/`rv_chain`/`lk_nested_tail_if`
(0,0) -> (1,0), `lk_tail_if_return` (0,0) -> (2,2) (freed before the `return` and at the fall-through
end). Kept at (0,0), `push_value_surviving_a_tail_if_or_chain_keeps_the_array`: `ng_one_armed`,
`ng_arm_let`, `ng_arm_dead_push`, `ng_arm_fresh_call`, `ng_arm_returns_r`, `ng_match_arm_push`,
`ng_nested_one_armed`, `ng_chain_returned`, `ng_chain_tail`, `ng_arm_dead_append`. Other consumers,
`discarded_call_before_tail_if_follows_the_same_rule` (`(array_free, loops, rt_free)`):
`dc_struct_tail_if` (`make(n); val k = 1; if n > 0: k else: 0`) (0,0,0) -> (0,0,1), `dc_array_tail_if`
(`lit2(n)` instead) (0,0,0) -> (1,1,1); one-armed variants `ng_dc_struct_one_armed` /
`ng_dc_array_one_armed` stay (0,0,0); `bl_if_return` (`r.push(..); if c: return r else: r`) is still
not a fresh callee, so `drop_bl_if_return` frees nothing (0,0,0) before and after.

Native probe (`SIMPLE_NATIVE_BUILD_RUST=1 native-build`, `MALLOC_CHECK_=3 MALLOC_PERTURB_=165`, 200
calls with allocation churn for the freed shapes, 200-iteration churn before reading the returned
array for the kept ones; seeds `50707ffd186081a7` before, `9a513849ec41538b` after; rc 0 and no
malloc abort in every run; before and after outputs identical):

| shape | interpreter | native (before = after) |
|---|---|---|
| tail `if` | `171` | `171` |
| loop + tail `if` | `113` | `113` |
| tail `match` | `765` | `765` |
| chain `r.push(n).push(n + 1)` then `r.len() + r[1]` | index error (copy semantics, below) | `1194` (hand: `1194`) |
| tail `if` with `return` arm | `765` | `765` |
| nested tail `if` | `454` | `454` |
| one-armed `if`, push value returned | rejected (nil return) | `1:40` |
| arm ending in `val` | rejected (nil return) | `1:41` |
| arms push into another local | `1:1` | `1:1` |
| arms are fresh calls | `2:0` | `2:0` |
| arm `return r` | `1:46` | `1:46` |
| `match` arms `r.push(..)` | `2:47` | `2:47` |
| nested one-armed `if` | rejected (nil return) | `1:48` |
| `return r.push(..).push(..)` | `2:49` | `2:49` |
| tail `r.push(..).push(..)` | `2:50` | `2:50` |
| discarded `make(n)` then tail `if` | `171` | `171` |
| discarded `lit2(n)` then tail `if` | `171` | `171` |
| caller of `bl_if_return` | `794` | `794` |
| `make(n + 50)` then one-armed `if` | rejected (nil return) | `50` |
| `lit2(n + 51)` then one-armed `if` | rejected (nil return) | `2:51` |
| push, arms `d.push(..)`, trailing `val` | rejected (missing return) | `1:1` (returns `d`) |

maxrss, 300,000 calls with n=8 (Fable's `lk_loop_tail_if` probe): before 202,292 / 201,848 KB, after
1,096 / 1,092 KB, the same as the body ending in a plain `k` (1,088-1,304 KB); wall 0.50-0.57 s ->
0.21 s (final seed: 1,296 KB, 0.20 s).

Still open: an arm whose tail is a call or method call (`if c: r.len() else: 0`, `if c: g(k) else: 0`)
still keeps the array -- refused because such an expression statement may lower to no value. No probe
yet reaches the "both arms leave none, restore the saved value" path natively: the dead-append arms
in `ng_arm_dead_push` / `ng_arm_dead_append` return `d` (the arm value is read, so `d` is not a
dead-append local); the refusal is kept on the lowering code alone.

Separate divergence, not fixed here: three probes (capturing lambda, `r.push(a).push(b)` chain,
`self.items.push`) show the JIT/native push value aliasing `r` while the interpreter copies it
(lambda native `1:1` / interpreter `0:1`, chain `2:2:5` / `1:2:5`, self field `9` / `8`).

Fixed (2026-12-05, review of #14525, `work/seed-deadpush-leak-20261205`): under the FAM push ABI
(`array_push_returns_header = true`; baremetal aarch64 / arm / x86-32) a discarded chain
`r.push(a).push(b)` was freed through a stale header. Only the inner push result is stored back into
`r`: `store_array_push_receiver_back` (`lowering_core.rs`) handles `Local`/`Global`/`FieldAccess`
receivers and is a no-op for the outer push's `MethodCall` receiver, so when the outer push grows,
`r` names the block realloc freed and the new `rt_array_free` freed it (MIR: `v14 = rt_array_push(v7,
..)` never stored; `rt_array_free(load local 1)`). `push_receivers` now takes `push_chains =
!array_push_returns_header` (threaded through `compute_fresh_array_returns`, `pushed_leaf_local`,
`compute_struct_return_releases`): on the FAM ABI a chain stays an escaping mention and the array is
kept (a leak, not a free); single pushes and the hosted ABI are unchanged. Pin:
`push_chain_is_kept_under_fam_push_abi` (`lower_to_mir_with_global_trait_impls`, `rv_chain` FAM 1 -> 0
`rt_array_free`, hosted 1, `lk_tail_match` FAM 1).

Still open (leak only, the array is kept): a chain into a `[u8]` array, and a mixed chain whose pushed
values mix places and fresh structs (per the #14525 review; not re-measured here).

Open bug (predates #14525): under the FAM push ABI a read of `r` after a chain (`r.push(a).push(b);
r.len()`) reads the stale inner header, because `store_array_push_receiver_back` does not walk a push
chain to its innermost `Local`/`Global`/`FieldAccess` receiver. Fix: walk the chain and store the
outer push result there; pin with a FAM-ABI MIR test in `mir/lower/tests/array_push_header_abi.rs`.

## Twin: fresh `Option<[S]>` / `Result<[S], E>` (2026-12-05, `work/twin-optwrap2-20261205`, rebased on release/1.0.0)

Pure-Simple twin of the seed's wrapped-array release
(`work/seed-array-optwrap-20261205`: `compute_fresh_wrapped_array_returns`,
`wrapped_array_locals`, `discarded_wrapped_array_calls`,
`emit_wrapped_array_release`), in
`src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`:

- `compute_fresh_wrapped_array_returns_v1`: every return leaf is `Some(x)` /
  `None` (or nil) or `Ok(x)` / `Err(..)`, at least one payload leaf, each `x` a
  non-empty array literal whose elements are struct literals of the element
  type or fresh-struct calls.
- `scan_wrapped_array_let_v1`: `val r = f(..)` where every other mention of
  `r` is the bare receiver of `is_some` / `is_none` / `is_ok` / `is_err`
  (`total == 1 + later == 1 + tests`, escape scan with field chains counted, so
  `.ok` / `.err` / `unwrap` / `if val Some(a) = r` / `match` / `?` keep it).
  Registered only when the binding holds the plain call result.
- Discarded calls (statement and loop-body value) are released too.
- Emission reuses `emit_wrapped_release_v1` (`array_payload`): payload word and
  `rt_enum_check_variant(.., 0)` read before `rt_enum_release_fresh`; the
  element loop + `rt_array_free` (`emit_fresh_array_release_v1`) runs only in
  the Some/Ok branch. Also released on `break` / `continue`.

Spec: `test/01_unit/compiler/50.mir/returned_wrapped_array_free_spec.spl`
(red: the 4 positive examples failed at `[0, 0, 0]`, 5 negatives passed; green 11/11 with the `break` and `[S]?`/nil examples added, on the seed runner).

Narrower than the seed (gaps): primitive-element payloads (no twin primitive
fresh-array lane yet), parameter / place elements, and callees with only
None/Err leaves are not admitted.

User top-level `fn is_some` / `is_none` / `is_ok` / `is_err` (seed UAF, PR #14501): not reachable in
the twin. Measured at MIR (spec fixtures with user fns that retain their argument): on `[S]?` and on
a named `Option<[S]>`, `r.is_some()` / `r.is_none()` lower to `rt_is_some` / `rt_is_none`; on a
`Result`, `r.is_ok()` / `r.is_err()` lower to `rt_enum_discriminant`; the user fn is never called.
`is_ok` / `is_err` on a `[S]?` lower to `rt_panic` (no user call either), but the exemption is now
keyed to the wrapper (`rsf_variant_test_count_v1(.., enum_name)`: Option -> is_some/is_none,
Result -> is_ok/is_err), so those reads stay escapes and keep the payload. Spec now 15 examples.

- **See also (2026-12-23):** the rc.78 pure-Simple native lane still frees no dropped array at all: bug `native_dropped_array_never_freed_rc78_2026-12-23`.
