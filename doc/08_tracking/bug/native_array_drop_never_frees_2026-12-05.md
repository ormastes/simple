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

- An array built by `push` / index set (`var r = [x]; r.push(x); r`), returned
  from a field, or returned through a local is not fresh; its elements may
  alias. Needs a proof that every construction path copies.
- `Option`/`Result` wrapping a fresh array; arrays of text or floats.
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
  `test/01_unit/compiler/50.mir/array_literal_release_spec.spl`. The twin does not yet cover the
  `break` / `continue` and `for` edges or inner element blocks (#14325 seed only).
