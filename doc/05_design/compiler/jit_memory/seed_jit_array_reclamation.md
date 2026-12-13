# Seed JIT array reclamation — design options

- **Date:** 2026-11-14
- **Status:** proposal, awaiting owner decisions (section 6). Slice S1 is implemented on branch `work/jit-array-free-s1-20261114` (2026-11-14) with float and u64 element arrays excluded (boxed elements); landing is gated on the unified plan's S1 conditions, see its "Verdict on slice S1" status line.
- **Scope:** the Rust seed's cranelift JIT lane (`src/compiler_rust/`). Other lanes are covered only as constraints.
- **Bug:** `doc/08_tracking/bug/core_interp_per_iteration_array_leak_2026-11-14.md` ("Remaining", item 1).
- **Earlier records:** `seed_jit_array_copy_never_freed_2026-10-19.md`,
  `seed_jit_field_store_array_copy_never_freed_2026-11-04.md`,
  `native_build_worker_interpreter_heap_grows_unbounded_2026-08-17.md`,
  `native_array_copy_leaks_2026-10-20.md` (all under `doc/08_tracking/bug/`).

Paths below are relative to the repo root; `rs/` abbreviates `src/compiler_rust/`.

> **Status 2026-11-14: staging superseded.** The plan of record is
> `doc/03_plan/compiler/memory_model/unified_memory_model_plan.md`; its evidence is
> `doc/01_research/compiler/memory_model/engine_memory_model_study_2026-11-14.md`.
> What changes for this document:
>
> - The measurements (section 2) and the Option A proof (section 4) stand.
> - Slice S1 is the first slice of the plan's stage M2. Verdict: land with the
>   conditions in the plan's section 7.
> - S2 and S3 stay in M2. S4 is replaced by the rule "return transfers ownership"; S5
>   moves to M3.
> - The alias divergence (section 2.5) is no longer only a constraint: it is the same
>   defect as the missing release and is fixed in M3. A fifteenth form was measured,
>   dict `var d2 = d1`.
> - Decisions D1-D7 below are restated, with five more (OD2, OD6, OD7, OD8, OD11), in section 6.1.

## 1. Summary

The compiler synthesises a free at exactly one lowering site, and only for arrays. The
only other frees are explicit `rt_array_free` extern calls written in Simple source. Every
other array, string, dict, tuple, closure, enum and struct block lives until process exit.

The obstacle to fixing it is not the missing `free` call. It is that the JIT **aliases
arrays at fourteen measured sites where the interpreter copies** (section 2.5), and no
heap object carries a reference count. A release is therefore safe only where the compiler
can prove the buffer has one holder.

Recommendation (section 5): extend the existing compile-time proof in
`rs/compiler/src/mir/lower/array_move.rs` to release proven-unique array locals at block
end, staged; keep explicit regions for coarse boundaries; do not add refcounting or a
collector to the seed.

## 2. Measured current state

### 2.1 Binary and method

- Seed built at `76f3263aa71` (`origin/release/1.0.0`, merge of PR #9068):
  `cargo build --release --bin simple`, sha256
  `76a5348ac554642975af981d49fe29d81316c129b5d31bbadfded6cc49368aa9`.
- Host: DGX Spark aarch64. Runs were serial, each under
  `systemd-run --user --scope -q -p MemoryMax=16G timeout 900`.
- JIT lane: `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT_ALL=1 simple run <probe>`.
  Interpreter lane: `SIMPLE_EXECUTION_MODE=interpret`.
- The counter probe was also run on the seed PR #9068 used for its evidence
  (sha256 `a6456302e14307e0…`); every counter row was identical.
- The run prints `[engine-demotion] reason=hybrid-interp-splice detail=rt_heap_live_count_by_kind`.
  That splices only the counter extern calls through the interpreter bridge; the module
  stays JIT'd (`rs/driver/src/exec_core.rs:1409-1424`).
- Probe sources are in the appendix. A probe file needs a `main` function; without one
  the run falls back to the interpreter (`jit-bail:no-main-fn`).

### 2.2 Where objects are allocated and freed

| Fact | Citation |
|---|---|
| Heap header is `object_type: u8, gc_flags: u8, reserved: u16, size: u32`. No refcount. | `rs/runtime/src/value/heap.rs:57-66` |
| An array is a header plus a separately allocated element buffer. `rt_array_new` uses `std::alloc`, registers the pointer, and adds it to an open transient scope if there is one. | `rs/runtime/src/value/collections.rs:907-915`, `:1391-1418`, `:224-249` |
| `rt_array_free` is shallow: frees the buffer, unregisters, frees the header. | `collections.rs:3814-3830` |
| `rt_array_free_deep` frees a graph of arrays and unshared strings, and refuses on any alias, cycle or other element kind. | `collections.rs:3917-4005`, `:3851-3878` |
| Counters are always on. `total_allocs` / `total_frees` / `kind_live_count` move only in `register_heap_ptr` / `unregister_heap_ptr*`. | `heap.rs:346-377`, `:428-454`, `:539`, `:565`, `:599` |
| Every validated accessor checks the registry, so a stale handle yields the accessor's default, not a crash, until the address is reused. | `heap.rs:812-828` |
| The only `rt_array_free` that lowering synthesises: `local.field = v` where the field is an array and `array_move.rs` proved the struct local is the only holder. | `rs/compiler/src/mir/lower/lowering_stmt.rs:708-765` |
| `MirInst::Drop` is emitted only before `Return`, for every non-parameter local. The cranelift arm is a no-op. | `lowering_stmt.rs:1331`, `:2685-2731`; `rs/compiler/src/codegen/instr/mod.rs:1494-1529` |
| `MirInst::EndScope` is a no-op. Its emitter helper `emit_end_scope` (`lowering_stmt.rs:2737`) is called only from a test. | `rs/compiler/src/mir/lower/tests/branch_coverage/misc_coverage.rs:619`; `rs/compiler/src/codegen/cranelift_emitter.rs:697` |
| Simple source can call `rt_array_free` directly as an extern; 14 `.spl` files under `src/compiler`, `src/lib`, `src/app` mention it. | e.g. `src/compiler/10.frontend/core/lexer.spl:39-44`, `src/compiler/10.frontend/core/types.spl:1737-1753` |
| `rt_string_free`, `rt_dict_free`, `rt_tuple_free`, `rt_object_free`, `rt_closure_free` exist. None is emitted by lowering or codegen. No enum free exists. | `collections.rs:4036`, `:4123`; `rs/runtime/src/value/dict.rs:198`; `rs/runtime/src/value/objects.rs:159`, `:234` |
| `rt_object_free` and `rt_closure_free` deallocate without `unregister_heap_ptr`. They would leave the registry and counters stale if used. | `objects.rs:157-169`, `:232-244` |
| Struct literals are raw `rt_alloc` blocks. They are not registered heap objects, so the counters do not see them. | `rs/compiler/src/codegen/instr/closures_structs.rs:571-573` |
| A side-table refcount (`rt_rc_share/retain/release`) exists. No MIR lowering emits it. | `rs/runtime/src/value/rc_graph.rs:34`, `:151-235` |
| Regions exist: `rt_transient_array_scope_begin/_end`, `rt_transient_heap_promote/_adopt`, `rt_session_heap_begin/_end`. Rust lowering never emits them; Simple sources call them explicitly. | `collections.rs:3058`, `:3292`, `:3487`, `:3575-3670`; e.g. `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` |

Array copies. `rt_array_copy` is emitted for a `Let` whose initializer is a place
(`lowering_stmt.rs:406-430`), for a field store from a place (`:685-703`), and for
`.copy()` / `.clone()`. It is not emitted for plain `Assign`, argument passing, return,
struct-literal arguments, closure capture, global write, or pushing into another array.
`array_move.rs` turns some `Let` and field-store copies into moves
(`array_move.rs:1-30`, `:38-50`).

### 2.3 Per-operation counts

Counter deltas over 1,000 iterations of the loop body, JIT lane. One string per row is
the report line itself and has been subtracted, as have arrays built once outside the
loop (1 to 3 per row). "aux" is element-buffer bytes. Raw output is reproduced by the
appendix probe.

| Loop body | arrays | other kind | frees | aux bytes |
|---|---|---|---|---|
| `acc = acc + i` (control) | 0 | 0 | 0 | 0 |
| `val a = [i, i+1, i+2]` | 1000 | – | 0 | 32,000 |
| `xs = []` (overwrite) | 1000 | – | 0 | 128,000 |
| `xs.push(i)` (one array grown) | 0 | – | 0 | 8,192 total |
| `xs[1] = i` | 0 | – | 0 | 0 |
| `val c = src` (read only) | 1000 | – | 0 | 32,000 |
| `var c = src; c[0] = i` | 1000 | – | 0 | 32,000 |
| `take_len(src)` (argument) | 0 | – | 0 | 0 |
| `val a = make_arr(i)` (returned literal) | 1000 | – | 0 | 32,000 |
| `val row = rows[1]` (local `[[i64]]`) | 1000 | – | 0 | 32,000 |
| `rows[1][0]` (direct read) | 0 | – | 0 | 0 |
| `val a = g_arr` (global) | 1000 | – | 0 | 32,000 |
| `g_arr[1] = i` | 0 | – | 0 | 0 |
| `val row = g_rows[1]` | 1000 | – | 0 | 32,000 |
| `val xs = h.xs` | 1000 | – | 0 | 32,000 |
| `var xs = h.xs; xs.push(i); h.xs = xs` | 0 | – | 1000 | 16,000 total |
| `h.xs = [i]` | 0 | – | 1000 | 0 |
| `val h = Holder(xs: [i], n: i)` | 1000 | obj 0 | 0 | 32,000 |
| `val p = Plain(a: i, b: i)` | 0 | obj 0 | 0 | 0 |
| `val s = "a" + "b"` | 0 | str 1000 | 0 | 0 |
| `val s = "v={i}"` | 0 | str 1991 | 0 | 0 |
| `val d = {"k": i}` | 0 | dict 1000 | 0 | 192,000 |
| `val t = (i, i+1)` | 0 | tuple 1000 | 0 | 0 |
| `val f = \x: x + 1` | 0 | closure 1000 | 0 | 0 |
| `val f = \x: x + src[0]` | 0 | closure 1000 | 0 | 0 |
| `val c = a + b` (array concat) | 1000 | – | 0 | 32,000 |
| `for i in 0..N` | 0 | 0 | 0 | 0 |
| `for x in src` | 0 | 0 | 0 | 0 |

The "arrays" column is the live delta. The two rows with 1,000 frees each allocated
1,000 arrays and freed them.

Whole probe: `allocs=20985 frees=2000`. Both free rows are the single emission site of
section 2.2. On the interpreter lane every row reads zero, because interpreter values are
not runtime heap objects; that control is vacuous for counters, so RSS is used instead.

Peak RSS for 2,000,000 iterations (`/usr/bin/time`, kB). The JIT empty loop is 26,860 kB.

| Loop body | JIT RSS | growth per iteration | Interpreter RSS |
|---|---|---|---|
| `val a = [i, i+1, i+2]` | 190,880 | 84 B | 22,712 |
| `val h = Holder(xs: [i], n: i)` | 253,532 | 116 B | 28,540 |
| `val p = Plain(a: i, b: i)` (struct) | 89,452 | 32 B | not run |
| `val p = Pt(a: i, b: i)` (class) | 95,176 | 35 B | not run |
| `val s = Sh.Circle(i)` (enum) | 122,792 | 49 B | not run |
| `val s = "v={i}"` | 379,664 | 181 B | not run |
| `val t = (i, i+1)` | 163,456 | 70 B | not run |
| `val f = \x: x + 1` | 135,504 | 56 B | not run |
| `val d = {"k": i}` | 705,680 | 348 B | not run |

Findings:

1. **Every heap kind leaks, not only arrays.** Strings, dicts, tuples, closures and enums
   have the same "allocated per evaluation, never freed" behaviour.
2. **Structs and classes leak outside the counters.** `Plain` shows `allocs=0` and
   grows 32 B per iteration. Any acceptance test built only on `rt_heap_*` counters is
   blind to them. RSS must be part of acceptance.
3. **Reads allocate.** `val c = src`, `val row = rows[i]` and `val xs = h.xs` each mint an
   array even when the binding is only read.
4. **The interpreter lane does not grow** on the two programs measured there (arrays are
   `Arc<ArrayData>`, freed by Rust `Drop`; `rs/compiler/src/value.rs:3098`). The other
   kinds were not run on the interpreter.

### 2.4 The 18 frees

Re-run of the bug's repro (two `core_interpret` calls of a 10,000-iteration `for`) on the
HEAD seed:

| Point | allocs | frees | live arrays |
|---|---|---|---|
| start | 727 | 0 | 409 |
| after call 1 | 70,708 | 9 | 50,201 |
| after call 2 | 140,440 | 18 | 99,992 |

So the 18 frees are **9 per `core_interpret` call, independent of iteration count**. They
are one-off frees in per-call setup, not loop reclamation. **Their source was not
attributed.** There are two candidates: the lowering site `lowering_stmt.rs:762`, and
explicit `rt_array_free` extern calls in the core front end that `core_interpret` runs
(`lexer.spl:39-44`, `types.spl:1737-1753`). `total_frees` also counts any kind of object,
not only arrays.
Alloc totals are lower than the bug's 700,504 because PR #9068 removed allocation sites;
about 5 arrays per iteration remain.

### 2.5 Aliasing: the JIT does not match the interpreter today

Each row mutates one name and reads the other. "copy" means the other name is unchanged.

| # | Case | Interpreter | JIT |
|---|---|---|---|
| A1 | `var b = a; b[0] = 9` | copy | copy |
| A2 | `var b = a; b.push(9)` | copy | copy |
| A3 | callee does `x[0] = 9` on its parameter | caller sees 9 | caller sees 9 |
| A4 | callee does `x.push(9)` on its parameter | caller sees it | caller sees it |
| A5 | `var b = ident(a); b[0] = 9` | copy | **alias** |
| A6 | `h = Holder(xs: a, ..); a[0] = 9` | copy | **alias** |
| A7 | closure captures `a`; `a[0] = 9`; call | copy | The seed JIT and hosted native lowering snapshot the captured value before a parent write. A closure that only reads the built-in `a.len()` captures the scalar length when it escapes or can observe a parent write. A closure that mutates its capture gets a per-call copy. Fallthrough and early exits release proven-private copies. Sandbox, WASM and freestanding runtimes retain their existing lowering. Todo 1139 tracks escaping ownership cases. |
| A8 | `g_slot = a; a[0] = 9` | copy | **alias** |
| A9 | `rows.push(a); a[0] = 9` | copy | **alias** |
| A10 | `b = a` (plain assign); `b[0] = 9` | copy | **alias** |
| A11 | `var r = rows[0]; r[0] = 9` | copy | copy |
| A12 | `var x = h.xs; x[0] = 9` | copy | copy |
| A13 | `t = (a, 1); a[0] = 9` | copy | **alias** |
| A14 | `val o = [a]; a[0] = 9` (array literal element) | copy | **alias** |
| A15 | `d = {"k": a}; a[0] = 9` | copy | **alias** |
| A16 | `for r in rows: r[0] = 9` | copy | **alias** |
| A17 | `var b = if c: a else: a2; b[0] = 9` | copy | **alias** |
| A18 | `rows[0] = a; a[0] = 9` | copy | **alias** |
| A19 | `mut_index(rows[0])` (element as argument) | copy | **alias** |
| A20 | `o = Some(a); a[0] = 9` | copy | **alias** |

Rows A14-A20 were found by the independent reviewer and re-run here on the same seed. In
A18 the interpreter prints the value `a` had when it was stored. Slices and
tuple destructuring copy in both lanes. The matrix is a sample, not a complete list.

Consequences for any reclamation design:

- A5-A10 and A13-A20 are the **escape list**. After any of them the array has a second
  holder that the runtime cannot see. Freeing through either name is a use-after-free.
  Because the list is open-ended, a proof must allowlist the safe uses, never enumerate
  the unsafe ones.
- Parameters are shared with the caller in both lanes (A3, A4). A callee must never free
  a parameter. A19 shows the interpreter copies an element passed as an argument, so the
  two lanes agree on parameters only for whole locals.
- A5 means a call result is not known to be a fresh buffer.
- Closing the divergence by copying at those sites would add leaks until a release
  mechanism exists. `array_move.rs:71-77` records that this was tried and measured
  (280 MB to 2.0 GB on a 128 KiB zstd decode).

## 3. Constraints

1. **Value semantics.** "Arrays and text copy on assignment in every engine"
   (`doc/07_guide/language/value_semantics_by_engine.md:90`). Section 2.5 shows the JIT
   meets this only for `Let` from a place and field/row extraction. A reclamation change
   must not make any section 2.5 row worse, and must not turn an alias into a dangling
   handle.
2. **Interpreter contract.** The seed interpreter implements arrays as copy-on-write
   `Arc`; a real user alias still copies
   (`doc/08_tracking/bug/seed_interp_global_array_index_store_cow_quadratic_2026-11-13.md:53`, `:69-70`).
3. **Memory model documents disagree.** `doc/05_design/language/misc/memory.md:10-11`
   makes the GC domain the default (`T` is a GC reference, `:19`; `--gc=on` default,
   `:55`) and makes `&T` the meaning of plain `T` only in no-GC mode (`:27-29`).
   The no-GC plan removes tracing GC from no-GC mode and forbids implicit shared RC for
   ordinary unique values
   (`doc/03_plan/language/memory_safety/nogc_ownership_recovery_plan_2026-10-19.md:55-56`),
   and asks for cleanup generated from live-on-exit facts (`:217`). This design follows
   the no-GC plan. See owner decision D1.
4. **Drop is unimplemented everywhere.** The plan lists the JIT among the lanes that
   need parity (`:790`); its progress file records "backend Drop paths are no-ops"
   (`nogc_pointer_borrow_hardening_progress_2026-10-20.md:413-414`). The self-hosted
   backends also no-op `Drop`
   (`src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl:1521`,
   `src/compiler/70.backend/backend/native/isel_x86_64.spl:498`), and the native lane
   leaks array copies too (`doc/08_tracking/bug/native_array_copy_leaks_2026-10-20.md:13-18`).
5. **Self-hosted parity of the move pass.** `array_move.rs` has a pure-Simple port
   (`src/compiler/50.mir/array_move/mir_array_move.spl`, commit `5760e201922`). A
   seed-only extension widens the gap.
6. **The seed is bootstrap-only by policy** (`CLAUDE.md:61`) but is what `bin/simple`
   resolves to today (`.claude/rules/commands.md:110`). It runs the spec suite and the
   bootstrap, where the measured peaks were 15.2 GB before and 4.8 GB after PR #9068
   (bug doc, evidence table). Cost matters, and so does not regressing bootstrap.
7. **Prior rejections stand unless something changed.** Refcounting was rejected because
   "one missed site is a use-after-free"
   (`seed_jit_array_copy_never_freed_2026-10-19.md:131-136`). A transient scope per JIT
   frame was rejected as unsound without escape analysis
   (`native_build_worker_interpreter_heap_grows_unbounded_2026-08-17.md:329-342`).
8. **No widening of nil.** A stale handle currently reads as the accessor default
   (section 2.2). On those validated paths a wrong release would surface as a silent nil
   or zero, not a crash. Generic index reads and writes are validated runtime calls
   (`rt_index_get` / `rt_index_set`, `rs/compiler/src/codegen/instr/collections.rs:345-386`).
   Typed `u8` / `u32` index fast paths (`lowering_stmt.rs:772` onward) and inline byte
   accessors (`exec_core.rs:1397-1400`) were not audited; a stale handle there may be a
   raw read of freed memory.
   Verification must make both loud (section 4, "Verification common to all").

## 4. Options

### Option A — proven-unique release at block end (extend `array_move.rs`)

**Mechanism.** Add a dedicated release proof to `array_move.rs`, modelled on the existing
field-release proof (`Analysis::release_bad`, `array_move.rs:131-140`, and
`release_write_ok`, `:322-338`), and export a new result set `block_release_locals`.
Statement-list lowering emits `rt_array_free(local)` when the declaring block ends.

The existing `owned` predicate (`:349-355`) is **not** sufficient and must not be reused
as is. It is a move-source predicate, and it stays true for three uses that leave a second
holder:

- the function's tail expression, scanned as `Ctx::Return` (`:174-178`); only `Bare` and
  `Stmt` disqualify (`:498`);
- a `var` handed over into a struct literal, scanned as `Ctx::StructArg` (`:537-545`);
- a local that is itself the source of a move (`let_locals` holds move destinations,
  `:40`; the sources and the `handed_over` set, `:130`, are internal and not exported).

The release proof therefore uses an allowlist. A local qualifies only if every mention
is one of: index read yielding a scalar, index store of a scalar, a receiver of a method
in `NON_ESCAPING_ARRAY_METHODS` (`:87-90`), or the initializer of a copied place `Let`
that is not turned into a move. Every other context disqualifies, including `Return`,
`StructArg`, any call argument, and being a move or hand-over source.

**Files.** `rs/compiler/src/mir/lower/array_move.rs`, `lowering_stmt.rs` (block exit),
`rs/compiler/src/mir/lower/tests/array_move_tests.rs`, and later
`src/compiler/50.mir/array_move/mir_array_move.spl` for parity. No runtime change for
arrays, apart from the quarantine mode.

**Correctness risks and how the proof handles them.**

| Risk | Handling |
|---|---|
| Any alias form of section 2.5, measured or not | Not on the allowlist, so it disqualifies. Negative specs pin every measured row. |
| Tail expression or `return a` | `Ctx::Return` disqualifies in the release proof (it does not in `owned`). |
| Struct-literal hand-over, move source | Disqualify; requires exporting the move-source and final `handed_over` sets. |
| Closure capture | Already disqualifies (`array_move.rs:551-556`). |
| Parameters | Never released (`:349-351`). |
| `var` reassigned (`a = other` aliases, row A10) | Stage S1 requires exactly one write, the `Let` (`let_counts == 1`, as at `:613`). |
| Call results | Not fresh (A5); excluded until stage S4's summary. |
| Elements that are heap values | Stage S1 takes element types `i64`-like, float and bool only. `is_primitive` (`:231-250`) also admits `STRING`; a shallow free of `[text]` would leak the strings, so text is left to S2. |
| Projection of a nested array escaping | `Index` scans its receiver as a projection base (`:511-513`), so `g = rows[0]` leaves `rows` owned. A deep free of `rows` would then free a row that a global, a callee or an unregistered struct block still holds, and `rt_array_free_deep` cannot see those holders. S2 must disqualify any non-scalar projection outside a copied `Let`. |
| Early exit (`break`, `continue`, `return`, `?`) | S1 skips any block that contains one after the declaration. S2 emits the release on each exit edge. |
| Loop-body slot reuse | The single `Let` re-initialises the slot before any use in the next iteration, so one release per allocation. |
| `defer`, generators, actors, `await` | Already poison the function (`:491`, `:558-567`). |
| Runtime retains the handle | Only allowlisted builtin methods may read the local. |
| Free inside an open transient scope (read from code, not reproduced) | `rt_array_new` records the handle in the open scope (`collections.rs:240-247`); `rt_array_free` does not remove that entry (`:3814-3830`). If the address is reused by an allocation the scope does not track (made while paused, or adopted by a session heap), scope end would free a live object. This already applies to the existing free site. The S1 change must make `rt_array_free` untrack the handle from the open scope and session, with a spec: free inside a scope, allocate under pause, end the scope, read the survivor. |
| Module-level bindings | Verified 2026-12-02 (todo 611): the synthesized module-init functions (`module_pass.rs`, `__module_init_*_dynamic` / `__dyninit_part_*`) hold only `Assign { Global }` statements, so a module-level binding is never a `Let` local there. Their `Let`s come from expressions inside a global's initializer (an `if`/block with a loop). Class/struct locals there now get the ordinary object proof (a store into a global is an escape); array and string locals keep the module-init exclusion. |
| Scalar tail expression (`a[0]` as the block or function value) | The release is emitted after the tail value is computed and, at function level, before the `Return` terminator. |

`emit_function_drops` is not a usable shortcut. It reloads every non-parameter slot once
before `Return`, so it would free only the last value of a loop-body local, and would
free moved, aliased and never-initialised slots.

**Staging and expected effect.** Rows of section 2.3 that become flat:

- S1: `val a = [..]`, `val c = src`, `var c = src; c[0] = i`, `val row = rows[1]`,
  `val a = g_arr`, `val row = g_rows[1]`, `val xs = h.xs`, for numeric and bool elements.
- S2: the same inside blocks with early exits; `[text]` and nested arrays under the
  projection rule above.
- S3: overwrite release, `xs = []` and `xs = <fresh>`, when `xs` is proven unique.
- S4: a "returns a fresh array" function summary, enabling `make_arr(i)` and `a + b`.
- S5: struct temporaries with proven array fields, including freeing the `rt_alloc` block.

What share of real workloads S1 removes was **not measured**. In the core-interpreter
bug the row-copy sites were already removed in source by PR #9068, and those rows are
`[[text]]` (`src/compiler/10.frontend/core/interpreter/env.spl:14`), so they would have
needed S2. The remaining 5 arrays per iteration there are not attributed by stage.

Time: one `rt_array_free` call per released array. It unregisters the pointer, which
takes a registry lock (`heap.rs:580-592` shows the checked variant locking a shard). The
two rows that already free (section 2.3) show the mechanism running in a loop with flat
live bytes; its time cost was not measured.

Strings, dicts, tuples, closures and enums are untouched by A. They need their own
proofs, and `rt_object_free` / `rt_closure_free` need the unregister fix first.

**Effort.** S1 small. S2 and S3 medium. S4 and S5 medium each. Parity port medium.

**Verification.** Counter and RSS rows above; the alias matrix must print the same
values on both lanes before and after; negative specs for every escape form must still
show the leak (delta 1,000), proving the release did not fire; quarantine mode (below).

### Option B — runtime reference counting

**Mechanism.** Give arrays a count (a header field, or the existing `rc_graph` side
table) and emit retain at every share site and release at every drop site.

**Files.** Runtime array header and all `rt_array_*` that store a handle; every lowering
path of section 2.5 plus `Any` boxing, dict and tuple element stores, struct copies
(`copy_if_value_type`, `rs/compiler/src/mir/lower/lowering_core.rs:1027-1064`, emits a
shallow `AggregateCopy`); codegen for inlined element loads.

**Correctness risks.** One missed retain is a use-after-free; one missed release is the
current leak. The share-site list is the set where the JIT already disagrees with the
interpreter, and section 2.5 shows that set is still being discovered (A14-A20 were found
during review). Structs are raw blocks with no header to count. Cycles need weak handling.

**Expected effect.** Would reclaim all array rows, and would make copy-on-write possible
(removing the read copies of finding 3). Adds a retain/release pair to every array
hand-off. With the side table that is a lookup in a global `HashMap` (`rc_graph.rs:34`).
Not measured.

**Effort.** Large. **What changed since the 2026-10-19 rejection:** nothing. This option
is listed for completeness and is not recommended for the seed. It is the right shape
only if the owner decides the seed must reach interpreter-equal value semantics (D2).

**Staging, if chosen.** (1) Route every share site of section 2.5 through one lowering
helper, with no behaviour change, and pin it with the alias matrix. (2) Add counts in a
debug-only audit mode that reports mismatches but frees nothing. (3) Enable frees.

**Verification.** Quarantine mode on the whole spec suite, plus a count audit at exit
(every live count explained by a root).

### Option C — regions at coarse boundaries

**Mechanism.** Use the existing transient scope: everything allocated while a scope is
open is freed at `rt_transient_array_scope_end`, except what was promoted
(`rt_transient_heap_promote`) or adopted into a session heap.

- **C1, explicit (exists today).** Simple source brackets a phase and promotes its
  result. The self-hosted compiler driver already does this.
- **C2, automatic per spec example.** The test runner opens a scope around each `it`.
- **C3, automatic per JIT frame.** Rejected on 2026-08-17 and still unsound: a callee
  that stores into a global, an outer container or its parameter (A3, A4, A8, A9, A18)
  creates a reference that outlives the frame.

**Files.** C1: call sites in `.spl` only. C2: the spec runner, plus a promotion rule for
everything reachable from module globals at scope end.

**Correctness risks.** C2 frees anything an example stored into a module-level `var`
(for example `kept_rows` in `env_scope_ops_no_array_leak_spec.spl`), into a
`describe`-level binding, or into runner state, unless those roots are enumerated and
promoted. Whether the runtime can enumerate JIT module globals was not checked. Struct
blocks are not registered objects (section 2.2), so a promotion walk cannot see through
them. C1 has the same risk at each call site, but each site is reviewed by hand.

**Expected effect.** C1 bounds memory per phase where applied and costs nothing
elsewhere. Neither variant frees anything before the scope ends, so a long loop inside
one scope still grows; the 15.2 GB spec peak came from 1M-iteration examples (bug doc).

**Effort.** C1 small per site. C2 medium to large because of the root problem.

**Staging.** C1 is incremental by nature: one phase at a time, each with its own
before/after measurement. C2 would need the root enumeration first, then an opt-in tag
per spec file before any default.

**Verification.** Per site: counters before and after the phase, and the phase's result
read back after scope end, under quarantine mode.

### Option D — nothing in the seed; fix only the self-hosted backend

**Mechanism.** Accept unbounded growth on the seed JIT, keep removing allocation sites
in `.spl` as in PR #9068, and implement drops once in the pure-Simple compiler.

**Files.** None in `src/compiler_rust/`. Later: `src/compiler/50.mir/` drop emission
(`mir_lowering_stmts.spl:592`, `mir_data.spl:924` emit `Drop` for resource locals only)
and the backend `Drop` arms cited in constraint 4.

**Risks.** Not free: the self-hosted backends no-op `Drop` too and the native lane
leaks (constraint 4), so the same design work is needed there. Until a full-CLI
self-hosted binary is the daily tool, spec and bootstrap runs stay exposed to the seed's
growth; the 2026-10-19 host OOM was this class (commit `5760e201922` message).
Site-by-site `.spl` edits are permanent workarounds, which the project rules ask to file
rather than normalise.

**Effect.** None on the seed. **Effort.** None now, large later.

**Staging and verification.** Nothing to stage in the seed. The measurable guard is the
existing regression spec style (`env_scope_ops_no_array_leak_spec.spl`): one bound per
hot path, which detects regressions but not the root cause.

### Option E — tracing collection (considered, not developed)

The header has tri-colour and pin bits (`heap.rs:96-106`) and every object is in a
registry, so a mark-sweep is conceivable. It is out for the seed JIT: no stack maps or
safepoints were found in the seed, JIT frames hold raw handles, and struct blocks are
unregistered `rt_alloc` memory that would have to be scanned conservatively. The abfall
collector in `rs/runtime/src/memory/gc.rs` is not referenced from `runtime/src/value`
allocation. It also contradicts the no-GC plan (constraint 3). Files, staging and
verification are not developed; if D1 selects GC, this needs its own design.

### Verification common to all options

- **Quarantine mode.** An env-gated runtime mode in which `rt_array_free` unregisters and
  poisons the object but does not return memory to the allocator, and
  `validate_heap_obj` aborts with a message when asked about a quarantined address.
  Because accessors already consult the registry (`heap.rs:821`), this turns every
  use-after-free on a validated path into a deterministic abort instead of a silent
  default value. **Coverage gap:** the typed and inline paths named in constraint 8 do not
  call a validated accessor, or were not audited. That is the main failure mode
  for S1's scalar arrays, so the S1 change must either prove its index reads go through
  `rt_*` accessors or add a poison pattern that inlined loads would trip on (for example
  a null data pointer, which `rt_array_free` already sets, `collections.rs:3825`).
- **Differential.** The section 2.5 matrix and the existing cross-engine specs, both
  lanes, same printed values before and after.
- **Counters plus RSS.** Section 2.3 rows as a spec (`@jit_spec_entry`), with RSS for the
  kinds the counters cannot see.

## 5. Recommendation

Adopt **Option A, staged**, with **C1** kept for phase boundaries. Reject B, C2, C3 and E
for the seed. Treat D as the fallback if the owner caps seed investment (D3).

Reasons: A is the only option whose safety argument is local and already has a working
precedent in the tree (the field-release proof, which produced the 2,000 frees measured
in section 2.3). It cannot make semantics worse, because anything unproven keeps today's
behaviour. It is also the shape the no-GC plan asks for, so the proof logic carries over
to the self-hosted compiler.

### First landable slice (S1)

Release at fall-through block end, for an array local when all hold:

1. the element type is an integer, float or bool type (not text, not `Any`, no heap
   elements);
2. the local has exactly one write, its `Let`, and the initializer is an array literal,
   an array-repeat, or a place that lowering copies (not a move);
3. every mention of the local is on the allowlist of Option A: scalar index read, scalar
   index store, receiver of a non-escaping builtin method. Anything else disqualifies,
   explicitly including the function or block tail expression, `return`, struct-literal
   argument, any call argument, capture, and use as the source of another `Let` (S1 is
   deliberately stricter than the Option A allowlist here);
4. the local is not a move source or hand-over source (requires exporting those sets);
5. no `break`, `continue`, `return` or `?` occurs in the declaring statement list after
   the declaration, at any depth, and the function is not poisoned;
6. the local is not mentioned outside its declaring statement list. On this seed such a
   mention fails to compile on both lanes (measured: `val a` in one `if` body read in a
   sibling body), but the release must not depend on that;
7. the function is not a module-init function (todo 611 Fix 4: object locals there are admitted, arrays and strings are not) and the local is not also a global.

The same change makes `rt_array_free` remove the handle from any open transient scope or
session (risk table, Option A).

Ship the quarantine mode in the same change, since it is the acceptance tool.

### Acceptance test for S1

A `@jit_spec_entry` spec plus an RSS check, on a recorded seed sha256:

- Red first: the positive cases fail on the current seed (delta 1,000, section 2.3).
- Positive (1,000 iterations each, live-array delta at most 2, frees at least 1,000):
  `val a = [i, i+1, i+2]`; `val c = src`; `var c = src; c[0] = i`; `val row = rows[1]`;
  `val a = g_arr`; `val row = g_rows[1]`; `val xs = h.xs`.
- Negative (must still show delta 1,000 and the same printed values as today): one case
  per escape row A5-A10 and A13-A20; a closure capture; the local as the function's tail
  expression (`fn make() -> [i64]: val a = [1, 2, 3]; a`); a `var` handed into a struct
  literal; a local that is the source of a moved `Let`; a `var` reassigned after its
  `Let`; a block with `break` after the declaration; `[text]`; an array of arrays.
- RSS: the 2,000,000-iteration `val a = [i, i+1, i+2]` run close to the empty loop
  (today 190,880 kB against 26,860 kB). The exact bound is to be set from three repeated
  runs of the empty loop when the slice lands; it was not measured here.
- Alias matrix: identical output on both lanes, before and after.
- The spec above and `test/01_unit/compiler/interpreter` under quarantine mode with zero
  aborts.
- Rust unit pins in `array_move_tests.rs` for each disqualifying context.
- Transient-scope spec: free inside a scope, allocate under pause, end the scope, read
  the survivor.

## 5a. Slice S2 as implemented (2026-12-01)

Branch `work/seed-jit-s2-20261201`. S2 keeps the S1 proof (allowlist of
mentions, one `Let`, scalar elements, JIT lane only) and removes two of its
disqualifiers. It does not elide the copy and adds no reference count.

**Call arguments.** Before lowering a module the JIT lane builds a callee
summary (`BorrowSummary`, `array_move.rs`): the free functions whose
scalar-array parameters are only borrowed.

- A parameter is borrowed when every mention of it in the body is on the S1
  allowlist (scalar index read, scalar index store, `len`) or passes it on to
  a borrowing parameter of another summarized function. The set is the
  greatest fixpoint, so a self-recursive reader qualifies.
- A name qualifies only when every co-compiled definition of it qualifies
  with the same arity and element types. A direct call can bind to any of
  them (`$dupN` overload resolution; last-write-wins for equal signatures).
- Never summarized: a name containing `.`, `:` or `$`; an extern; a function
  value; a method alias; a name codegen can bind to a runtime builtin (`rt_*`,
  `__*`, the SFFI alias table); a generic, injected, suspending, ghost,
  contract-carrying or attribute-carrying definition (the flatten-owner
  marker is allowed); a module with AOP advice.
- Lowering refuses, with a lowering error, to specialize a call to a
  summarized name, so the body that runs is one the summary analysed.

A local passed to a borrowed parameter at its declared type is an allowed
mention. Every other argument form disqualifies as in S1.

**Exit edges.** The analysis walks the statement lists the block-end release
understands and records, for each `return`, `break` and `continue`, the
released locals declared before it in the lists that jump leaves
(`exit_release_locals`, keyed by the statement's address). Lowering frees
them after the returned value is computed. A `return` leaves every open
list; `break` and `continue` leave the lists up to the innermost loop body.
A statement the lowering does not find in the map releases nothing, which is
a leak on that edge and never a wrong free. A `break` or `continue` in a loop
header disqualifies the locals in scope. String locals keep the S1 rule.

**Purity is not consulted.** A callee's `is_pure` flag is read only by the
ghost checker, the HIR purity check and the GPU attribute pass. The seed has
no memo table keyed by an argument handle and no MIR pass that moves a call
past a later instruction, so a freed array cannot become a stale cache key and
a call cannot cross the release. A pass of either kind must revisit S2.

**Not in this slice.** `[text]` and nested arrays (the projection rule of
section 4), methods as callees, and the field store `self.f = local`, which
still copies when the local is not a proven hand-over (slice S3, section 5b,
releases or hands over that local).

**Not built: quarantine mode.** Section 4 asks for it as the acceptance tool;
the runtime still has none. The negative examples below assert live-array
counts and re-read every kept array, which catches a wrong free only when it
changes a value or a count.

**Evidence.** Seeds: base sha256 `b3286811f4c32916`; the measurements used
the fixed build `eeef8af92b54ff69`. The specs below were re-run on a later
build of the final Rust sources (the binary's hash changes per build).

- `jit_block_array_release_s2_spec.spl`: 12 of 22 failed on the base seed, 22
  pass. Seven positives for borrowing callees, six for exit edges, nine
  negatives (callee returns, stores to a global, keeps transitively, pushes
  into a global array, stores in a struct, captures; function value; method
  argument; generic callee).
- `jit_block_array_release_spec.spl` (S1): 35 pass. Its `call arg` and `break`
  rows were negative examples and moved to the S2 spec as positives.
- Repro of `2026-11-24_native_struct_array_field_read_leaks_copy.md`:
  +1,573 KB/call to 0. `sfnt_parse_rss_spec` with the parsers folded back:
  3,856 KB/call to at most 11.

## 5b. Slice S3 as implemented (2026-12-01)

Branch `work/seed-jit-s3-20261201`. S3 keeps the S1/S2 proof (allowlist of
mentions, one `Let`, scalar elements, JIT lane only) and adds one initializer
and one mention. It adds no reference count.

**Fresh call results.** `BorrowSummary` gains `fresh_returns`: the free
functions whose every result is a fresh scalar array.

- Eligibility is the S2 one (same name filter, same per-definition filter,
  every co-compiled definition, no AOP advice).
- The results of a body are its trailing expression and every `return` value,
  with an `if` expression split into its branches. A body whose results cannot
  be enumerated (no trailing value, a bare `return`, an `if` without `else`,
  a block as the trailing value) does not qualify.
- Each result must be a scalar array literal or repeat, a direct call to
  another function in the set (greatest fixpoint, so recursion qualifies), or
  a local that: has one `Let` whose initializer is a literal, a repeat or such
  a call (never a place, whose copy only lowering can confirm); has every
  other mention on the S2 allowlist; is not captured; and is not the source of
  a field store.
- A `Let` whose initializer is a direct call to such a function is a fresh
  initializer, like a literal. The local is then released by the S1/S2 rules.

**Lowering confirms the call.** The plain `MirInst::Call` arm of
`lower_call_expr` records the callee name and result register
(`last_plain_call`). The `Let` marks the slot releasable only when the stored
register is that result. `lower_call_expr` also refuses, with a lowering
error, any call to a summarized name (S2 borrowers included) that did not
come out of that arm.

**Field stores.** `obj.f = x` into a scalar-array field of a struct or class
is an allowed mention of a non-parameter local `x`. Lowering copies at such a
store, so the field is not a second holder and `x` is still released. When
the store is a direct member of the declaring statement list and the last
mention of `x` there, the field takes the buffer over instead
(`field_store_move_stmts`): no `rt_array_copy`, and `x` is released on no
later edge of that list (exits lexically before the store still release it).

- Lowering refuses, with a lowering error, a field store of a released local
  that neither copies nor is the recorded hand-over.
- The hand-over needs the slot to hold a confirmed fresh buffer
  (`block_release_ready`); otherwise the store copies as before.
- A `var` the older move pass hands over (`field_store_locals`) is never a
  release candidate; the two sets are disjoint by construction.
- A parameter stored to a field is copied too, but nothing confirms that copy
  for the caller, so the callee is still not a borrower.

**Not checked for a result local.** S1 rule 6 (every mention lies in the
declaring list after the `Let`) is applied to the caller's local, not to the
callee's result local. A mention outside that list does not compile on this
seed (section 5, rule 6), and the result local is never released in the
callee, so the rule has nothing to protect there today.

**Not in this slice.**

- The REPLACED field value. `self.f = x` through a parameter receiver (every
  method) still leaks the buffer the field held: one array per store. Freeing
  it needs a module-wide proof per (type, field) that the field is the only
  holder, which `field_release_structs` gives only for a struct local built
  in the same function.
- Arrays held by a struct that a call returns (`val full = make_struct(n)`),
  results of methods, externs and function values, `[text]` and nested
  arrays, and a call result passed straight on as an argument.

**Effect on the GPU offload frames: none.** Measured with
`rt_heap_array_capacity_bytes` (RSS on these paths varies by 10 MB per frame
between runs of one binary and is not a usable metric here):

| workload (JIT, `vulkan`, NVIDIA ICD) | base | S3 |
|---|---|---|
| GUI retained frame 1280x800, array capacity per frame | 26,038 KB | 26,036 KB |
| same, live arrays per frame / frees per frame | 9,554 / 1,068 | 9,500 / 1,122 |
| web sparse page 3840x2160, array capacity per frame | 83,784 KB | 82,975 KB |
| same, live arrays per frame / frees per frame | 823 / 1,190 | 729 / 1,284 |

The frame arrays on those paths are returned by methods inside structs
(`VulkanBackend.read_pixels_with_source` -> `Engine2D` -> `draw_ir_adv`), and
`gui_content_renderer` puts one array into two structs (`frame.pixels` and
`readback.pixels`). No allowlist proof makes such an array unique; that needs
the owner decision on counted buffers (section 6.1) or a consumer-side
release. GUI is 3.2 frame-sized arrays per frame, web 4K 1.26.

**Evidence.** Seeds: base `00dcf451f1d4cf9e` (tree `26ef06d9e0c`), fixed
`8ef66ef9979587d6`; the deployed seed `966cc231b23a79b8` gives the same red
rows as the base.

- `jit_block_array_release_s3_spec.spl`: 16 of 31 failed on the deployed
  seed, 31 pass. Ten positives for fresh results (one is 20 calls of a
  1,000,000-element `[u32]`: +137,992 and +142,768 KB before in two runs,
  0 KB after), eleven
  negatives (callee returns a parameter, a global, a field, a pushed local,
  an aliased local, a global on one path, a non-fresh call, a captured local;
  function value; caller returns or pushes the result), ten field-store rows
  (hand-over, the move pass's own hand-over, copy and release, early return,
  branch, two stores, stored then returned, store in a loop).
- Field-store rows: 2 arrays per store before, 1 after (the replaced value).
- Bug repro of `web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`: the two
  bare rows go from +5,454 / +8,192 KB per call to 0 (noise); the two struct
  rows are unchanged.
- `jit_block_array_release_spec.spl` (S1): its `tail expr` and `return` rows
  asserted that 1,000 returned arrays stay live. The caller now releases
  them, so the rows assert the values only.

## 5c. Fresh text returned by a call (todo 1125, 2026-12-09)

A string a call returns had no owner: only `+`, `to_string` and scalar
conversions counted as fresh (`is_fresh_string_expr`), so `bang(w).len()`,
`val t = bang(w)` and `bang(w) == "x"` leaked one string per evaluation
(1.27 GB at 2e7 calls). Same shape as S3's fresh arrays:

- **Callee proof** (`array_move.rs` `compute_fresh_texts`, `BorrowSummary::
  returns_fresh_text`): a `-> text` free function whose every `return_leaves`
  result is a fresh string, an interned literal (shared-flagged, so
  `rt_string_free` refuses it), a `string_overwrite_locals` accumulator, or a
  call to another such function (greatest fixpoint). A parameter, global,
  field, element, method result (some return their receiver, e.g.
  `rt_string_trim` on empty text) or `rt_value_to_string` of text is never a
  leaf.
- **Lambdas** (`fresh_text_lambda_locals`): a local bound once to a lambda
  whose leaves are fresh, and only ever called. An untyped body `w + "!"`
  qualifies when an operand is statically text (`rt_any_add` concatenates),
  but its `any` result is only freed as a `print` / concat piece: a bare
  method on an `any` receiver may bind by name suffix to a linked `T.method`,
  so only a text-typed lambda result is freed as a query receiver.
- **Caller confirmation**: the call must lower through the plain `Call` arm
  (or the lambda's call) and its own result register is recorded in
  `fresh_text_call_regs`; a converted register is not admitted.
- **Release sites**: a let-bound local (S1 block release), a `+` piece, an
  `rt_string_concat` interpolation piece (never an `rt_value_to_string`
  argument, which returns a string argument itself), a text `==`/`!=`
  operand, a `print` argument, and the receiver of a builtin scalar text
  query (`len`, `contains`, ...; text-typed receivers only, never a user
  `text.m` or UFCS function of that name).

Second slice (2026-12-10):

- **Borrowed text parameters** (`compute_text_borrows`, `BorrowSummary::
  text_param_borrows`): a free function's `text` parameter that every
  definition only reads (`text_locals_only_read`: scalar text queries,
  comparisons, `+`, print; never written, bound, returned, stored or
  captured, no `defer`), or passes bare to another borrowed parameter
  (greatest fixpoint). A query method a user function could bind to (a free
  `len`, a `text.len`) is not a read. The plain `Call` arm then drops each
  owned fresh text argument (`is_owned_fresh_text`, unconverted register)
  right after the call: `count_len(bang(w))`, `bang(bang(w))`.
- **Call writes to an accumulator**: `string_overwrite_locals` admits a
  `Let` / assignment whose value is a fresh-text call (or a confirmed method
  result below), and a text local passed bare to a borrowed parameter
  (`s = next(s)`) is a read. Lowering (`own_fresh_text_write`) stores the
  confirmed call register, or a private `rt_string_concat(v, "")` copy when
  the call did not lower plain (never observed in the jit spec sweep).
- **`trim` / `lower` / `upper`**: the runtime now returns the shared cached
  `""` for an empty receiver instead of the receiver itself, so these never
  hand back a heap string they were given; the MIR fast path that emits
  `rt_string_trim` / `_to_lower` / `_to_upper` records the result.
- **`T.m` methods**: `compute_fresh_texts` admits a method under the
  fresh-object method gates (`fresh_factory_name_ok`, object owner, `self`
  of exactly the owner, `method_static`, `QualifiedTails`), and lowering
  confirms the `MethodCallStatic` of that key (`last_method_result`).

Third slice (2026-12-11):

- **`replace`**: `rt_string_replace` never hands back its text receiver
  any more (it copies when the pattern or replacement is not text). In the
  JIT release lane `s.replace(a, b)` with text `a`, `b` lowers to an
  explicit `rt_string_replace` call (no longer left to codegen's by-name
  dispatch) whose result is confirmed; refused when a co-compiled function
  could be what `replace` or `rt_string_replace` binds to
  (`fresh_text_runtime_result_ok`, `BorrowSummary::shadows`). An `extern
  fn` declaration of a runtime name binds to the runtime symbol and no
  longer refuses (`compiler.core` declares `rt_string_trim` /
  `rt_string_replace`); a definition in another loaded module is
  co-compiled and so still refuses.
- **Fresh receivers**: the fresh receiver of `trim` / `lower` / `upper` /
  `replace` (`bang(w).trim()`, `(a + b).lower()`) is dropped after the
  call, only when that call's own result register was confirmed.
- **Reads through these methods**: `scan_pure_string_consumer` treats a
  text local used as their receiver (and text arguments) as a pure read
  unless the method or its runtime name is shadowed, so `s = cut(s.trim())`
  keeps `s` an owned accumulator. That stops the growth only when `cut`
  itself frees what it makes: with `cut` built on `replace`, 2,061,372 KB ->
  30,052 KB per 1e7; with `cut` built on `substring` (whose result is not
  admitted, below) 2,054,136 KB -> 1,271,168 KB. Fail closed: lowering a method so admitted
  that does not reach its runtime function (no confirmed result) is an
  internal error, which demotes the module to the interpreter.
- **Tail `if` statement** (`return_leaves_with_tail_if`, text summary
  only): a body ending in `if`/`else` whose arms each end in a value
  expression (or such an `if`) contributes each arm's leaves.
- **Returned local bound to a fresh-text call** (`val t = bang(w)`, `t`):
  `compute_fresh_texts` reruns with the proven set while a local leaf was
  refused and the set grows (each round assumes only proven names).
- **Typed lambda result bound by `val`**: `compute_array_move_sites`
  admits `val t = f(x)` for a text-typed fresh-text lambda local
  (`fresh_text_lambda_locals`); lowering confirms the call register.
- **Ownership decided at creation** (`mir::string_release_owner`, the last
  pass over the JIT lane's MIR): a string made while a transient scope or
  session is live is that scope's, and its end may free it mid-block and a
  kept string take the address, which no release-time check can tell
  apart. Every `Drop { STRING }` becomes `rt_string_release_fresh(v,
  unscoped)`, with `unscoped` the `rt_string_unscoped(v)` answer asked right
  after the instruction that made `v` (Rust: no scope or session live; C:
  no TRANSIENT/SESSION flag). A value read from a local carries the answer
  taken when the local was written, in a companion `i64` local (0 until
  written); a local whose address escapes, a parameter, a generator or
  async function, and a module that co-compiles either name get no release
  (a leak, never a wrong free). Same shape as `rt_closure_unscoped` (todo
  1124). Scope begin / fresh text / scope end / 3000 kept strings: the kept
  strings read back wrong on the previous seed for `replace`, `+`, a fresh
  call and `trim`, and all read back after (`jit_fresh_text_scope_owner_spec`).

Not admitted yet (leaks, never a wrong free): `substring` results
(`rt_slice_text_bytes` returns the receiver itself for the whole string;
copying it instead would allocate wherever the result is not released,
`b.count(w.substring(0))` 29,972 KB -> 654,588 KB per 1e7), and so a text
local read through `substring` is not a pure read either; an untyped
lambda's `any` result read as a receiver (`f(w).len()`: name-suffix
binding of a bare method on `any`) or bound by `val` (an `any` slot);
fresh text passed as an argument of a lambda, indirect or method call
(`b.count(bang(x))`), and as a `replace` pattern or replacement
(`x.replace("b", bang(x))`). Specs:
`test/01_unit/compiler_core/interpreter/jit_fresh_text_call_release_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_tail_forms_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_arg_shadow_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_method_shadow_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_scope_owner_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_release_shadow_spec.spl`,
`test/01_unit/compiler_core/interpreter/jit_fresh_text_user_builtin_spec.spl`.

## 6. Open owner decisions

- **D1. Which memory model governs.** `memory.md` says GC is the default domain; the
  no-GC plan and the lane brief say unique ownership is. This design assumes the latter.
  If GC is the intended default, Option E needs a real design instead of a paragraph.
- **D2. Is the JIT's aliasing (A5-A10, A13-A20) to be fixed in the seed?** Fixing it by
  copying multiplies allocations, so it must come after a release mechanism. If the
  answer is yes, Option B's cost should be re-examined against "A plus copies".
- **D3. Investment ceiling for a bootstrap-only seed.** S1 only, S1-S3, or the full
  ladder. Each stage is separately landable.
- **D4. Are struct, class, string, dict, tuple, closure and enum leaks in scope?** They
  are measured in section 2.3 but untouched by S1-S4.
- **D5. Parity.** Must each stage land in `mir_array_move.spl` in the same change, or
  may the seed lead?
- **D6. Parameter semantics.** Both lanes let a callee mutate the caller's array through
  a plain parameter (A3, A4), yet the interpreter copies an element argument (A19). If
  caller-visible mutation is not intended, it changes what "unique" means.
- **D7. Explicit `rt_array_free` in Simple source.** The core front end already frees
  arrays by hand (section 2.2). Is that sanctioned practice for hot paths, or a
  workaround to be replaced by the compiler-proven release?

### 6.1 Owner decisions still needed (2026-11-14, from the unified plan)

Full text and reasons: plan section 8. Recommendation in italics.

1. **OD1 (was D1).** Adopt the plan's twelve-rule contract; mark the "GC domain
   (default)" of `memory.md` as not implemented. *Yes.*
2. **OD2.** Class instances have counted, thread-confined shared ownership; the `class`
   keyword is the explicit opt-in. Counts only in the self-hosted runtime. *Yes.*
3. **OD3 (was D6).** A write through a plain parameter is an error for every value kind (class parameters stay writable for now);
   `mut` makes it caller-visible. Lint, autofix, then error. *Yes, measure first.*
4. **OD4 (was D2).** Fix the JIT's alias forms in the seed, by move first, each copy
   paired with a release. *Yes.*
5. **OD5 (was D3, D4).** Seed ceiling: arrays, dicts, tuples and structs get static
   release; text, closures, enums and classes leak inside regions. *Yes.*
6. **OD6.** No general destructor trait; a resource close hook plus `defer`. *Yes.*
7. **OD7.** Text and closures are immutable and shared; counted in the self-hosted
   runtime. *Yes.*
8. **OD8.** Introspection: public read-only statistics, fenced raw externs, private
   controls with a runtime-checked test capability; the test-path rule is not
   narrowed. *Yes.*
9. **OD9 (was D5).** The seed may lead for S1; the self-hosted twin is required before
   each later slice. *Yes.*
10. **OD10 (was D7).** Hand-written `rt_array_free` in Simple source is frozen by
    ratchet and removed as the compiler-proven release covers each site. *Yes.*
11. **OD11.** One owner contract for executable memory, including a remote mapper for
    the JTAG lane; probe-visible types are flat, header-free and not classes. *Yes.*

## Appendix — probe sources

All probes share this shape and are run as in section 2.1.

```simple
extern fn rt_heap_live_count_by_kind(kind: i64) -> i64   # 1 str, 2 array, 3 dict, 4 tuple, 5 object, 6 closure
extern fn rt_heap_alloc_count() -> i64
extern fn rt_heap_free_count() -> i64
extern fn rt_heap_aux_live_bytes() -> i64

struct Holder:
    xs: [i64]
    n: i64

struct Plain:
    a: i64
    b: i64

var g_arr: [i64] = [1, 2, 3]
var g_rows: [[i64]] = [[1, 2], [3, 4]]

fn p_case():              # one function per row of section 2.3
    var i = 0
    var acc = 0
    val src = [1, 2, 3]   # per-case setup outside the loop
    while i < 1000:
        val c = src       # <- the loop body named in the table
        acc = acc + c[0]
        i = i + 1

fn main():
    # snapshot the four counters, call p_case(), print the deltas
    p_case()

main()
```

RSS probes use the same loop with 2,000,000 iterations and no counter calls, under
`/usr/bin/time -f %M`.

Alias matrix (section 2.5), one block per row, for example:

```simple
fn ident(x: [i64]) -> [i64]:
    x

fn main():
    val a5 = [1, 2, 3]
    var b5 = ident(a5)
    b5[0] = 9
    print "A5 a[0]={a5[0]} b[0]={b5[0]}"     # interpreter 1 / 9, JIT 9 / 9

main()
```

Frees repro (section 2.4): `core_interpret("var acc: i64 = 0\nfor i in 0..10000:\n    acc = acc + 1\nacc\n", ...)`
called twice from `main`, printing `rt_heap_alloc_count()` and `rt_heap_free_count()`
after each call, run from the repo root.
