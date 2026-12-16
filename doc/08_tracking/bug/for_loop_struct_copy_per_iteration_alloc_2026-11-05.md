# Perf: for-in / enumerate() struct element copy allocates per iteration

- **Date:** 2026-11-05
- **Status:** CLOSED (2026-12-16, VP Wave A, deployed seed `380c1296513` linux-aarch64) — Verified `for_loop_struct_copy_elision_spec.spl` 7/7 PASS, `for_in_runtime_tuple_decode_spec.spl` 17/17 PASS, `for_loop_struct_element_by_value_spec.spl` 3/3 PASS (interpreter & cranelift-jit), `SIMPLE_DUMP_MIR=1` 0 `AggregateCopy` in read-only loops, and 7 Rust `simple-compiler` copy-elision suites 93/93 PASS (previously fixed pure-Simple 2026-12-08; Rust seed parity PR #16207 2026-12-11, `kimi-win-rel100-sub1-lane10`).
- **Severity:** P2 (perf)
- **Area:** `src/compiler/50.mir/mir_lowering_stmts.spl` (`lower_for_array_indexed`)

## Cost path

The value-semantics fix in `mir_enumerate_struct_binding_skips_value_copy_2026-11-05.md`
binds each struct element through `maybe_copy_struct_value` ->
`copy_struct_value_recursive` (mir_lowering_stmts.spl:599). That ends in
`emit_aggregate`, which the backend lowers to `rt_alloc` (malloc) per iteration
(`aggregate_intrinsics.spl:143`), plus a nil/null guard, N field load/stores and
recursive copies of nested value structs. Reclamation of these per-iteration
records is unverified.

## Upper bound

25,910 `for x in y` loops and 46 `enumerate()` uses in `src/`. Only the
struct-array subset pays; that subset is unmeasured. Class and primitive elements
pay nothing.

## Elision plan

Skip the copy only when ALL hold: the loop variable is never mutated, does not
escape (stored, returned, captured), and the collection is not mutated in the
body (`arr[0].x = 5; use(v.x)` differs under aliasing). Reuse existing hooks:
`_alias_mutated`, `escapes`, `borrow_reference_escapes` (35.semantics, 55.borrow).
Measure before/after (time + RSS) on a struct-array loop benchmark.

## Progress (2026-12-08)

Implemented sound pure-Simple per-iteration copy elision for `lower_for_array_indexed`
(`rsf_for_loop_struct_copy_elidable_v1` in `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`
and wired in `src/compiler/50.mir/mir_lowering_stmts.spl`):
- Elides `maybe_copy_struct_value` when `loop_var` is a plain `for v in arr` binding over a
  local/param `arr`, `rsf_escape_scan_v1(body, loop_var_id, -1) == 0`,
  `rsf_field_chains_all_scalar_v1` holds, neither `loop_var` nor any indexed struct slot is
  assigned in `body`, and `arr` only appears in safe `.len()`/`.is_empty()` reads in `body`.
- Verified (interpreter):
  - `test/01_unit/compiler/50.mir/for_loop_struct_copy_elision_spec.spl`: 5/5 PASS
  - `test/01_unit/compiler/50.mir/for_in_runtime_tuple_decode_spec.spl`: 16/16 PASS
  - `test/01_unit/language/for_loop_struct_element_by_value_spec.spl`: 3/3 PASS

## 2026-12-08: pure-Simple MIR `enumerate()` and `dict` `Let`-destructuring copy elision (`work/goal-fix-p2-opt-struct-20261208`)

- `src/compiler/50.mir/mir_lowering_types.spl` and `src/compiler/50.mir/_MirLowering/function_lowering.spl`: added and reset per-function `for_destructure_elided_syms: Dict<i64, bool>`.
- `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`: added `rsf_collect_for_destructure_elidable_syms_v1(body, loop_var_id, collection_sym_id)` reusing `rsf_for_loop_struct_copy_elidable_v1` so tuple-destructuring `Let(sym, Index(__for_tuple_elem, const_idx))` bindings over `.enumerate()` or `dict` collections elide the per-iteration struct copy whenever safe (non-mutated, non-escaping, non-rebound, scalar-only fields, non-aliasing collection).
- `src/compiler/50.mir/mir_lowering_stmts.spl`: populated/restored `for_destructure_elided_syms` in `lower_for_iterator` (`.enumerate()` receiver and dict `entries` iterables) and `lower_for_array_indexed`, and wired `elide_for_destr_copy` into `Let` place-read elision.
- Verified (`--mode=interpreter`):
  - `test/01_unit/compiler/50.mir/for_in_runtime_tuple_decode_spec.spl`: 17/17 PASS
  - `test/01_unit/compiler/50.mir/for_loop_struct_copy_elision_spec.spl`: 7/7 PASS
  - `test/01_unit/language/for_loop_struct_element_by_value_spec.spl`: 3/3 PASS
- Remaining open: Rust seed `HirStmt::Let` destructuring parity in `src/compiler_rust/` and native before/after time+RSS benchmark after Stage2 rebuild.

## 2026-12-11: Rust seed parity (`kimi-win-rel100-sub1-lane10`)

Investigated the Rust seed (`src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`,
`lowering_core.rs`, `codegen/dispatch.rs` `emit_aggregate_copy` ->
`compile_aggregate_copy` -> `rt_alloc`):

- **Plain `for v in arr` and untyped `.enumerate()`**: the seed emitted **0**
  `AggregateCopy`, but only because `HirStmt::For` stored the `rt_array_get` /
  `IndexGet` element pointer straight into the loop slot with no copy at all.
  That was **unsound**: on the JIT, `for v in xs: v.x = 99` wrote through to
  `xs[0].x` (`plain after: 99 99`, `enum after: 99 100`) while the interpreter
  kept value semantics (`1 3` / `1 3`), and `return v` / `val w = v` aliased
  the array element.
- **Site-G `HirStmt::Let` place reads in loops** (`for i in 0..arr.len(): val v = arr[i]`,
  typed pair destructuring `for (i, v) in pairs` over `[(i64, Point)]`, and
  dict pair destructuring `for (k, v) in d` over `Dict<i64, Point>`): the seed
  **did** emit an unfreed `AggregateCopy` (`rt_alloc`, 16 B + header) on every
  iteration even when `v` was only read (`sum += v.x`).
- **`[T].enumerate()` HIR type**: was `ANY`, so `for (i, v) in arr.enumerate()`
  bound `v` untyped and `v.x = 99 + i` also wrote through to `arr` on the JIT.

Fix (Rust seed):
- `array_move.rs`: added `local_never_mutated_or_escaping` (stricter than the
  scope-exit release gate `local_escapes_except`: rejects `defer`, captures,
  bare mentions/escapes, AND any assignment to the local or its field chains),
  plus `place_storage_root`.
- `lowering_stmt.rs` (`HirStmt::For`): a value-struct element is copied with
  `copy_if_value_type` **unless** every mention of the loop binding in `body`
  is a scalar `FieldAccess` chain (`mentions_are_scalar_field_reads`), the
  binding is never mutated or handed out, and the source collection is not
  mutated in `body` (`stmts_may_change_place_with_captures`). Read-only loops
  keep **0** `AggregateCopy`; mutated/escaping loops now get a private copy
  (fixing the JIT write-through bug).
- `lowering_core.rs` (`plan_struct_copy_elided_lets`) + `lowering_stmt.rs`
  (`HirStmt::Let` site G): skips `AggregateCopy` when the bound local is only
  read through scalar field chains in the rest of its statement list, is never
  mutated or handed out anywhere in the function, and the source place's
  storage root is not mutated after the `Let`.
- `hir/lower/expr/mod.rs`: types `[T].enumerate()` as `[(i64, T)]` (matching
  `rt_array_enumerate`'s `rt_tuple_new(2)` entries), so destructured `v` gets
  the same copy-or-elide treatment.

Receipts (Windows x86_64, seed rebuilt at `eb775db7603` + this change):
- MIR (`SIMPLE_DUMP_MIR`): `probe_plain`, `probe_enum`, `probe_index_let`,
  `probe_typed_pairs` all emit **0** `AggregateCopy` in the loop body (before:
  `AggregateCopy` per iteration in `probe_index_let` and `probe_typed_pairs`);
  `probe_escape` and `probe_mutate` emit **1** `AggregateCopy` each.
- JIT write-through probe: `plain after: 1 3`, `enum after: 1 3` (matches the
  interpreter; was `99 99` / `99 100` before).
- Rust MIR regression test:
  `src/compiler_rust/compiler/tests/for_loop_struct_copy_elision.rs`
  (8 read-only/class shapes -> 0 copies; 9 mutated/escaping/aliased shapes ->
  >=1 copy).
- Native (`SIMPLE_NATIVE_BUILD_RUST=1`, Cranelift + C runtime, Windows
  x86_64, PowerShell `WorkingSet64` / `PeakWorkingSet64`):
  - 3,145,728 read-only struct loop iterations across `for v in arr`,
    `for (i, v) in pairs` (`[(i64, Point)]`), and
    `for i in 0..arr.len(): val v = arr[i]`: 0 `AggregateCopy` in MIR,
    `sum=2682781696`, 54 ms warm (1228 ms cold), peak working set
    **2.69 MB** (`2,818,048` bytes).
  - 2,097,152-iteration forced-copy control (`for v in arr: val w = v;
    sum += w.x`, keeps `AggregateCopy`): peak working set **2.70 MB**
    (`max_sampled_ws_mb=2.7`). On the pooled C runtime, `rt_pool_safepoint`
    reclaims transient per-iteration blocks, so peak RSS is flat either way;
    elision removes the per-iteration `rt_alloc` + field-copy work and
    allocator churn (and avoids the leak on unpooled lanes).
  - Note: the seed's Rust `native-build` CLI on Windows links `<out>.exe`
    correctly but then exits 1 looking for extensionless `<out>` (pre-existing
    path-check quirk, unrelated to this change).

## 2026-12-12: Site-G bare-local binding follow-up (`work/subsystem1-regression-sweep-20261212`)

- Post-merge regression sweep found `class_identity_kind_propagation` (2 tests)
  failing because Site-G (`plan_struct_copy_elided_lets`) also matched bare
  `val b = a` (`hir_expr_is_place` includes `HirExprKind::Local`), eliding the
  copy that keeps two struct locals from aliasing (`neg_plain_for_binds_alias`).
- Narrowed Site-G to computed places (`HirExprKind::Index` | `FieldAccess`);
  bare local-to-local bindings keep their `AggregateCopy`.
- Re-pinned two captured-binding free counts (`struct_bind_local_release.rs`
  `bind_captured`, `struct_param_copy_exit_free.rs` `bound_captured`: 0 -> 2)
  and five closure-call free counts (`closure_call_copy_free.rs`) after
  verifying via MIR that concrete-signature lambdas (`fn(Memo) -> R`) make
  call-site snapshots redundant and release their own non-escaping entry copies.
- Receipts (Windows x86_64, `--profile bootstrap`): `class_identity_kind_propagation`
  32/32, `for_loop_struct_copy_elision` 2/2, `returned_struct_arg_temp_free`
  15/15, `returned_struct_free` 15/15, `struct_bind_local_release` 9/9,
  `struct_param_copy_exit_free` 11/11, `closure_call_copy_free` 7/7.

## Regression 2026-12-12: per-iteration key copy breaks struct-keyed Dict lookups

The per-iteration `AggregateCopy` (87396e4489d) also applied to
`for k in d.keys()`. Native struct dict keys hash by address, so `d[k]` with
the copy missed and returned nil; Stage 2 (seed-built, darwin arm64, pinned
ee8137482e8e) SIGSEGVed in the frontend smoke. Fixed by binding the dict's own
key block when `k` is never written through. Record:
`stage2_for_keys_struct_key_copy_misses_dict_2026-12-12.md`.
