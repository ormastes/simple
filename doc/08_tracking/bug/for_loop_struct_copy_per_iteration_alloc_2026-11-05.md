# Perf: for-in / enumerate() struct element copy allocates per iteration

- **Date:** 2026-11-05
- **Status:** open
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
