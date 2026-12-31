# Wave B Lane 3 Evidence: `native_struct_store_leaks_old_block_2026-12-30` (Step Two)

- **Date:** 2026-12-31
- **Branch:** `work/rel100-wB-lane3-struct-store-step2` (base `origin/release/1.0.0` `65589d9792`)
- **Bug:** `doc/08_tracking/bug/native_struct_store_leaks_old_block_2026-12-30.md` (status kept honestly `open` for remaining Step Three forms)

## Summary of Changes

1. **New MIR helper module** `src/compiler/50.mir/_MirLowering/struct_refill_v2.spl` (551 lines, 20 fns — cleanly within all module/function budgets):
   - Entry-block zero initialization (`init_struct_refill_slots_v2`) for every planned refill slot's `own` and `scope` locals so early returns before `Let` never read uninitialized locals.
   - Fresh initial block adoption at `Let` (`start_struct_refill_v2`) for fresh literals, fresh calls, fresh copies, and fresh field literals (`var h = H(s: S(..))`), plus loop-local previous-iteration cleanup (`forget_own_block_v2`).
   - Exit-free rewriting across all `Ret` blocks (`emit_struct_refill_exit_frees_v2`) guarding `own != 0`, `(keep & -8) != (ret & -8)` when returned (`allowed > 0`), and `scope == 1 or rt_object_release_ok(scope) == 1`. Stands down from exit-free when `allowed > 0` and the return type wraps the struct (e.g. `S?`, `any`, trait).
   - Deep in-place refill (`struct_deep_refill`) and deep guarded free (`emit_free_deep_struct_v2`) for non-generic value structs with nested value structs (depth <= 4) and (under AOT M6 value ownership) typed `[scalar/text]` list fields (`rt_array_clear` + `rt_array_extend_i64(dst, src, -1)` on refill; `rt_array_clear` + `rt_array_free` on forget/exit), with pre-probe fallback to `copy_block` so `copy_block` stays the single `Aggregate(Struct)` producer.
   - Refill source read counting and lowering confirmation (`rsf_refill_store_source_count_v2`, `rsf_refill_confirm_source_copy_v2`) so by-value struct parameter entry copies and non-dead-moved local struct literals copied by `f = e` / `h.s = e` are freed on exit.
2. **MIR lowering integration:**
   - `src/compiler/50.mir/_MirLowering/returned_struct_free_v1.spl`: pre-pass `plan_struct_refill_v2` before `scan_literal_struct_let_v1`; `start_struct_refill_v2` in `maybe_register_struct_return_let_v1`.
   - `src/compiler/50.mir/_MirLowering/returned_struct_free_structs_v1.spl`: credit confirmed refill source reads in `rsf_param_copy_exit_plan_v1` and `scan_literal_struct_let_v1`.
   - `src/compiler/50.mir/_MirLowering/function_lowering.spl`: call `init_struct_refill_slots_v2()` before body lowering and `emit_struct_refill_exit_frees_v2()` before `end_function()`.
   - `src/compiler/50.mir/_MirLowering/module_lowering.spl`: import `struct_refill_v2.*`.
   - `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`: delegate `store_struct_into_own_block_v1` / `refill_fits_v1` to `struct_refill_v2`.
3. **M6 ownership `SetField` fix:**
   - `src/compiler/50.mir/array_move/mir_m6_ownership_v1.spl`: admit `u.is_set_field_base` on `M6_DROP_RECORD` locals (Pass 1a, `xblk_fresh`, Pass 2 overwritten-var + single-def temp aliases), while guarding `m6_record_array_field_private` against any non-`__set_field_wb` `SetField` on `root_aliases`.
4. **Carbon pack version bump:**
   - `config/build/carbon_lib_packs.sdn`: bumped `compiler_mir` `2.279.0` -> `2.280.0` (`abi_minor` `279` -> `280`), resealed `.csm`.
5. **New specs:**
   - `test/01_unit/compiler/mir/native_struct_store_step2_repro_spec.spl` (6/6 PASS)
   - `test/01_unit/compiler/mir/native_struct_store_step2_prevention_spec.spl` (5/5 PASS)

## Native LLVM RSS & Timing Measurements (3,000,000 rounds each, Linux, `MALLOC_PERTURB_=165`)

Compiled via `native_program_build(..., OptLevel.Speed)` to native LLVM + C runtime, measured per-case in separate processes with `/usr/bin/time`:

| Case | Form | Before (3M growth) | `HARDEN=0` Max RSS | `HARDEN=0` Wall | `HARDEN=1` Max RSS | `HARDEN=1` Wall | Exit |
|---|---|---|---|---|---|---|---|
| 0 | Control (no struct store) | 0.1 MB | 1,960 kB | 0.00 s | 2,016 kB (300k) | 0.00 s | 0 |
| 1 | Per-call `fn step_once(e): f = e; f.a = i` | 1,178 MB | 2,016 kB | 0.68 s | 1,980 kB (3M) | 1.10 s | 0 |
| 2 | Per-call `fn step_field_once(e): h.s = e; h.s.a = i` | ~1,178 MB | 1,956 kB | 1.03 s | 1,696 kB (3M) | 1.64 s | 0 |
| 3 | `f = S(..); f.b = i` | 393 MB | 1,984 kB | 0.28 s | 2,236 kB (3M) | 0.51 s | 0 |
| 4 | `val e = S(..); f = e; f.b = i` | 393 MB | 2,044 kB | 0.28 s | 2,236 kB (3M) | 0.52 s | 0 |
| 5 | `h1 = h2` nested struct (`H(s: S, n)`) | 740 MB | 1,964 kB | 0.10 s | 1,984 kB (3M) | 0.10 s | 0 |
| 6 | `sl1 = sl2` struct with list (`SL(xs: [i64], n)`) | 687 MB | 1,956 kB | 0.16 s | 2,016 kB (3M) | 0.16 s | 0 |

## Spec Verification Summary

- `test/01_unit/compiler/mir/native_struct_store_step2_repro_spec.spl`: **6/6 PASS** (MIR + native LLVM `SIMPLE_MEM_HARDEN=1`)
- `test/01_unit/compiler/mir/native_struct_store_step2_prevention_spec.spl`: **5/5 PASS** (MIR stand-downs + native LLVM `SIMPLE_MEM_HARDEN=1` including early returns, returned locals/holders/optionals/deep structs, loop-local lets, class sharing, transient scopes)
- `test/01_unit/compiler/mir/native_struct_store_refill_spec.spl`: **3/3 PASS** (native LLVM `main.spl`, `scopes.spl` with `HARDEN=0/1`, `memory.spl` 3M rounds)
- `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: **12/12 PASS** (AOT LLVM, Cranelift JIT, HIR-JIT, unknown triple, baremetal)
- `test/01_unit/compiler/50.mir/mir_lowering_stmts_module_budget_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/50.mir/mir_lowering_family_function_size_budget_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/50.mir/returned_struct_free_module_budget_spec.spl`: **2/3** (runtime parity & ownership PASS; pre-existing untouched `returned_struct_free_objects_v1.spl` is 3,236 lines > 3,000 on base `65589d9792`; all touched files remain well under 3,000 lines / 120 fns)
- `test/01_unit/compiler/mir/m6_recursive_clone_depth_and_ssa_dup_spec.spl`: **3/3 PASS**
- `test/01_unit/compiler/mir/native_returned_struct_tail_copy_spec.spl`: **10/10 PASS**
- `test/01_unit/compiler/mir/native_returned_struct_explicit_copy_spec.spl`: **9/9 PASS**
- `test/01_unit/compiler/mir/struct_param_common_readers_repro_spec.spl`: **2/2 PASS**

Note on `test/01_unit/compiler/backend/k1_jit_struct_assign_refill_exec_spec.spl`: running under the older Rust bootstrap seed binary fails on pre-existing `E-JIT-RUNTIME-EXTERN-UNBOUND: rt_num_box_rc_retain/release` in the seed's Cranelift JIT symbol table; all non-JIT-exec lowering shape checks pass, and the full native execution counterpart (`native_struct_store_refill_spec.spl`) passes 3/3.

## Honestly Remaining (Step Three)

- `self.s = x` in a method, fields of a class local, fields of a holder from a call, targets passed to a call
- Container element/value stores: `xs[i] = e`, `list.push(e)`, `d[k] = e`, `[e]`
- Structs containing `Dict` fields or `[Struct]` list fields
