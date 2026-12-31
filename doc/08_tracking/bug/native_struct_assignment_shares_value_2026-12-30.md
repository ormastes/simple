# Native: a stored struct was shared where the language copies it

- **Id:** native_struct_assignment_shares_value_2026-12-30
- **Severity:** P1: a wrong value without any message
- **Status:** open (Open 1 fixed in source, native `[q]` proof & full bootstrap pending rebuild from this tip; Open 2 JIT/baremetal open)

rc.89 (Linux, `compile --format=native`) shared the struct in every form below: a later change through one name showed in the
other. ADR-009 and `doc/07_guide/quick_reference/syntax_quick_reference.md` say that a struct is copied on bind, store and
read-back.

## State on release/1.0.0

| Form | State |
|---|---|
| `f = e`, `m.sub = inner`, `var n = list[0]`, `n = list[0]`, `list.push(o)`, `[q, q]` | copied, with the struct inside it; **natively verified** on Stage-2 LLVM (`6092edd06d1c694e8d178b9288e4bdf03f578e97`) |
| fresh value (`f = make()`, `push(make())`, `[make()]`), class (`s = r`, `[r]`) | no copy, as intended (`lit_class=two` natively verified) |
| pointer-identity carrier (`promote_and_release_transient_owner_roots([q])`) | no copy, as intended (MIR lowering spec) |
| array literal `[q]`, `q` named once in it | **fixed in source (Open 1)**; pre-fix Stage-2 LLVM (`6092edd06d1c694e8d178b9288e4bdf03f578e97`) printed `lit_local=two:z` (shared); native proof pending rebuild from this tip |

The earlier copies came with f31da591256 (2026-12-27), which rc.89 does not contain.
Stage-2 LLVM native probe (pre-edit binary `sha256: d431057fd662765258af06769c15ea9d96dfc078616d4f344b93b167669d4d81`,
`SIMPLE_FILE_WORKERS=1`, `SIMPLE_RUNTIME_DIR=/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap`):
`assign_var=one:x`, `assign_field=x`, `bind_element=one`, `assign_element=one`, `push_local=one`,
`lit_local=two:z`, `lit_dup=one:one`, `lit_class=two`.
Pinned by `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: 7 of 7 on Stage-1 seed `--mode=interpreter`
(covering `assign_var`, `assign_field`, `bind_element`, `assign_element`, `push_local`, `lit_local`,
`assign_fresh`, `push_fresh`, `assign_class`, `lit_fresh`, `lit_class`, `lit_promote_carrier`, and equality checks).

## Open 1: the array literal (fixed in source; rebuild proof pending)

By the documents above `[q]` must copy. Previously `copy_array_literal_place_element_v1`
(`src/compiler/50.mir/_MirLowering/returned_struct_free_arrays_v1.spl`) shared single-mention places on purpose
because copying it broke Stage 2 on 2026-12-05
(`stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md`).

### 2026-12-30 Open 1 fix & safety invariant

- **Stale-copy caller repaired:** `src/app/doc_coverage/analysis/sdoctest_coverage.spl:179` now appends
  `per_items[idx] = per_items[idx] + [item]` *after* `item.has_sdoctest = true` is set.
- **4-site identity audit:**
  - `src/compiler/50.mir/_MirLowering/transient_owner_sffi.spl:96` (`rt_transient_heap_promote([owner])`):
    guarded by `rt_is_interpreter_runtime()` (interpreter only; native/JIT uses `rt_array_new(1)` + `rt_array_push`),
    and `rt_transient_heap_promote` is in `M6_POINTER_IDENTITY_CALLEES`. Does not mutate after `[owner]`. Safe.
  - `src/compiler/50.mir/_MirLowering/provider_metadata.spl:280` (`promote_and_release_transient_owner_roots([_mir_no_mangle_leaf_owners])`):
    element is `Dict<text, text>` (not a value struct), callee is in `M6_POINTER_IDENTITY_CALLEES`, no post-literal mutation. Safe.
  - `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:225` (`promote_and_release_transient_owner_roots([_mir_lambda_lift_counters_by_module])`):
    element is `Dict<text, i64>` (not a value struct), callee is in `M6_POINTER_IDENTITY_CALLEES`, no post-literal mutation. Safe.
  - `src/compiler/20.hir/hir_lowering/types.spl:2148` (`hir_phase_memo_promote_roots([HirPhaseMemoRoot.TextMap(vm_desugar_verdicts_table())])`):
    element is a fresh enum constructor wrapping a Dict call result (not a value-struct place), no post-literal mutation. Safe.
- **2026-12-05 transient-promote SEGV safety invariant:**
  1. All 477 call sites in `src/compiler/50.mir/_MirLowering/transient_owner.spl` now use singular
     `promote_and_release_transient_owner_root(x)` (`mut owner: T`), which uses `rt_array_new(1)` + `rt_array_push`
     with no array literal on native/JIT.
  2. `copy_array_literal_place_element_v1` copies single-mention (`is_dup == false`) value-struct places only when
     `self.m6_value_ownership_enabled_v1()` is true and `not self.m6_in_pointer_identity_context_v1()`.
  3. `calls_direct_invoke_v1.spl:761-766` increments `m6_pointer_identity_depth` around calls to
     `M6_POINTER_IDENTITY_CALLEES` (including `promote_and_release_transient_owner_roots` and
     `rt_transient_heap_promote`), and `function_lowering.spl:950` sets it inside pointer-identity helper bodies,
     keeping single-mention `[x]` carriers aliased.
  4. When value ownership is off (JIT/baremetal/wasm/`@no_alloc`/`@gpu_kernel`/`@no_gc(strict)`), single-mention
     `[q]` stays aliased (matching Open 2).
- **Remaining:** rebuild Stage 2 from this tip to natively verify `lit_local=one:x` and complete a full bootstrap
  covering the 64 unreviewed list-mutating literals from the text census.

## Open 2: JIT and baremetal

The copies depend on `m6_value_ownership_enabled_v1`, which `driver_mir_value_ownership_enabled`
(`src/compiler/80.driver/driver_mir_target.spl`) allows only for hosted AOT builds with LLVM or Cranelift. In the self-hosted
JIT, on baremetal and in wasm these forms do not get this copy. The runtime free functions that the paired drops need are
missing there.
Measured 2026-12-31 on the JIT lane with the JIT passes: after `list.push(home.s)` a change of `home.s` shows in the list element
(1 instead of 3). With the ahead-of-time passes it stays 3. Reading the field into a name, a returned value, a struct or class literal
and a call argument copies with both (`test/01_unit/compiler/backend/k1_jit_struct_assign_refill_exec_spec.spl`).
`bin/simple run` of the same day (the Rust seed) is not affected: `list.push(home.s)`, `list.push(e)`, `f = e` and `[e]` all copy, in the
interpreter and in its JIT. Only the self-hosted JIT lane shares.
