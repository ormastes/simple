# Native: a stored struct was shared where the language copies it

- **Id:** native_struct_assignment_shares_value_2026-12-30
- **Severity:** P1: a wrong value without any message
- **Status:** open (Open 1 fixed in source, native `[q]` proof & full bootstrap pending rebuild; Open 2 Cranelift JIT fixed in source, baremetal/wasm stay disabled pending freestanding allocator/value-ABI contract)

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

## Open 2: JIT and baremetal/wasm

### Cranelift JIT (fixed in source; live JIT rebuild proof pending)

Previously `m6_value_ownership_enabled_v1()` conflated value-struct copying with
paired M6 drop insertion (`m6_release_drops_enabled`), which
`driver_mir_value_ownership_enabled` (`src/compiler/80.driver/driver_mir_target.spl`)
keeps `false` outside hosted AOT (`llvm`/`cranelift`) because the Rust seed's
Cranelift JIT symbol table (`src/compiler_rust/compiler/src/codegen/runtime_sffi.rs`
and `elf_utils.rs`) lacks `rt_dict_free_deep` (no Rust runtime definition) and
`rt_rc_release_value` (defined in `rc_graph.rs`, not registered for JIT).

`maybe_copy_struct_value` emits only `GetField`, `AggregateKind.Struct`
(`rt_alloc` / `rt_struct_alloc_typed`, both present in JIT), and stack
`Store`/`Load` — zero paired-drop symbols. Decoupled
`m6_materialize_stored_record_v1`, `allow_var_container_record_copy`, and
`copy_array_literal_place_element_v1` from `m6_release_drops_enabled` (no new
public method on `MirLowering`, so `compiler_mir` Carbon iface stays unchanged:
`version_bump_required: 0`). Value-struct copy runs when not `@no_gc(strict)` /
`@no_alloc` / `@gpu_kernel` / noalloc-baremetal-wasm and
`m6_release_drops_enabled or free_literal_object_locals or backend == "cranelift"`.
`m6_materialize_stored_array_v1` and paired M6 drop insertion stay strictly
under `m6_value_ownership_enabled_v1()` / `m6_release_drops_enabled`.

Pinned by `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`:
fail-before 8/9 (Cranelift JIT did not copy stored structs) -> pass-after 9/9
(Cranelift JIT copies `assign_var=2`, `assign_field=1`, `bind_element=2`,
`assign_element=2`, `push_local=2`, `lit_local=2`, skips fresh/class/carrier,
keeps `value_ownership == false`, and emits zero `rt_dict_free_deep` /
`rt_rc_release_value` calls).

### Baremetal and WASM (stays disabled — owner ABI decision required)

- **Baremetal** (`none`, `baremetal`, `freestanding`, `simpleos`):
  `src/lib/nogc_async_mut_noalloc/baremetal/freestanding/bm_rt.spl` and
  `bm_rt32.spl` export only string/print/panic hooks (`rt_string_*`,
  `rt_raw_i64_to_string`, `rt_strcat_tagged`, `rt_interp_cstr`, `rt_println*`,
  `rt_panic`). No `rt_alloc`, `rt_free`, `rt_array_*`, `rt_dict_*`, or `rt_rc_*`
  contract exists. Enabling `maybe_copy_struct_value` would emit
  `rt_alloc`-backed `AggregateKind.Struct` blocks without a freestanding
  allocator/drop ABI, so baremetal stays disabled (tested: `0` copies and zero
  `rt_dict_free_deep`/`rt_rc_release_value` calls).
- **WASM** (`wasm`, `wasi`, `wasm32`, `wasm64`):
  `src/compiler/70.backend/backend/wasm_codegen_adapter.spl` is currently a stub
  emitting `unreachable` for every function with no allocator/copy/drop contract.
  Stays disabled until `MirToWat` defines a linear-memory allocator ABI.
