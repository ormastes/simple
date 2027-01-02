# Native: a stored struct was shared where the language copies it

- **Id:** native_struct_assignment_shares_value_2026-12-30
- **Severity:** P1: a wrong value without any message
- **Status:** open (Open 1 fixed and Stage-2 verified; Open 2: the hosted Cranelift JIT copies now but does not free the copies, the HIR-JIT, baremetal and wasm still share; Open 3 fixed in source and verified natively on admitted and post-#22867 Stage-2 LLVM)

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
| option field: `h.s = e`, `h.s = Some(e)`, `Opt(s: e)` and `Opt(s: Some(e))` with `s: B?` | **fixed in source & Stage-2 LLVM verified (Open 3)**; verified natively on `linux_aarch64` admitted Stage-2 (`4f6d7d8dc066`) and post-`#22867` Stage-2 (`a65b0c0e065cd`) under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` |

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
  4. When value ownership is off (baremetal/wasm/`@no_alloc`/`@gpu_kernel`/`@no_gc(strict)`), single-mention
     `[q]` stays aliased. The hosted Cranelift JIT copies it (Open 2).
- **Remaining:** rebuild Stage 2 from this tip to natively verify `lit_local=one:x` and complete a full bootstrap
  covering the 64 unreviewed list-mutating literals from the text census.

## Open 2: JIT and baremetal/wasm

### Cranelift JIT (values right in source; the copies are not freed)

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
`copy_array_literal_place_element_v1` from `m6_release_drops_enabled`. One predicate,
`copies_stored_structs_v1`, decides: value ownership is on, or the build puts every struct Aggregate in a heap
block (`heap_struct_aggregates`, set by the release passes in JIT mode with the Cranelift lane) and the function
is not `@no_gc(strict)` / `@no_alloc` / `@gpu_kernel` / noalloc-baremetal-wasm.
The backend name does not decide. `CompilerBackendImpl.process_module` (`k1_jit_lane_process_hir_jit_v1`, the HIR-JIT)
also lowers for `cranelift`, but `CodegenPipeline` (`70.backend/codegen.spl`) builds an aggregate in a stack slot:
a copy that `fn put(k, h): k.s = h.s` stores would dangle after the return. That lane still shares, and so does a
Cranelift target that is not a known host.
`m6_materialize_stored_array_v1` and paired M6 drop insertion stay strictly
under `m6_value_ownership_enabled_v1()` / `m6_release_drops_enabled`.

Pinned by `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`:
fail-before 8/9 (Cranelift JIT did not copy stored structs) -> pass-after 12/12
(Cranelift JIT builds `assign_var=2`, `assign_field=1`, `bind_element=2`,
`assign_element=2`, `push_local=2`, `lit_local=2`, skips fresh/class/carrier,
keeps `value_ownership == false`, and emits zero `rt_dict_free_deep` /
`rt_rc_release_value` calls).

**List and dict fields are not cloned on the JIT.** Ahead-of-time builds also clone the containers inside a copied struct
(`m6_deep_clone_struct_field_value_v1`, value ownership only); on the JIT the copy and its source still share them.

The copying forms have more `rt_num_box_rc_release` sites because they also have more `rt_num_box_rc_retain` sites: the copy reads
each field and stores it again (`boxed_number_rc_v1`). `put` goes from 23 retains and 12 releases to 27 and 14. A program that
copies a struct with an `f64` and a wide `u64` 100,000 times and then overwrites the copy keeps the right numbers in both.

### Memory of the copies on the JIT (accepted by the owner on 2026-12-31)

Nothing frees these copies yet. Growth of the process memory over 1,000,000 rounds, each form alone in its process, self-hosted
lowering run in the Cranelift JIT, aarch64 Linux, release `d5b061d1c2e` (with PR #22589) without and with PR #22413:

| Form | Before | After |
|---|---|---|
| `f = e`; `h.s = e`; a text field; `f = e`, then `break` | 1 MB each | 1 MB each |
| `h = g`, a struct in a struct | 1 MB, wrong value | 254 MB |
| `k.s = e`, `k` a class local | 1 MB, wrong value | 128 MB |
| `h.s = e`, `h` from a call | 1 MB, wrong value | 128 MB |
| `f = e`, `f` passed to a call | 128 MB, wrong value | 254 MB |
| `self.s = x` in a method | 128 MB | 253 MB |
| `val l = [e]` | 79 MB | 205 MB |
| `l.push(e)`, a new list each round | 80 MB | 205 MB |
| a function that does `f = e` once | 349 MB | 349 MB |
| the same, returns `f`, with an early return | 507 MB | 507 MB |
| `val l = [S(..)]` | 204 MB | 203 MB |

All values are right after the change. **The owner accepted this growth on 2026-12-31**: right values come first.

Not measured: a struct with a list field, `xs[i] = e` and `d[k] = e`. The JIT refuses to link them (`rt_value_int_wide`,
`__simple_intrinsic_bounds_check`). Also not measured: option and enum payloads, dict values, dict literals, module variables and
`insert`.

The two missing runtime symbols are not the main cause. Forcing `value_ownership`, `returned_structs` and `param_struct_copies` on
in the JIT makes none of the growing forms flat (only the target passed to a call falls, from 254 to 128 MB). Open work, a rule for
who frees the copy in each form: function exit and early return; more refill targets (class field, `self.s`, a holder from a call, a
target that a call only reads); the inner block of a struct in a struct; the elements of a local list, which
`rt_array_free_deep` refuses because a struct block has no header. The seed also needs `rt_dict_free_deep` and a registered
`rt_rc_release_value`.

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

`bin/simple run` (the Rust seed) was never affected: `list.push(home.s)`, `list.push(e)`, `f = e` and `[e]` all copy, in the
interpreter and in its JIT.

## Open 3: a struct stored into an option field

With `s: B?` the store `h.s = e` and the literal `Opt(s: g)` keep the block of the source: a later change of the source shows in the
field. A plain struct field and an option local copy.

```simple
struct B:
    x: i64
    y: i64
struct Plain:
    s: B
struct Opt:
    s: B?
fn y_of(o: B?) -> i64:
    if val b = o: b.y else: -1
fn main() -> i64:
    var e = B(x: 2, y: 4)
    var p = Plain(s: B(x: 0, y: 0))
    var h = Opt(s: B(x: 0, y: 0))
    var f: B? = B(x: 0, y: 0)
    p.s = e
    h.s = e
    f = e
    e.y = 9
    print "field {p.s.y} option field {y_of(h.s)} option local {y_of(f)}"
    var g = B(x: 2, y: 4)
    val made = Opt(s: g)
    g.y = 9
    print "option field in a literal {y_of(made.s)}"
    0
```

| | Line 1 | Line 2 |
|---|---|---|
| right (the seed's interpreter prints this) | `field 4 option field 4 option local 4` | `option field in a literal 4` |
| native LLVM | `field 4 option field 9 option local 4` | `option field in a literal 9` |

Run 2026-12-31 on release/1.0.0 at `a1158db1d9c835a62ec9990fdd0bb8b9e5e404b6`, aarch64 Linux: the compiler sources of that commit,
interpreted by the seed, lowered the program to LLVM IR with the ahead-of-time passes (`test/helpers/native_program_run.spl`), and the
linked program ran. The store form gives the same wrong value on `10cb221380e`, before PR #22589. Not run: a self-hosted binary,
Cranelift, x86_64. No cause is established and nothing is repaired yet.

### 2026-12-31 Open 3 fix (hosted LLVM)

- **Root cause:** `ensure_option_handle` ran before value-struct copy materialization in both `lower_assign_with_fixed_place_v1` (`assignments_v1.spl`, field store) and `lower_struct_construct` (`switch_try_construct_v1.spl`, struct literal), wrapping the source struct pointer in an Option handle and marking it in `option_value_locals`, which caused `m6_materialize_stored_record_v1` / Site F to skip copying.
- **Fix:** Materialize value-struct (and `Option<Struct>` place) copies BEFORE `ensure_option_handle` in `assignments_v1.spl` and `switch_try_construct_v1.spl`, and add `copy_optional_struct_handle_v1` + an `Optional` arm in `m6_deep_clone_struct_field_value_v1` (`value_copy_resources_v1.spl`). Classes stay shared by reference, `None`/`nil` stay absent, and recursive `Option<Self>` structs stop on `copy_chain`.
- **Verification:** `test/01_unit/compiler/mir/native_struct_option_field_copy_repro_spec.spl` (2/2 PASS), `test/01_unit/compiler/mir/native_struct_option_field_copy_prevention_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl` (7/7 PASS).
- **2027-01-01 Stage-2 LLVM verification (Wave 9 Lane 2, `linux_aarch64`):** Replayed all four Open 3 forms (`h.s = e`, `h.s = Some(e)`, `Opt(s: g)`, `Opt(s: Some(g))`) plus nested `Inner`, `Option` local `o: B?`, holder copy, `None`/`nil`, `RefBox` class sharing, recursive `Node?`, and generic `Wrap<B>` natively under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165` on both admitted Stage-2 (`4f6d7d8dc066`, `c2defb59...`, `1,248 kB`, `0:00.00`) and rebuilt post-`#22867` Stage-2 (`a65b0c0e065cd`, `65cf3dbf...`, `1,260 kB`, `0:00.00`): `open3_assign=field:4 opt_field:4:10 opt_some:4:10 opt_local:4`, `open3_ctor=opt_lit:5:20 opt_some_lit:5:20`, `open3_prev=6:6:6 true:true:true:true 9:9:9 11 7` (`BUILD_RC=0`, `RUN_RC=0`). Open 2 (JIT/baremetal/wasm) and Open 4 remain open (`doc/08_tracking/evidence/rel100_w9_stage2_p1_closures_2027-01-01.md`).

## Open 4: a copy of an optional name, and the second level of a recursive struct

Measured 2026-12-31 on `8af4337580ab` and on its parent `b02b25e5635`, native LLVM lowered by the seed. `Rec` is a value struct with
a number and `next: Rec?`. The interpreter copies in both.

| Form | Native | Interpreter |
|---|---|---|
| `var r: Rec? = ..`, `var q = r`, then `q.a = 9` | `r` changes too | `r` stays |
| `b.next = a.next`, then `b.next.next.v = 30`; print `a.next.next.v` and `b.next.next.v` | `30 30` | `3 30` |
| the same after `var c = a` | `30 30` | `3 30` |

The second row is the stop on `copy_chain` that Open 3 names as intended: the first level is copied, the second is shared.
It is a wrong value without a message, not only a limit.
