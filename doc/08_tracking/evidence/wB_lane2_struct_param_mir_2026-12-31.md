# Wave B Lane 2 Evidence — Struct-Parameter MIR Read-Only Elision & Copied-List Element Free (2026-12-31)

- **Branch:** `work/rel100-wB-lane2-struct-param-mir` (base `e88ecefe546286e74389e2381bae577d54e932ef`)
- **Host:** `linux-x86_64`
- **Seed binary:** `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple` (`sha256: c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`)
- **Carbon pack bump:** `compiler_mir` `2.276.0` (`abi 2.276`) -> `2.277.0` (`abi 2.277`) in `config/build/carbon_lib_packs.sdn`

---

## Bug 1 (P2): `struct_param_still_copied_in_common_readers_2026-12-31`

### Root Cause
`rsf_param_is_container_read_only_v1` and `rsf_harmless_callees_v1` (`src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl`) conservatively rejected five common read-only struct parameter forms, causing every call to deep-clone all lists and dictionaries of the argument:
1. **Pushing a call result (`stack.push(sum(a, a))`):** `rsf_expr_produces_isolated_value_v1` only accepted direct value-struct constructors, not calls proven to return a fresh isolated value struct.
2. **Passing an entry on (`number(names.values[i])`):** `HirExprKind.Call` unconditionally rejected any argument mentioning `alias_ids` even when the callee was a same-module proven-harmless reader.
3. **Recursive helper (`count_down(3)`, `ping`/`pong`):** `rsf_callee_is_harmless_v1` eagerly cached `0` on entry, unconditionally rejecting any cycle.
4. **Self-recursion with the whole parameter (`self_rec(names, key, k - 1)`):** Both eager cycle rejection and `rsf_escape_scan_ex_v1(...) != 0` rejected passing the bare parameter `names` to a recursive call.
5. **Non-mutating struct method (`stack[0].value()`):** `HirExprKind.MethodCall` only accepted builtin `Array`/`Slice`/`Dict`/`Str`/`Optional` methods and rejected all user struct methods.

### Fix Summary
- Replaced single-callee eager-zero DFS with coinductive closed-group closure `rsf_harmless_callees_for_fn_v1` (bounded by `RSF_HARMLESS_GROUP_LIMIT_V1 = 32` and `RSF_HARMLESS_NODE_LIMIT_V1 = 2000`), verifying every member of a recursive SCC together before caching (`0` = refused, `1` = harmless, `2` = harmless + fresh isolated value-struct return; never caches when dependent on an unaudited root cycle).
- Added `rsf_fn_returns_isolated_struct_v1` to prove that every return leaf of a harmless callee/method produces a frame-isolated concrete non-generic value struct disjoint from all parameters and caller memory, and integrated `fresh_structs` into `rsf_expr_produces_isolated_value_v1` and `rsf_is_safe_isolated_container_mutator_call_v1`.
- Allowed passing parameter container entries or the whole parameter to proven-harmless non-scalar-builtin user functions/methods with exact bare-mention accounting (`bare_mentions == allowed_bare_mentions`) while preserving alias closure and return-escape checks on non-fresh call results.
- Added `rsf_resolve_struct_method_sym_v1` and `rsf_module_method_v1` to uniquely resolve non-mutating instance methods on concrete non-generic value structs via `struct_method_syms` (strictly rejecting `me` methods, trait/dynamic dispatch, ambiguous impls, class/enum/generic receivers, and fn-field shadowing), and wired method return-type resolution into `rsf_resolve_expr_hir_type_v1`.

### Native Timing Verification (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, 3,000 entries x 40 calls)

| Form | Before (bug doc) | After (linux-x86_64 LLVM) | Speedup |
|---|---:|---:|---:|
| `pushes_call` (`stack.push(sum(a, a))`) | 32 ms | **0.111 ms** (111 us) | ~288x |
| `passes_entry` (`number(names.values[i])`) | 44 ms | **0.024 ms** (24 us) | ~1,833x |
| `recursion` (`count_down(3)`) | 35–244 ms | **0.026 ms** (26 us) | ~1,346x–9,385x |
| `self_rec` (`self_rec(names, key, 3)`) | 137 ms | **0.048 ms** (48 us) | ~2,854x |
| `method` (`stack[0].value()`) | 50–138 ms | **0.029 ms** (29 us) | ~1,724x–4,759x |

### New Specs
- `test/01_unit/compiler/mir/struct_param_common_readers_repro_spec.spl`: **2/2 PASS** (MIR verifies 0 `rt_dict_new` / `rt_dict_keys` / `m6_arrfield_clone` / `arrcopy_body` across all 9 common reader forms; native LLVM execution matches exact output)
- `test/01_unit/compiler/mir/struct_param_common_readers_prevention_spec.spl`: **2/2 PASS** (MIR verifies entry copy kept on non-fresh calls, escaping helpers, `me` methods on entry and local stack, global-mutating methods, mutating recursion / self-recursion, and trait dispatch; native execution preserves caller isolation)

---

## Bug 2 (P2): `struct_param_copy_list_entries_never_freed_2026-12-31`

### Root Cause
1. In `src/compiler/50.mir/_MirLowering/function_lowering.spl`, `m6_emit_copied_struct_container_field_frees_v1` only freed the outer array buffer (`rt_array_free`) for `[Struct]` fields and the dict shell for `Dict<K, Struct>` fields, leaving every deep-cloned struct element allocated after return.
2. In `src/compiler/50.mir/_MirLowering/struct_param_read_only_v1.spl`, `rsf_param_cloned_containers_can_free_on_exit_v1` rejected in-place immutable field assignments on cloned struct elements (`p.qs[1].num = k`) and scalar parameter fields (`p.n = k`), disabling container exit cleanup altogether for functions like `two(p, k)`.

### Fix Summary
- Extended `rsf_param_cloned_containers_can_free_on_exit_v1` with `rsf_is_direct_param_struct_place_v1` and `rsf_is_direct_param_safe_inplace_assign_target_v1` to allow non-escaping in-place writes to pure-immutable fields of `p` (`p.n = k`), pure-immutable fields of cloned value-struct elements (`p.qs[1].num = k`, `p.qs[i].sub.x = k`), immutable-element container slots (`p.ints[0] = k`, `p.qs[i].xs[0] = k`), and calls to proven-harmless functions/methods, while standing down on slot replacement (`p.qs[i] = ...`), `push`/`pop`/`clear` on struct lists, container replacement, and escaping callees/returns.
- Extended `m6_emit_copied_struct_container_field_frees_v1` (`m6_emit_copied_struct_elem_free_v1`, `m6_emit_copied_array_word_free_v1`, `m6_emit_copied_dict_word_free_v1`, `m6_emit_copied_struct_container_field_frees_depth_v1`) to walk cloned `[Struct]`, `[[Struct]]`, and `Dict<K, Struct>` fields up to `depth < 2` (matching `m6_array_copy_depth < 2`), guarding each array/dict/element pointer against NULL, nil, non-pointer tags, and boxed Option/None handles, freeing nested value-struct fields and cloned inner containers before `rt_free`, and executing before `inner_lists` and outer `rt_free` on every `Ret` block (including early returns).

### Native RSS & Correctness Verification (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, `/usr/bin/time -v`)

| Workload | Before (bug doc) | After (linux-x86_64 LLVM) | Stdout | Time |
|---|---:|---:|---|---:|
| Exact reproducer: 8,000 calls x 200 entries (`one` + `two`) | 392 MB | **1,984 KB (~1.94 MB)** | `64024000 1 1` | 0.57 s |
| Method reader: 5,000 calls x 1,000 entries | 429 MB | **3,000 KB (~2.93 MB)** | `2532500 1 1` | 0.00 s |

### New Specs
- `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_repro_spec.spl`: **2/2 PASS** (MIR verifies element-free loops on every exit of `one`, `two` including early return, and `mut_rich` including `Inner` + `[i64]` + `Dict<text, Q>`, plus 0 clones in `reader_with_method`; native execution under `M_PERTURB=165` gives exact output)
- `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_prevention_spec.spl`: **2/2 PASS** (MIR verifies 0 element-free loops on slot overwrite, `push`, `pop`, escaping callee `stash_q`, `return p.qs[0]`, `return p.qs`; native execution under `M_PERTURB=165` confirms zero UAF/double-free and preserves `SharedBox` class field)

---

## Regression Verification
- `test/01_unit/compiler/50.mir/struct_param_entry_store_clone_elision_spec.spl`: **9/9 PASS** (updated old unimplemented-recursion / same-module-reader assertions to verify newly-elided cases alongside new `extern` and mutating-recursion negative guards)
- `test/01_unit/compiler/50.mir/struct_param_copy_free_on_exit_spec.spl`: **15/15 PASS**
- `test/01_unit/compiler/mir/struct_param_pop_native_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/mir/struct_param_advice_copy_native_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/mir/struct_read_from_list_shares_repro_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/struct_read_from_list_shares_prevention_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: **12/12 PASS**
- `test/01_unit/compiler/mir/mir_lowering_class_and_ro_entry_param_spec.spl`: **3/3 PASS**
- Note: `struct_param_read_only_v1.spl` measures 2,440 lines / 50 functions (within `returned_struct_free_module_budget_spec.spl`'s 3,000-line / 120-fn budget; the 1 failure in that spec is pre-existing on untouched `returned_struct_free_objects_v1.spl` at 3,236 lines).

**Total verified across 12 spec files:** **55/55 PASS (0 failed)**.

## Stage-2 Follow-up
- Both bugs are advanced `open -> verification_pending` and await rebuilt Stage-2 binary verification before moving to `closed`.
