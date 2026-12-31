# Wave A Lane 2 Evidence — Returned Dict Free + MCP Kept-Lists Closure (2026-12-31)

- Branch: `work/rel100-wA-lane2`
- Base: `origin/release/1.0.0` (`43c52af37f5794e2ede04f0afb04ea31cf5a1e7c`)
- Environment: `linux_x86_64`
- Bootstrap seed binary: `/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`
- Seed SHA-256: `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`

---

## 1. P1 `native_call_result_dict_never_freed_2026-12-31` (`open -> verification_pending`)

### Root Cause & Fix
Three MIR ownership gaps kept every call-returned `Dict` alive until process exit:
1. Module-level M6 summaries lacked both non-escaping `Dict` borrowing parameter flags and a fresh-`Dict` return summary.
2. Post-MIR drop insertion (`mir_m6_drop_insertion_v1`) only created Dict drop candidates for local `rt_dict_new` allocations (never fresh-dict callees) and only handled single-def dicts.
3. Mutable overwrite-release (Pass 3b) only handled `M6_DROP_RECORD` and `M6_DROP_OPTION_BOX`, leaving `d = step(d, i)`, `d = same(d)`, `u = step(t, i)`, and `u = make(i)` overwriting the previous Dict handle without freeing it.

Additionally, for lists, `rsf_def_returns_fresh_array_v1` rejected empty `[]` return leaves even for buffer-only primitive/text layouts, and `rsf_param_safe_for_overwrite_arg_v1` did not count callee-copied bare return leaves.

### Changes
- `src/compiler/50.mir/mir_lowering_types.spl`: added `m6_fresh_dict_returns: Dict<text, bool>`.
- `src/compiler/50.mir/_MirLowering/transient_owner.spl`: promoted `self.m6_fresh_dict_returns`.
- `src/compiler/50.mir/_MirLowering/returned_struct_free_objects_v1.spl`: added Pass 1c (`dict_borrowing` -> `m6_borrowing_params`) and Pass 4b (`m6_fresh_dict_returns`, 4-pass fixpoint covering literals, copied locals, callee-copied non-mut params/fields/indices/globals, and forwarding wrappers).
- `src/compiler/50.mir/_MirLowering/function_lowering.spl`: wired `self.m6_fresh_dict_returns` into `mir_m6_drop_insertion_v1`.
- `src/compiler/50.mir/array_move/mir_m6_ownership_v1.spl`:
  - Candidate discovery for `fresh_dict_links` (`M6_DROP_DICT_SHALLOW`, freeing only the dict shell via `rt_dict_clear` + `rt_dict_free_deep` so shallow-copied keys/values are never double-freed or UAF'd).
  - Pass 1b single-def Dict handling extended to `M6_DROP_DICT_SHALLOW`, borrowing call args, `rt_dict_keys`/`rt_dict_values`/`rt_dict_remove`, and `mir_copy_dict_value_v1` copy-set projections (forcing shallow drop whenever shared/borrowed).
  - Pass 2 join-local (`if`/`match`) Dict support (`M6_DROP_DICT_SHALLOW`) feeding Pass 3b.
  - Pass 3b mutable overwrite-release for `M6_DROP_DICT_SHALLOW` using `m6_peel_fresh_dict_source`: saves `old_tmp = vid` before the write, frees `old_tmp` after the write only when `old_tmp != new_val`, and drops the final handle at loop-safe drop point / function exit.
- `src/compiler/50.mir/_MirLowering/returned_struct_free_arrays_v1.spl`: admitted empty `[]` leaves for buffer-only layouts and counted M6 callee-copied return leaves in `rsf_param_safe_for_overwrite_arg_v1`.
- `config/build/carbon_lib_packs.sdn`: bumped `compiler_mir` to `2.276.0` (`abi_minor=276`, strictly ahead of `origin/release/1.0.0`'s `2.275.0`).

### Verification Results
- `test/01_unit/compiler/mir/native_call_result_dict_freed_repro_spec.spl`: **3/3 PASS** (`outcome=OK`)
  - MIR emits `rt_dict_clear` + `rt_dict_free_deep` on overwrite + exit for `d = step(d, i)`, `d = same(d)`, `val u = step(t, i)`, `u = step(t, i)`, `u = make(i)`, and `rt_array_free` for `a = same_arr_or_empty(a, false)`.
  - Native value semantics test (`SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`): `1 2 2` (exact, never `3 3 3`).
  - Native peak RSS (`/usr/bin/time -v`):
    - Empty baseline (`wA_dict_rss_empty`): **1720 KB**
    - `d = step(d, i)` 1000 rounds (`wA_dict_rss_step`): **1944 KB** (+224 KB vs baseline; previously ~42 MiB)
    - `d = same(d)` + `val u = step(d, i)` + `m = make(i)` 1200 rounds each (`wA_dict_rss_same_val_make`): **1896 KB** (+176 KB vs baseline; previously >250 MiB)
- `test/01_unit/compiler/mir/native_call_result_dict_freed_prevention_spec.spl`: **2/2 PASS** (`outcome=OK`)
  - Verified aliasing (`var b = a; val c = a; a = step(a, 99)`), `pass_through` return without premature drop, conditional `if flag: return {} else: return d`, loop-local `val u = step(t, i)`, struct/array escape omission, shared `Dict<text, text>` & `Dict<text, [i64]>` under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, empty-array branch, and baremetal (`os == "none"`) omission.
- Existing MIR regression specs:
  - `test/01_unit/compiler/mir/native_local_dict_never_freed_repro_spec.spl`: **1/1 PASS**
  - `test/01_unit/compiler/mir/native_returned_array_param_aliases_caller_repro_spec.spl`: **3/3 PASS**
  - `test/01_unit/compiler/mir/native_returned_array_param_aliases_caller_prevention_spec.spl`: **2/2 PASS**
  - `test/01_unit/compiler/mir/w11d_dict_class_method_returned_dict_spec.spl`: **1/1 PASS**
  - Note on `test/01_unit/compiler/mir/native_local_dict_never_freed_prevention_spec.spl`: native run PASS (1/2); MIR count check for `dict_borrowed_array` (`expected 2 to equal 1`) is pre-existing on `origin/release/1.0.0` because `{"xs": obj.xs}` already emits `rt_array_copy` (from `8ae9b8bb23e`), allowing `M6_DROP_DICT_DEEP` (2 `rt_dict_free_deep`).

---

## 2. P2 `mcp_request_kept_lists_2026-12-31` (`fixed -> closed`)

### Verification Results
Ran both existing specs on the bootstrap seed (`SIMPLE_LIB=src ... --mode=interpreter`):
- `test/01_unit/app/simple_lsp_mcp/request_lists_outlive_request_spec.spl`: **2/2 PASS** (`outcome=OK`)
- `test/01_unit/app/simple_lsp_mcp/lsp_structured_diagnostics_envelope_spec.spl`: **11/11 PASS** (`outcome=OK`)

Upgraded `doc/08_tracking/bug/db/mcp_request_kept_lists_2026-12-31.sdn` from `fixed` to `closed` (`allowed_common_global`) with complete Tracking v2 side tables and resealed CRC32.
