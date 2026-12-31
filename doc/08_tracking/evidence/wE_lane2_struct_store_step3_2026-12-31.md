# Wave E Lane 2 Evidence — Step Three Native Struct Store Refill & Release (`native_struct_store_leaks_old_block_2026-12-30`)

- **Date:** 2026-12-31
- **Lane:** `rel100-wE-lane2` (`work/rel100-wE-lane2-struct-store-step3`, base `1a285b799e`)
- **Bug:** `native_struct_store_leaks_old_block_2026-12-30` (P1, kept `open` honestly due to two documented soundness blockers on aliased/borrowed containers; all five Step Three owned/field/deep forms fixed and verified flat RSS)
- **Host / Seed:** Linux `x86_64`, Rust seed `/home/yoon/dev/simple/bin/simple` (`sha256=c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`), native LLVM `OptLevel.Speed` linked against in-tree C runtime (`test/helpers/native_program_run.spl`)

## 1. Summary of Changes

1. **Form 1 — `self.s = x`, `c.s = x`, `holder.s = x`, `self.s = S(..)` (`src/compiler/50.mir/_MirLowering/struct_refill_v2.spl`, `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`):**
   - Added `try_emit_field_inplace_refill_v3` and shared `emit_inplace_struct_refill_core_v3` / `emit_flat_struct_field_copy_v3` (labels `field_struct_refill` / `field_struct_copy` / `field_struct_done`).
   - Refills existing non-generic value-struct field blocks in place on `me` receivers (class & struct), class locals, and call/param holders, freeing temporary fresh literal/call RHS blocks in the refill arm and crediting place sources for `param_copy_free`.
   - Stands down for `#deep` struct fields containing a `Dict<K, Struct>` field (`rsf_struct_has_dict_struct_field_v3`) because `mir_copy_dict_value_v1` is shallow.
2. **Form 2 — `xs[i] = e` and `xs[i] = S(..)` (`struct_refill_v2.spl`, `returned_struct_free_arrays_v1.spl`, `assignments_v1.spl`):**
   - Added `rsf_owned_struct_array_slot_entry_v3` and `try_emit_array_index_struct_refill_v3` (labels `arr_struct_refill` / `arr_struct_copy` / `arr_struct_done`) for exclusively-owned local `[Struct]` arrays (`#arr_clear`) and `#deep`-planned struct `[Struct]` fields with zero whole-element borrows (`rsf_ix_index_use_no_borrow_v3`).
   - Stands down for untyped `list`, `[Any]`/`[S?]`/`[Trait]`, passed array parameters (`mut xs: [S]`), and any array with whole-element borrows (`val b = xs[0]`), preserving value isolation (`struct_assign_refill` `case_11` = `319`).
3. **Form 3 — `list.push(e)`, `xs.clear()`, `xs = [e]`, loop-local `[e]`, and per-call `[e]` / `push(e)` (`returned_struct_free_arrays_v1.spl`, `struct_refill_v2.spl`, `method_calls_array_ops_v1.spl`, `method_calls_collection_literals_v1.spl`, `method_calls_resolution_v1.spl`):**
   - Added `rsf_ix_push_scan_v3`, `rsf_array_lit_struct_layout_v3`, `rsf_ix_struct_array_extra_events_v3`, and `maybe_free_struct_array_elems_before_clear_v3` (`sarr_elems_free_body`).
   - Extended `maybe_free_overwritten_array_v1` and `emit_fresh_array_release_v1` for owned `[Struct]` arrays (including `#deep` elements) and confirmed `rsf_refill_confirm_source_copy_v2` on M6-materialized `push(e)` and `[e]` copies so by-value `param_copy_free` reclaims parameter copies cleanly.
4. **Form 4 — `d[k] = e`, `d.clear()`, and owned local `Dict<K, Struct>` exit-free (`struct_refill_v2.spl`, `returned_struct_free_v1.spl`, `assignments_v1.spl`, `method_calls_literals.spl`):**
   - Added `plan_dict_struct_v3` (slot `#dict:Layout[#deep]`), `try_emit_dict_index_struct_refill_v3` (`dict_struct_refill`), `maybe_free_dict_struct_values_before_clear_v3` (`sdict_vals_free_body`), and `emit_free_owned_dict_v3` (`owned_dict_free_do` + `rt_dict_free_deep` cooperating with M6 `already_freed`, guarded by `rt_object_release_ok` and exact-return equality check).
   - Stands down for shallow-copied, passed, aliased, or element-borrowed dicts (`val b = d["k"]`), and stands down from exit-free when returning through `Dict<K, S>?`.
5. **Form 5 — `[Struct]` and `Dict<K, V>` (`V` scalar/text or `Struct`) fields inside `#deep` refill & exit-free (`struct_refill_v2.spl`):**
   - Extended `rsf_struct_deep_refill_ok_v2` (with `container_depth == 0` matching M6 `m6_array_copy_depth < 2`), `rsf_deep_refill_uses_safe_v2` (with `rsf_ix_index_use_no_borrow_v3`), `rsf_init_deep_fresh_v2`, `emit_deep_refill_probe_v2`, `emit_deep_refill_fields_v2`, and `emit_free_deep_struct_v2` via `emit_deep_refill_struct_array_v3` (`deep_sarr_shrink_body`), `emit_deep_refill_dict_v3` (`deep_dict_refill_body`), `emit_free_struct_array_elems_v3`, and `emit_free_dict_struct_values_v3`.

## 2. Measured Max RSS (`/usr/bin/time -v`, Native LLVM `OptLevel.Speed`, C Runtime, Linux `x86_64`)

All 18 cases ran in isolated processes with `MALLOC_PERTURB_=165` under both `SIMPLE_MEM_HARDEN=1` and `SIMPLE_MEM_HARDEN=0` on the final compiler code (`struct S` with 4 `i64` fields). Every run exited `0` with exact mathematical sums and flat ~1.9–2.3 MB Max RSS (0 MB growth):

| # | Form | Rounds | Expected / Actual Output | `HARDEN=1` Max RSS | `HARDEN=1` User Time | `HARDEN=0` Max RSS | `HARDEN=0` User Time |
|---|---|---:|---|---:|---:|---:|---:|
| 0 | Control (no struct store) | 1,000,000 | `case 0: 2999997` | 2,264 kB | 0.00 s | 2,216 kB | 0.00 s |
| 1 | `self.s = x` (class `me` method; before: ~786 MB / 3M) | 1,000,000 | `case 1: 3999997` | 2,016 kB | 0.18 s | 1,976 kB | 0.10 s |
| 2 | `self.s = x` (struct `me` method) | 1,000,000 | `case 2: 3999997` | 1,972 kB | 0.16 s | 1,912 kB | 0.11 s |
| 3 | `c.s = x` (class local field; before: ~393 MB / 3M) | 1,000,000 | `case 3: 3999997` | 1,964 kB | 0.02 s | 1,964 kB | 0.02 s |
| 4 | `self.s = S(..)` (fresh literal in class `me`) | 1,000,000 | `case 4: 3999997` | 1,988 kB | 0.15 s | 1,996 kB | 0.09 s |
| 5 | `xs[i % 2] = e` on owned `[S]` (before: ~393 MB / 3M) | 1,000,000 | `case 5: 3999997` | 2,000 kB | 0.03 s | 2,040 kB | 0.03 s |
| 6 | `xs[i % 2] = S(..)` on owned `[S]` | 1,000,000 | `case 6: 4999997` | 1,976 kB | 0.16 s | 1,976 kB | 0.10 s |
| 7 | Loop-local `val xs = [e]` (before: ~733 MB / 3M) | 500,000 | `case 7: 1999994` | 2,260 kB | 0.11 s | 2,000 kB | 0.09 s |
| 8 | `xs.push(e); ...; xs.clear()` on owned `[S]` (before: ~393 MB / 3M) | 500,000 | `case 8: 1999994` | 1,952 kB | 0.08 s | 1,976 kB | 0.06 s |
| 9 | `xs = [e]` array overwrite on owned `[S]` | 500,000 | `case 9: 1999994` | 2,232 kB | 0.12 s | 2,008 kB | 0.09 s |
| 10 | Per-call `step_lit(e)` (`val xs = [e]`) | 500,000 | `case 10: 2499995` | 2,024 kB | 0.20 s | 1,952 kB | 0.14 s |
| 11 | Per-call `step_push(e)` (`var xs: [S] = []; xs.push(e)`) | 500,000 | `case 11: 2499995` | 2,220 kB | 0.20 s | 1,996 kB | 0.16 s |
| 12 | `d["k"] = e` overwrite on owned `Dict<text, S>` (before: ~393 MB / 3M) | 500,000 | `case 12: 1999994` | 1,944 kB | 0.03 s | 1,976 kB | 0.04 s |
| 13 | `d["k"] = S(..); d.clear()` on owned `Dict<text, S>` | 300,000 | `case 13: 1499997` | 2,296 kB | 0.08 s | 1,952 kB | 0.06 s |
| 14 | Loop-local `var d: Dict<text, S> = {}; d["k"] = e` | 300,000 | `case 14: 1199997` | 2,212 kB | 0.12 s | 1,960 kB | 0.10 s |
| 15 | `#deep` `SArr(items: [S], n)`: `q = p; q.items.push(S(..))` | 300,000 | `case 15: 4199997` | 1,972 kB | 0.06 s | 1,996 kB | 0.04 s |
| 16 | `#deep` `SDict(m: Dict<text, i64>, n)`: `q = p` | 300,000 | `case 16: 2699997` | 2,000 kB | 0.06 s | 1,952 kB | 0.06 s |
| 17 | `#deep` `SDictS(m: Dict<text, S>, n)`: `q = p; q.m["b"] = S(..)` | 300,000 | `case 17: 4199997` | 2,228 kB | 0.19 s | 2,008 kB | 0.14 s |

## 3. Spec & Regression Verification (`SIMPLE_LIB=src /home/yoon/dev/simple/bin/simple test <spec> --mode=interpreter`)

| Spec | Result | Notes |
|---|---|---|
| `test/01_unit/compiler/mir/native_struct_store_step3_repro_spec.spl` | 6/6 PASS | MIR lowering + 16 native LLVM cases under `SIMPLE_MEM_HARDEN=1` |
| `test/01_unit/compiler/mir/native_struct_store_step3_prevention_spec.spl` | 5/5 PASS | Safety stand-downs + 10 native LLVM soundness/scope/borrow cases under `SIMPLE_MEM_HARDEN=1` |
| `test/01_unit/compiler/mir/native_struct_store_refill_spec.spl` | 3/3 PASS | All Step 1 value isolation (`case_11` = 319), transient scopes (`HARDEN=0/1`), and 3M-round flat memory checks |
| `test/01_unit/compiler/mir/native_struct_store_step2_repro_spec.spl` | 6/6 PASS | Step 2 MIR + native LLVM parity |
| `test/01_unit/compiler/mir/native_struct_store_step2_prevention_spec.spl` | 5/5 PASS | Step 2 stand-downs + native LLVM `SIMPLE_MEM_HARDEN=1` |
| `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl` | 12/12 PASS | Struct copy lowering invariants |
| `test/01_unit/compiler/mir/dict_var_copy_native_spec.spl` | 4/4 PASS | Dict copy native semantics |
| `test/01_unit/compiler/mir/stored_array_mut_push_aliasing_repro_spec.spl` | 5/5 PASS | Stored array push aliasing |
| `test/01_unit/compiler/mir/struct_param_copy_list_entries_freed_repro_spec.spl` | 2/2 PASS | Struct param copy list entry frees |
| `test/01_unit/compiler/mir/native_returned_struct_array_field_copy_repro_spec.spl` | 1/1 PASS | Returned struct array field copy |
| `test/01_unit/compiler/mir/mut_parameter_replacement_leak_prevention_spec.spl` | 2/2 PASS | Mut parameter replacement leak prevention |
| `test/01_unit/compiler/mir/untyped_list_param_index_assign_spec.spl` | 5/5 PASS | Untyped list param index assign |
| `test/01_unit/compiler/mir/m6_recursive_clone_depth_and_ssa_dup_spec.spl` | 3/3 PASS | M6 recursive clone depth & SSA dup |

## 4. Remaining Honest Soundness Blockers (Keeping Bug `open`)

1. **`blk_dict_shallow_copy_v3`:** `mir_copy_dict_value_v1` (`calls_lambda_capture_v1.spl`) performs a shallow dict copy without deep-cloning value-struct entries, so `Dict<K, Struct>` containers that are copied, passed, aliased, or stored inside externally readable class/struct fields (`self.s = x` where `S` holds a `Dict<K, Struct>`) must stand down from in-place overwrite refill / exit-free to prevent UAF or value-isolation loss.
2. **`blk_index_elem_borrow_v3`:** `record_read_shares_v1` (`value_copy_resources_v1.spl`) borrows element pointers without copying on `val b = xs[i]` / `val b = d[k]`, so `xs[i] = e` on passed `mut xs: [S]` parameters or containers with whole-element reads (`val b = xs[0]`, `val b = d["k"]`, `val b = q.items[0]`) must stand down to preserve value isolation (`struct_assign_refill` `case_11`).
3. Remaining Step Three tail forms outside exclusive ownership: targets passed to a call and non-owned return-value stores.
