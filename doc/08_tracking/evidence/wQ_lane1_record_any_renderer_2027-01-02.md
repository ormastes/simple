# Wave Q Lane 1 Evidence — Runtime-Registered Record-in-`any` Native Rendering (2027-01-02)

- **Bug:** `native_record_in_any_parameter_or_global_list_prints_address_2027-01-02` (`[P2]`, `open -> verification_pending`)
- **Lane / Platform:** `rel100-wQ-lane1` (`linux_x86_64`)
- **Root Cause:** When a struct or class crossed an `any` erasure boundary (`fn show(x: any)`, global `var held: [any]`, `Dict<text, any>`, `-> any`), static nominal type provenance was lost at the read/interpolation site (`"{x}"` / `"{h}"`), so `rt_to_string` received a raw 8-byte-aligned heap record pointer, matched `rt_core_is_int` (`(v & 7) == 0`), and printed the raw heap address as an integer.

## Implementation Summary
1. **C Runtime (`src/runtime/runtime.h`, `src/runtime/runtime_native.c`, `src/runtime/runtime_memory.c`, `src/runtime/runtime_alloc_observer.c`):**
   - Added `void rt_struct_register_any_renderer(int64_t value, int64_t type_id, int64_t (*render)(int64_t, int64_t))` backed by a lockless write-once `rt_struct_render_slots[1024]` table + `rt_struct_renderer_ever_used` fast-exit guard + `_Thread_local int rt_struct_render_depth` cap (`< 8`).
   - Added cross-TU `rt_struct_type_ensure_nominal(ptr, type_id)` in both `runtime_memory.c` (`SIMPLE_RUNTIME_MEMORY_OWNER=1` composite builds) and `runtime_native.c` (standalone builds), sharing the active `rt_struct_type_table` so `rt_free` automatically unregisters freed struct pointers (zero stale pointer collisions).
   - Added `rt_core_format_struct_any(value)` in `rt_to_string` immediately after `RtCoreUnit` and before `rt_core_is_int`.
   - Regenerated `src/runtime/runtime_alloc_observer.c` via `sh scripts/check/check-smf-host-symbol-table.shs --generate`.
2. **MIR Lowering (`src/compiler/50.mir/_MirLoweringExpr/expr_enum_dict_interp_v1.spl`, `tuple_dict_key_v1.spl`, `method_calls_array_ops_v1.spl`, `method_calls_collection_literals_v1.spl`, `src/compiler/50.mir/_MirLoweringStmts/assignments_v1.spl`):**
   - Added `MirLowering.register_record_any_renderer_v1(local)` emitting the depth-capped `__record_to_text_<Name>_<hash>` thunk and calling `rt_struct_register_any_renderer(word_i64, type_id, &thunk)` only for nominal structs/classes (never primitives, text, arrays, dicts, enums, unit, or trait objects).
   - Wired into `box_value_for_any_v1` (all `any` boxing boundaries) and post-copy owning container stores (`push`, `insert`, `[...]` array literal, and `Dict<K, any>` index store) when `ensure_owned_*_struct_v3` allocates a fresh copied record block.

## Verification Evidence
- **C Runtime Selfchecks:**
  - `src/runtime/test/struct_any_renderer_selfcheck.c` composite (`-DSIMPLE_RUNTIME_MEMORY_OWNER=1`): `PASS struct_any_renderer_selfcheck checks=14`
  - `src/runtime/test/struct_any_renderer_selfcheck.c` standalone (`runtime_native.c`-only): `PASS struct_any_renderer_selfcheck checks=14`
  - `src/runtime/test/enum_renderer_selfcheck.c`: `PASS enum_renderer_selfcheck checks=11`
  - `sh scripts/check/check-smf-host-symbol-table.shs`: `PASS — 2078 name(s) checked`
- **MIR + Live Native LLVM Execution Specs (120/120 PASS):**
  - `test/01_unit/compiler/50.mir/native_record_any_renderer_repro_spec.spl`: **2/2 PASS** — exact reproducer compiled via `MirToLlvm` + `clang` (`mallopt(M_PERTURB, 165)`) printed `param R(id: 1, w: 10)` and `global R(id: 1, w: 10)` (`RC=0`).
  - `test/01_unit/compiler/50.mir/native_record_any_renderer_prevention_spec.spl`: **4/4 PASS** — verified 0 registrations on typed struct paths/primitives/enums, registration on `-> any` and `Dict<text, any>`, and 10/10 native LLVM outputs (`param_r`, `param_o`, `param_b`, `ret_r`, `g_list` push/insert, `g_lit`, `g_dict`, `int`).
  - `test/01_unit/compiler/50.mir/print_record_label_prevention_spec.spl`: **5/5 PASS**
  - `test/01_unit/compiler/50.mir/optional_interpolation_render_spec.spl`: **109/109 PASS**

## Next Step (Phase 2)
- Kept honestly at `verification_pending` (`blk_wQ_lane1_stage2_rebuild_record_any_renderer`) pending Stage-2 LLVM rebuild (`S2_WQ`) and live Stage-2 verification of the exact reproducer.
