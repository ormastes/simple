# Wave M Lane 4 Evidence: Native `rt_string_free` on `[text]` List Elements

- **Lane / Branch:** `rel100-wM-lane4` (`work/rel100-wM-lane4-native-string-free-list`)
- **Bug:** `[P3]` `native_string_free_refuses_text_from_list_2026-12-31` (`doc/08_tracking/bug/db/native_string_free_refuses_text_from_list_2026-12-31.sdn`)
- **Fixture:** `test/fixtures/repro/goal_p2/native_string_free_of_list_text.spl`
- **Base commit:** `820e6092d5` (`origin/release/1.0.0`)
- **Unit / Native Spec Runner:** Rust seed (`/home/yoon/dev/simple/src/compiler_rust/target/bootstrap/simple`, sha256 `c41163d8f6864c2dcfb255ee008e59f89ed7e51c43a4c7ac208922883bf521a9`) driving `test/helpers/native_program_run.spl` (this tree's pure-Simple MIR + LLVM IR + C runtime linked with clang `-O1` and `mallopt(M_PERTURB, 165)`).
- **Bug Status:** Advanced honestly `open -> verification_pending` (pure-Simple MIR/driver fix; final closure awaits a rebuilt Stage-2 LLVM compiler containing this fix).

---

## Baseline Reproduction (Before Fix)

Building and executing `test/fixtures/repro/goal_p2/native_string_free_of_list_text.spl` via `native_program_build` + `native_program_run_case` before the fix reproduced the bug record character-for-character:

```text
case 0: for field 10 of 10
case 1: for text 0 of 10
case 2: index field 10 of 10
case 3: index text 0 of 10
case 4: local 1 of 1
case 5: parameter 1 of 1
```

---

## Root Cause

1. `[text]` and `Dict<K, text>` reads (`for content in self.owner`, `self.owner[i]`, `owner.at(i)`, `d[k]`, `d.get(k)`) call `decode_runtime_value(raw, MirTypeKind.Opaque("__validated_text_slot__"))` in `src/compiler/50.mir/_MirLoweringExpr/expr_runtime_decode_v1.spl`.
2. That arm branchlessly validated `raw` against `rt_string_eq` and `rt_value_is_unit` into `safe_raw` (still a tagged `RtCoreString* | 1` handle when valid, or `0` when invalid/freed/absent), **and then unconditionally called `rt_interp_cstr(safe_raw)`**, stripping the tagged `RuntimeValue` handle down to a raw interior `s->data` `char*`.
3. `rt_string_free` (listed in `tagged_text_value_arg_indices` and `tagged_text_value_arg_is_identity` in `src/compiler/50.mir/text_extern_abi.spl`) passes its `text` operand unchanged to `rt_string_free(int64_t)` in `src/runtime/runtime_native.c`, which calls `rt_core_as_string(value)` and deliberately refuses raw byte pointers (required by `text_accum_release_v1` so literal/raw values are never freed).
4. Consequently, every `[text]` element read via `for` or `[]` (and every `std.string_core.string_free` wrapper receiving one) returned `0` and leaked its heap string, while locals, parameters, and struct fields (`source.content`) kept their tagged `RuntimeValue` handles and returned `1`.

---

## Fixes Applied

1. **`src/compiler/50.mir/_MirLoweringExpr/expr_runtime_decode_v1.spl` (`decode_runtime_value`, `__validated_text_slot__` arm):**
   - Replaced the trailing `rt_interp_cstr(safe_raw)` call with `bvs.emit_bitcast(mir_operand_copy(safe_raw), MirType(kind: MirTypeKind.Opaque("str")))` (LLVM `inttoptr i64 %safe_raw to ptr`, Cranelift `bitcast`).
   - Preserves the validated tagged `RuntimeValue` handle on valid `[text]` and `Dict<K, text>` reads while keeping invalid/freed/absent slots masked to `0` (`NULL`, `rt_string_len == -1`).
   - Leaves `rt_string_free` in `src/runtime/runtime_native.c` completely untouched so raw byte pointers (`rt_interp_cstr`) remain strictly refused.
   - Single-block `BitAnd` + `Bitcast` shape remains natively recognized by `text_array_elem_release_v1`, `mir_m6_ownership_v1`, and `rc_retain_v1`.
2. **`src/compiler/50.mir/array_move/text_accum_release_v1.spl` (`text_read_handle_v1`):**
   - Added a `MirInstKind.Bitcast` arm alongside `rt_interp_cstr` so `text_read_handle_v1` continues tracing validated `[text]`/`Dict<K, text>` reads back through `BitAnd` to `rt_array_get`/`rt_dict_get`, keeping `stored_element_word_v1` and `d[k] = v` handle-sharing lossless.
3. **`src/compiler/80.driver/driver_source_parse_streaming.spl` (caller-audit hardening):**
   - Added `lexer_release_parse_source_globals()` immediately before `self.ctx.reclaim_unloaded_streaming_sources_v1(kept_canonical, canonical_paths)` so no lexer parse global (`current_core_lexer_slot`, `lex_inline_source_slot`) can retain a pointer to an unloaded buffer between reclamation and phase-2 finalization.
4. **Existing MIR-shape expectations updated for tagged handle preservation (matching commit `8a360b8fd6` / `d53a316b91`):**
   - `test/01_unit/compiler/50.mir/dict_get_text_if_val_reassignment_prevention_spec.spl`: assert `rt_string_eq == 1` and `rt_interp_cstr == 0` alongside `rt_dict_get == 1` and `rt_unwrap_or_self == 0`.
   - `test/01_unit/compiler/mir/array_at_native_lowering_spec.spl`: assert `text_mir` contains `rt_string_eq` (the validated text slot ABI).

---

## Complete Caller & Holder Audit (`reclaim_streaming_source_contents_owner`, `reclaim_unloaded_streaming_sources_v1`, `rt_string_free`)

1. **`src/compiler/80.driver/driver_hir_pipeline_lowering.spl:2549` (streaming HIR path):**
   - `ast_reset()`, `self.ctx.modules = {}`, and `lexer_release_parse_source_globals()` all execute before `reclaim_source_contents()` -> `reclaim_streaming_source_contents_owner()` -> `evict_sources()`.
   - `check_target_source_contents` is a local `Dict` consumed at line 2383 (before reclaim).
   - `reclaim_streaming_source_contents_owner()` immediately clears `self.source_contents_owner = []`; `evict_sources()` immediately blanks every `self.sources[i].content = ""`.
   - `self.streaming_surface_owner_ready = false` runs right after, blocking `driver_hir_source_body_replay_surfaces_v1`.
   - `_driver_collect_source_contents_for_init_order_v1` (`driver_aot_native_output.spl:350`) checks `ctx.source_module_names_owner.len() == ctx.source_contents_owner.len()`, which is `false` once `source_contents_owner` is `[]`, falling back safely to disk reads.
   - Duplicate handles across `self.sources[i].content` and `self.source_contents_owner[i]` (and physical-alias twins from `content_by_physical_path`) are deduplicated safely: once the first `rt_string_free` unregisters and frees the handle, subsequent validated slot reads mask the unregistered handle to `0` and `rt_string_free` returns `0` without dereferencing freed memory.
2. **`src/compiler/80.driver/driver_hir_pipeline_lowering.spl:3643` (retained HIR path):**
   - Same safe order: `lexer_release_parse_source_globals()` -> `reclaim_source_contents()` -> `reclaim_streaming_source_contents_owner()` -> `evict_sources()`.
3. **`src/compiler/80.driver/driver_source_parse_streaming.spl:1032` (`worker_unit` `reclaim_unloaded_streaming_sources_v1`):**
   - `install_unit_interface_index_v1` runs before reclaim (line 1005); `kept_canonical` protects all kept modules and their physical-alias twins by canonical path; unloaded rows are blanked to `""` in both `self.sources[idx].content` and `self.source_contents_owner[idx]`.
   - **Audit fix applied:** `lexer_release_parse_source_globals()` previously ran 30 lines *after* `reclaim_unloaded_streaming_sources_v1`; moved a call immediately *before* reclaim so lexer globals cannot hold a freed unloaded source even transiently.
4. **Other `rt_string_free` / `string_free` callers in `src/`:**
   - `src/lib/gc_async_mut/gpu/browser_engine/net/tls.spl` (lines 184, 192, 196, 206): local `negotiated_text`, never read after free.
   - `src/lib/gc_async_mut/gpu/browser_engine/net/dns.spl` (line 166): local `raw_system_addrs`, parsed before free, never read after free.
   - `src/runtime/simple_core/core_process_observation.spl` & `core_timed_*.spl`: raw `i64` handles, unaffected.

---

## Verification Results

### New Reproducer & Prevention Specs
| Spec | Pre-Fix | Post-Fix |
|---|---|---|
| `test/01_unit/compiler/mir/native_string_free_list_text_repro_spec.spl` | **0/1 FAIL** (`for text 0 of 10`, `index text 0 of 10`) | **1/1 PASS** (`for field 10 of 10`, `for text 10 of 10`, `index field 10 of 10`, `index text 10 of 10`, `local 1 of 1`, `parameter 1 of 1`) |
| `test/01_unit/compiler/mir/native_string_free_list_text_prevention_spec.spl` | N/A (new) | **2/2 PASS** (static/literal refusal, double-free guard, raw `rt_interp_cstr` refusal + text accumulator release, streaming source reclaim lifecycle under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`, plus `lexer_release_parse_source_globals` placement contract) |

### Existing Regression Specs
- `test/01_unit/compiler/mir/text_accum_release_spec.spl`: **15/15 PASS**
- `test/01_unit/compiler/mir/text_accum_release_cfg_invariance_prevention_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/50.mir/text_literal_box_spec.spl`: **25/25 PASS**
- `test/01_unit/compiler/50.mir/dict_get_text_if_val_reassignment_prevention_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/50.mir/dict_get_text_if_val_single_decode_spec.spl`: **7/7 PASS**
- `test/01_unit/compiler/mir/array_at_native_lowering_spec.spl`: **10/10 PASS**
- `test/01_unit/compiler/mir/option_text_unwrap_preserves_handle_native_spec.spl`: **1/1 PASS**
- `test/01_unit/compiler/mir/rc_graph_tagged_text_extern_abi_spec.spl`: **4/4 PASS**
- `test/01_unit/compiler/mir/generic_text_arg_identity_spec.spl`: **3/3 PASS**
- `test/01_unit/runtime/simple_core_string_shared_free_spec.spl`: **2/2 PASS**
- `test/01_unit/compiler/50.mir/flat_pool_text_slot_guard_native_spec.spl`: default mode **1/1 PASS** (all 4 fixtures: `sanitize`, `absent`, `freed`, `edges` including unit text and `Dict<text, text>`); under `SIMPLE_NATIVE_TEXT_RC=3`, `sanitize` and `absent` PASS while `freed`/`edges` hit pre-existing `text_literal_box_v1` Tier 2b RC=2 retention (`0a19987946`) on `make(2)` in `main()`.

---

## Remaining Blocker for Final Closure
`native_string_free_refuses_text_from_list_2026-12-31` remains honestly in `status=verification_pending` (`blk_wm_lane4_stage2_rebuild`) until a rebuilt Stage-2 LLVM binary built after this PR lands executes `test/fixtures/repro/goal_p2/native_string_free_of_list_text.spl` (cases 0..5 -> `10 of 10` and `1 of 1`) and confirms `phase3:streaming_source_reclaim:done` reclaims owner buffers cleanly under `SIMPLE_MEM_HARDEN=1 MALLOC_PERTURB_=165`.
