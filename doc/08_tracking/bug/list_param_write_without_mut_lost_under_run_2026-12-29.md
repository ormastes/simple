# A write to a list parameter without `mut` is lost under `run` and reaches the caller in a native build

Status: OPEN (partly fixed). Severity: P2. Date: 2026-12-29.
Compiler: 1.0.0-rc.87, linux x86_64.

## What the language intends

A parameter without `mut` is the callee's own value. A write to it must not
reach the caller, and it is due to become a compile error:

- `doc/04_architecture/compiler/array_value_abi_contract.md` §3.1, §3.2: lists
  are values; only a `mut` parameter is written back.
- `doc/05_design/compiler/memory/when_a_list_or_record_is_copied.md` §1, §4 and
  §6 decision 43 point 8: warn now, add `mut` where the write is meant, then
  error `E-PARAM-WRITE-NO-MUT`. "No lane changes its passing before the error
  exists."
- `doc/04_architecture/language/memory_model_implementation.md:22,46-54,363`
  (owner decision 2026-12-12) and todo 1217.

So `run` follows the rule, and the native build does not.

## What rc.87 does

Measured with the probe at the end of this record, for `[i64]`, `[u8]`, `[u64]`
and `[text]`; all four behave the same.

| Write in the callee | `run` (interpreter) | native build |
| --- | --- | --- |
| no `mut`: `p[0] = v` | lost | reaches the caller |
| no `mut`: `p.push(v)` | lost | reaches the caller |
| no `mut`: `p = [..]` | lost | lost |
| list field of a record parameter without `mut`: `h.a[0] = v`, `h.a.push(v)` | reaches the caller | reaches the caller |
| the same, `h.a = [..]` | lost | lost |
| `mut`: element, push, whole list, record field | reaches the caller | reaches the caller |

The two engines differ only in the first two rows. The record-field row is
the same in both, but does not follow the rule.

`mut` had one gap under `run`: when the argument is a tuple element
(`wipe(t.0)`, also for a tuple taken out of `Ok((a, b))`), the write was lost
even with `mut`. The native build writes the `Ok` case through; the plain tuple
was not run natively. **Fixed in Wave M Lane 7 (2027-01-02):** see the section
below (`interpreter_places.spl` / `interpreter_control.spl` /
`interpreter_calls.spl`).

The JIT was not measured. rc.87 answers `run --mode=jit` with
`requested=jit actual=interpreter fallback=true`, so its results are
interpreter results. With `SIMPLE_JIT_STRICT_ALL=1` it refuses:
`E-EXECUTION-NATIVE-REQUIRED`.

## What already reports it

- `W-PARAM-WRITE-NO-MUT` (`src/compiler/35.semantics/param_write/write_without_mut_v1.spl`)
  is in rc.87. `run` and `check` print it for the element and push rows, at most
  10 lines per run (`SIMPLE_MIR_VERIFY_WARNING_CAP` raises that). It fails nothing.
- `W-MC-REF-001` (`const_ref_default`) is a lint rule. rc.87 linux has no `lint`
  command (`CORE-E-OPTIONAL-TOOL`), so it was not run.
- `scripts/check/check-plain-param-mutation-ratchet.shs` covers the whole tree,
  but its push row is advisory and it is red: 12,786 sites, 3,032 new and 120
  stale before this change. New sites therefore land unnoticed.

## Fixed in this change

`mut` was added to 28 functions in 13 files. Each file gave a wrong
result under rc.87 `run` before; the results after the change are:

| File | Functions | `run` before | `run` after |
| --- | --- | --- | --- |
| `database/codec/sqlcipher4_page.spl` | `_zeroize_u8`, `_zeroize_i64`, `_append_u8` | page keys stay in the caller's session after close; the page MAC input is empty | wiped; input filled |
| `database/codec/sqlcipher4_keys.spl` | `_sqlcipher4_zeroize_u8`, `_wipe_secret_bytes` | salt copy stays | wiped |
| `database/server/storage_port.spl` | `storage_wipe_plaintext_owner` | decrypted image stays, `close_view` still says true | wiped |
| `database/postgres_mimic/scram.spl` | `_scram_wipe_u8` | bytes stay | wiped |
| `platform_measurement_observer.spl` | `_observer_wipe` | nonce stays | wiped |
| `browser_engine/net/cors.spl` | `cors_add_unique_name` | `X-Secret: 1` needs no preflight | `x-secret` is listed |
| `js/wasm/wasm_numeric_ops.spl` | `_trunc`, `wasm_numeric_unary`, `wasm_numeric_binary`, `_i32_binary`, `_i64_binary` | division by zero and NaN to integer do not trap | they trap |
| `orchestration/netboot_tftp_v1.spl` | `_push_u16`, `_push_cstr` | read request encodes to 0 bytes | 14 bytes |
| `orchestration/netboot_dhcp_pxe_v1.spl` | `_write_u16_be`, `_write_u32_be`, `_write_cstr`, `_write_ipv4` | transaction id 0 | 0x12345678 |
| `http/h3/h3_frame.spl` | `_h3_append_bytes` | frame is empty | `[0, 2, 7, 8]` |
| `base_encoding/base64.spl` | `_push_text_bytes` | `é€x` decodes to `x` | `é€x` |
| `json/serializer.spl` | `_json_serialize_into`, `_json_format_into` and their `_depth` forms | arrays and objects give empty text (null, booleans, numbers and strings do not use these helpers) | right |
| `math/statistics.spl` | `_stats_insertion_sort_f64`, `_stats_quicksort_f64` | median of 5, 1, 4, 2, 3 is 4 | 3 |

`_session_keys` in `sqlcipher4_page.spl` now returns a small record instead of
a tuple, because of the tuple gap above. The two session functions that use it
wiped a copy of both keys under `run`. That is concluded from the probes; the two
functions themselves were run natively only.

The page MAC needs a second fix as well: it is an HMAC-SHA-512, and SHA-512 had
the same defect (`crypto_plain_array_param_writes_lost_under_run_2026-12-29`,
fixed in PR #22334). Before both, `run` gave every page the same MAC, so a
changed page passed the check. With both, `sqlcipher4_page_hmac` for pages 2, 3
and 300 matches Python's `hmac` under rc.87 `run`; before, 0 of the 3 did and
all three were equal.

The effect was in `run` only. The native build lets the write
through. After the change, native runs of all files but
`storage_port.spl` and `platform_measurement_observer.spl` give the results of
the last column, except JSON (below). A session page also encodes and decodes
back natively, and a changed page is refused.

Separate defect, not fixed: a native rc.87 build of `json_serialize` and
`json_format` gives `null` for every value tried, for example
`json_serialize(json_string("x"))`. It does so with and without this change.
The cause was not looked for.

Specs under `run`: the TFTP (3), DHCP (4) and HTTP/3 frame (30) specs pass. In
the statistics spec "sorts unsorted input" failed before and passes now. That
spec and `json_serializer_linear_alloc_spec` later stop on an error that is the
same without this change (`dict key must be text or int`, `indexing requires an
array`).

Regression test: `test/01_unit/lib/database/codec/sqlcipher4_page_spec.spl`,
"wipes the key material the caller still holds on close". It failed before and
passes now. The rest of that spec did not finish under `run` on this host.

## Fixed in Wave 5F-42 (2026-12-30)

`mut` was added to 39 private (`fn`, non-`pub`) list-mutating helpers across 15
files from group `(a)` (29 census helpers plus 10 transitive private wrappers
that forward the same list parameter), together with local `var` bindings in
`common/ui/draw_ir_cpu_damage.spl` and
`nogc_sync_mut/composition/environment_variants/catalog_identity_v1.spl`.
Zero `pub fn` or class method signatures changed (`version_bump_required: 0`
across all 16 carbon library packs).

| File | Private functions updated |
| --- | --- |
| `src/app/test_daemon/light_daemon.spl` | `_collect_proc_descendants` |
| `common/aspect_pack.spl` | `_apk_push_u16`, `_apk_push_u32`, `_apk_push_u64`, `_apk_push_bytes`, `_apk_push_byte_range`, `_apk_push_text`, `_apk_push_identity_text_v1`, `_apk_push_dir_entry` |
| `common/ponytail/ladder.spl` | `_pt_push`, `_pt_fn_length`, `_pt_duplicates` |
| `common/structural/hal_provider/process_socket_lifecycle_v1.spl` | `_hal_external_write_i64_le_v1` (caller `HalExternalLifecycleOwnerV1.finish` is a public class method and kept unchanged for `version_bump_required: 0`) |
| `common/ui/draw_ir_cpu_damage.spl` | `_draw_ir_cpu_fill_clipped_rect` (callers copy `surface.pixels` into local `var pixels` and return the updated `DrawIrCpuSurface`) |
| `common/ui/render_opt/chunk_occlusion.spl` | `_occ_emit`, `_occ_subtract` |
| `nogc_sync_mut/composition/cli_provider_wire.spl` | `_push_u32`, `_append` |
| `nogc_sync_mut/composition/codec.spl` | `_push_u16`, `_push_u32`, `_push_u64`, `_append_digest`, `_push_text`, `_push_text_array`, `_append_bytes`, `_push_directory` |
| `nogc_sync_mut/composition/environment_variants/catalog_identity_v1.spl` | `_push_u64_v1`, `_push_digest_v1`, `_push_range_v1`, `_push_feature_set_v1`, `_push_dependency_v1`, `_push_descriptor_v1` (plus `val material` -> `var material` in 2 callers) |
| `nogc_sync_mut/composition/environment_variants/dependency_resolver_v1.spl` | `_push_digest_v1` |
| `nogc_sync_mut/composition/environment_variants/provider_generation_v2.spl` | `_pushd_pc` |
| `nogc_sync_mut/composition/environment_variants/publication_admission_v1.spl` | `_push_u64_v1`, `_push_digest_v1` |
| `nogc_async_mut_noalloc/sort/mod.spl` | `_bm_sift_down` (`bm_heapsort` and `bm_insertion_sort` remain in group `(c)` to preserve public exports) |
| `nogc_async_mut/structural/parse/lexical_transition_table_v1.spl` | `_push_state_ltt` |
| `nogc_async_mut/gpu/engine2d/packed_completion_proof_v1.spl` | `_pushd_pcp` |

25 newly-fixed rows were removed from `scripts/check/plain_param_mutation_baseline.txt`.
Regression test added: `test/01_unit/lib/list_param_mut_batch_wave5f42_spec.spl` (8 examples).
Verified under the Rust bootstrap seed (`SEED test`, 8/8 passed on the new
regression spec plus 15 existing unit specs) and under self-hosted Stage-2
(`S2 run`) across all fixed non-S2-blocked Wave 5F-42 call chains
(`aspect_pack` STORED pack + catalog route, `cli_provider_wire`,
`_bm_sift_down`, `ponytail_scan_lines`, `draw_ir_cpu_damage`,
`chunk_occlusion`, `catalog_identity_v1`, `_hal_external_write_i64_le_v1`,
`dependency_resolver_v1`, and `provider_generation_v2`; `composition/codec.spl`
hits an unrelated S2 `text.to_bytes` method lookup and
`lexical_transition_table_v1.spl` hits an unrelated S2 enum-to-u64 cast, both
passing under `SEED`; `packed_completion_authority_v1_spec.spl` has a
pre-existing unrelated `E-IMPORT-UNLISTED` error on `DRAW_IR_V3_CAP_DEVICE_GENERATED_COMMANDS`).

## Fixed in Wave 5F-44 and Wave 5F-49 (2026-12-30..2026-12-31)

- Wave 5F-44 (PR #22503, `test/01_unit/lib/list_param_mut_batch2_wave5f44_spec.spl`):
  added `mut` to 88 private list-mutating helpers across 10 files from group `(a)`:
  `common/encoding/sfnt_glyf.spl` (`_aaa_*`, `_lcd_aaa_mask`),
  `common/render_scene/executor.spl` (`put_pixel`, `put_pixel_blend`, `draw_fill_rect`, `_put_pixel_i64`, `_put_pixel_blend_i64`, `apply_box_blur`),
  `gc_async_mut/gpu/browser_engine/dom.spl` (`_debug_walk_bedom2`),
  `gc_async_mut/gpu/browser_engine/dom_identity_index.spl` (`_dom_idx_bucket_push`),
  `gc_async_mut/gpu/browser_engine/html_tree_builder.spl` (`_debug_walk_bedom`),
  `gc_async_mut/gpu/browser_engine/layout_table.spl` (`_m14_accumulate_row`),
  `gc_async_mut/gpu/browser_engine/script/canvas_api.spl` (`_stroke_*`),
  `gc_async_mut/gpu/browser_engine/script/simple_script_jir_lower.spl` (all 12 `_ss_jir_*` helpers),
  `gc_async_mut/gpu/browser_engine/script/simple_script_vm.spl` (`_ss_replace_node_by_id_inner`), and
  `gc_async_mut/gpu/engine3d/font_hud_material.spl` (`_font_hud_push_vertex`).
- Wave 5F-49 (PR #22540, `test/01_unit/lib/list_param_mut_batch3_wave5f49_spec.spl`):
  fixed 47 list-mutating helpers across compiler and library modules, including
  group `(a)` entries in `nogc_async_mut/http_server/multipart_response.spl`
  (`push_u16_le`, `push_u32_le`, `tar_write_field`, `tar_write_exact`),
  `nogc_sync_mut/archive/zip_writer.spl` (`write_u16_le`, `write_u32_le`, `append_bytes`),
  and `skia/feature/sksl/parser.spl` (`_parse_expr`, `_parse_function_body`).

## Fixed in Release 1.0.0 Private Helper Batch 2 (2026-12-31)

`mut` was added to 18 private (non-`pub`, non-exported) list-mutating helpers
across 12 files from group `(a)` (16 census helpers plus 2 transitive private
wrappers forwarding the same list buffer), together with 6 local `val` -> `var`
bindings in the 3 `allocator.spl` files. Zero `pub fn`, exported function, or
class method signatures changed (`version_bump_required: 0` across all 16 carbon
library packs).

| File | Private functions updated |
| --- | --- |
| `nogc_sync_mut/js/engine/jobs/coroutine_types.spl` | `_js_collect_pattern_names`, `_js_collect_stmt_lexical_names` |
| `nogc_sync_mut/js/engine/js_regexp.spl` | `_split_chars_and_cps` (`out_chars`, `out_cps`) |
| `nogc_sync_mut/js/wasm/wasm_exec.spl` | `_wasm_exec_ext` (`trap_out`) |
| `nogc_sync_mut/replay/codec.spl` | `_push_i64_le`, `_push_i32_le`, `_encode_entry_into` (transitive private wrapper) |
| `nogc_sync_mut/sffi/dynamic_versioned.spl` | `_entry_push_u16`, `_entry_push_u32` (transitive private wrapper), `_entry_push_text` |
| `nogc_sync_mut/terminal/power/relay_power.spl` | `_push_relay_env` |
| `skia/feature/path_op/boolean.spl` | `_subdiv_quad`, `_subdiv_cubic` |
| `nogc_sync_mut/src/testing/benchmark.spl` | `sort_f64_in_place` |
| `nogc_async_mut/src/testing/benchmark.spl` | `sort_f64_in_place` |
| `gc_async_mut/allocator.spl` | `memory_copy` (plus `val new_ptr` -> `var new_ptr` in 2 callers) |
| `nogc_async_mut/allocator.spl` | `memory_copy` (plus `val new_ptr` -> `var new_ptr` in 2 callers) |
| `nogc_sync_mut/allocator.spl` | `memory_copy` (plus `val new_ptr` -> `var new_ptr` in 2 callers) |

17 newly-fixed exact rows were removed from `scripts/check/plain_param_mutation_baseline.txt`.
Regression test added: `test/01_unit/lib/list_param_mut_batch_rel100_spec.spl` (9 examples).
Left untouched in group `(a)` to preserve `version_bump_required: 0` and avoid
altering re-exported signatures:
- `nogc_sync_mut/coverage.spl` (`_find_or_add` is re-exported by `nogc_async_mut/coverage.spl`)
- `nogc_sync_mut/gpu/engine3d/simd_kernels3d.spl` (`_scalar_mat4_mul` and `_scalar_transform_vertices` are re-exported by `nogc_async_mut/gpu/engine3d/simd_kernels3d.spl`, and their callers `simd_mat4_mul` / `simd_transform_vertices` are non-`mut` exported functions)
- `nogc_sync_mut/replay/process/trace_io.spl` (`encode_i64` and `encode_i32` are re-exported by `gc_sync_mut` / `nogc_async_mut` replay facades)
- `gc_async_mut/cli/cli_util.spl`, `nogc_async_mut/cli/cli_util.spl`, `nogc_sync_mut/cli/cli_util.spl` (`parse_dependency_entry` exported via `cli/__init__.spl`)
- `nogc_async_immut/persistent_vec/rrb_node.spl` (`rrb_collect_elements` exported via `persistent_vec/__init__.spl`)
- `nogc_sync_mut/test_runner/test_runner_coverage.spl` (`find_or_add_file` exported in file)

## Fixed in Wave M Lane 7 (2027-01-02): HIR interpreter `mut` tuple-element copy-back

Closed the tuple-element `mut` copy-back gap under the self-hosted HIR
interpreter (`run`):

- **Root cause:** HIR lowers `t.0` to `HirExprKind.Index(t, IntLit(0))`. During
  `copyout_finish` -> `write_back` -> `store_place` -> `assign_compound_place`,
  `Value.Tuple` was unhandled in both the `Value.Object` field-index fast path
  and the general `HirExprKind.Index` container match (returning
  `BackendError.not_implemented("index assignment target must be an array or dict")`,
  which `copyout_finish` swallowed as best-effort). `HirExprKind.TupleIndex`
  was also unhandled in `assign_compound_place` and copy-out place helpers.
- **Fix:** Added `Value.Tuple` element write-back (with bounds check, compound
  assign op support, and recursive `store_place` into the enclosing variable,
  struct, class field, array element, or opened `Result`/`Option` place) plus
  `HirExprKind.TupleIndex` handling across `src/compiler/70.backend/backend/interpreter_places.spl`,
  `interpreter_control.spl`, and `interpreter_calls.spl`.
- **Verification:** Added in-process `InterpreterBackendImpl` reproducer and
  prevention specs (`test/01_unit/compiler/backend/interp_mut_tuple_element_copyback_repro_spec.spl`
  and `test/01_unit/compiler/backend/interp_mut_tuple_element_copyback_prevention_spec.spl`)
  covering `wipe(t.0)`, `wipe(t.1)`, simultaneous `both(t.0, t.1)`, nested
  `t.0.1`, tuples from `Ok((a, b))` (`match`, `unwrap()`, `!`), struct/class/array
  tuple containers, `t.0.push(x)`, `t.0[0] = v`, and non-`mut` isolation. Updated
  `c29` in `test/01_unit/compiler/backend/interpreter_mut_param_copyout_spec.spl`
  from `"1"` to `"9"`.
- **Remaining:** Bug remains `open` for remaining exported/re-exported group
  `(a)`/`(c)` census sites and `W-PARAM-WRITE-NO-MUT` -> `E-PARAM-WRITE-NO-MUT`
  compiler enforcement.

## Not fixed: census of `src/lib` and `src/app`

Vendor code and the products in `config/check/frozen_migrated_sources.sdn` are
left out. A script listed every function that writes a list parameter without
`mut` (291 function/parameter pairs), then looked at whether each caller uses
the list after the call. The groups below come from that script. Many callers
were read by hand, not all, and none of the functions below was run. Paths are
below `src/lib/` unless they start with `src/`. Line numbers are from the
commit before this one.

### (a) The caller uses the list afterwards: `run` is probably wrong

Remaining unfixed items (all are exported or re-exported via compatibility facades and deferred to a semver-bump wave):

- `gc_async_mut/cli/cli_util.spl`: `parse_dependency_entry`:184
- `nogc_async_immut/persistent_vec/rrb_node.spl`: `rrb_collect_elements`:379
- `nogc_async_mut/cli/cli_util.spl`: `parse_dependency_entry`:204
- `nogc_sync_mut/cli/cli_util.spl`: `parse_dependency_entry`:160
- `nogc_sync_mut/coverage.spl`: `_find_or_add`:137 (paths, totals, covered; re-exported by `nogc_async_mut/coverage.spl`)
- `nogc_sync_mut/gpu/engine3d/simd_kernels3d.spl`: `_scalar_mat4_mul`:98, `_scalar_transform_vertices`:133 (re-exported by `nogc_async_mut/gpu/engine3d/simd_kernels3d.spl`; callers `simd_mat4_mul`/`simd_transform_vertices` are non-`mut` exported functions)
- `nogc_sync_mut/replay/process/trace_io.spl`: `encode_i64`:65, `encode_i32`:75 (re-exported by `gc_sync_mut`/`nogc_async_mut` replay facades)
- `nogc_sync_mut/test_runner/test_runner_coverage.spl`: `find_or_add_file`:619 (paths, dec_t, dec_c, cond_t, cond_c; exported in file)

### (c) Unclear

The caller passes a buffer owned elsewhere, or only tests call the function:

- `src/app/compiler_entrypoint/inventory_events.spl`: `compiler_inventory_event_push_v1`:314
- `common/structural/environment_instruction/executor.spl`: `env_replay_exact_v1`:266
- `common/structural/hal_provider/process_socket_lifecycle_v1.spl`: `HalExternalLifecycleOwnerV1.finish`:484 (public class method `output_bytes` kept non-`mut` in Wave 5F-42 until the semver-bump wave)
- `gc_async_mut/gpu/engine2d/compositor.spl`: `composite_to_buffer`:136
- `nogc_async_mut_noalloc/sort/mod.spl`: `bm_insertion_sort`:20, `bm_heapsort`:73 (exported functions kept non-`mut` in Wave 5F-42 until the semver-bump wave)
- `nogc_sync_mut/fs_driver/nvfs_posix_driver.spl`: `nvfs_posix_read_owned`:637
- `nogc_sync_mut/gpu/engine2d/cpu_simd_session.spl`: `fill`:127, `copy`:134, `blit_rect`:148
- `nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`: `vulkan_sffi_readback_u32_into`:2183
- `nogc_sync_mut/io/metal_sffi.spl`: `metal_sffi_buffer_download`:931

The parameter has no type, and is a dict or a nested list in the callers seen:

- `gc_async_mut/cache/evict.spl`: `cache_lru_clear`:14, `cache_fifo_clear`:21, `cache_lfu_clear`:28, `cache_ttl_clear`:36, `cache_ttl_cleanup`:62, `_rebuild_key_index`:189
- `gc_async_mut/cache/get.spl`: `cache_lru_get`:16, `cache_lfu_get`:75, `cache_ttl_get`:101, `_rebuild_key_index`:172, `_increment_counter`:185
- `gc_async_mut/cache/set.spl`: `cache_lru_put`:16, `cache_fifo_put`:60, `cache_lfu_put`:105, `cache_ttl_put`:174, `_rebuild_key_index`:274, `_ensure_array`:292
- `nogc_sync_mut/cache/evict.spl`: `cache_lru_clear`:14, `cache_fifo_clear`:21, `cache_lfu_clear`:28, `cache_ttl_clear`:36, `cache_ttl_cleanup`:62, `_rebuild_key_index`:189
- `nogc_sync_mut/cache/get.spl`: `cache_lru_get`:16, `cache_lfu_get`:75, `cache_ttl_get`:101, `_rebuild_key_index`:172, `_increment_counter`:185
- `nogc_sync_mut/cache/set.spl`: `cache_lru_put`:16, `cache_fifo_put`:56, `cache_lfu_put`:97, `cache_ttl_put`:160, `_rebuild_key_index`:253, `_ensure_array`:271

No caller found in `src/lib` or `src/app`:

- `src/app/hal_provider/environment_executor.spl`: `hosted_stream_write_execute_v1`:591, `hosted_process_timeout_execute_v1`:684, `execute`:789, `execute`:810, `execute`:843
- `src/app/test/hal_environment_entropy_executor.spl`: `hosted_secure_entropy_execute_v1`:72
- `src/app/test/hal_environment_socket_executor.spl`: `hosted_socket_transcript_execute_v1`:201
- `src/app/test_runner_new/test_runner_coverage.spl`: `merge_counts`:82 (tmap, fmap)
- `common/aes/modes.spl`: `_zeroize_i64`:56, `_zeroize_u8`:63
- `common/encoding/sfnt_glyf.spl`: `_aaa_insert_after`:3825
- `common/structural/environment_instruction/device_adapter.spl`: `execute`:473 (result_bytes, device_bytes)
- `common/structural/environment_instruction/executor.spl`: `env_replay_timeout_exact_v1`:188, `execute`:241
- `gc_async_mut/cache/types.spl`: `_rebuild_key_index`:53
- `gc_async_mut/mimalloc_secure.spl`: `mi_free_secure`:83
- `gc_async_mut/simd/fixed.spl`: `to_slice_into`:532
- `nogc_async_mut/driver/loader.spl`: `write_u16_le`:197, `write_u32_le`:204, `write_ascii`:218
- `nogc_async_mut/mimalloc_secure.spl`: `mi_free_secure`:83
- `nogc_async_mut/simd/fixed.spl`: `to_slice_into`:532
- `nogc_async_mut_noalloc/baremetal/common/string_extract.spl`: `bytes_copy_slice`:68
- `nogc_async_mut_noalloc/baremetal/riscv/dtb_gen.spl`: `write_be64`:88
- `nogc_sync_mut/cache/types.spl`: `_rebuild_key_index`:53
- `nogc_sync_mut/database/sqlite_format/types.spl`: `put_be_bytes`:117
- `nogc_sync_mut/driver/loader.spl`: `write_u16_le`:179, `write_u32_le`:183, `write_ascii`:194
- `nogc_sync_mut/gpu/engine2d/cpu_simd_session.spl`: `alpha_blend`:141, `scroll`:155
- `nogc_sync_mut/gpu/engine2d/directx_session.spl`: `fill`:161
- `nogc_sync_mut/gpu/engine3d/simd_kernels3d.spl`: `simd_vec3_normalize_batch`:149
- `nogc_sync_mut/io/process_ops.spl`: `_process_observation_append_v1`:699
- `nogc_sync_mut/simd/fixed.spl`: `to_slice_into`:539
- `nogc_sync_mut/test_runner/test_runner_coverage.spl`: `merge_counts`:121

`common/aes/modes.spl` has two wipe helpers that nothing calls, while the
comment near line 320 says scratch data is wiped.

### (b) Harmless

The caller assigns the returned list back to the same variable, or the callee
undoes its write:

- `common/cbor/types.spl`: `bytes_append`:19
- `common/compress/zstd.spl`: `_zstd_append_content_size`:85
- `common/encoding/sfnt_glyf.spl`: `_add_edge`:620
- `common/ui/gpu_web_capacity_manifest.spl`: `_gwc_check`:133
- `gc_async_mut/gpu/engine2d/backend_vulkan.spl`: `draw_rect_list_filled`:1852
- `gc_async_mut/gpu/engine2d/engine.spl`: `draw_rect_list_filled`:3867
- `hardware/vhdl_gen/tb_k26_ddr_gen.spl`: `k26_push_one`:484, `k26_push_pair`:489
- `nogc_async_mut/dns/wire.spl`: `wire_push_u8`:11, `wire_push_u16`:15, `wire_push_u32`:20
- `nogc_async_mut/wine_hello_fixture.spl`: `_put_u16_le`:16, `_put_u32_le`:21, `_put_kernel32_name`:28, `_put_import_name`:44, `_put_hello_marker`:54, `_put_hello_stdout_payload`:74, `_put_hello_code`:88
- `nogc_sync_mut/compression/snappy.spl`: `dict_add_pattern`:78
- `nogc_sync_mut/compression/types.spl`: `huffman_traverse`:144
- `nogc_sync_mut/compression/zstd/fse.spl`: `_fse_set`:362
- `nogc_sync_mut/db/dbfs_engine/superblock.spl`: `_write_u32_le`:134, `_write_u64_le`:142
- `nogc_sync_mut/dns/wire.spl`: `wire_push_u8`:30, `wire_push_u16`:34, `wire_push_u32`:39
- `nogc_sync_mut/fs_driver/nvfs_superblock.spl`: `_put_u32_le`:69
- `nogc_sync_mut/js/engine/interpreter_async.spl`: `_json_serialize_guarded`:792
- `nogc_sync_mut/ldap/build.spl`: `_ldap_encode_length`:23, `_ldap_append`:40
- `nogc_sync_mut/sfm/codec.spl`: `push_u8`:39

### `common/crypto`

See `crypto_plain_array_param_writes_lost_under_run_2026-12-29`.

### Record fields

189 more functions write a list field of a record parameter without `mut`. The
engines agree there for element writes and `push`, so they are not listed.
Adding `mut` to those would change how scalar fields behave.

## Smallest compiler fix

Do not make the native build copy lists on call: that would break the callers
listed above, and it goes against decision 43 point 8. Instead:

1. Make the ratchet block new sites. It already compares with a baseline, so
   the push row only needs to compare with the base commit and stop being
   advisory.
2. Work through group (a), then turn `W-PARAM-WRITE-NO-MUT` into the error
   `E-PARAM-WRITE-NO-MUT`, first for direct list parameters. After that no
   program can tell the engines apart here.
3. Separately, let the interpreter write a `mut` argument back into a tuple
   element, or refuse it.

## Related

- `crypto_plain_array_param_writes_lost_under_run_2026-12-29`: the same defect in
  `common/crypto`.
- `doc/07_guide/language/value_semantics_by_engine.md`
- `seed_plain_list_param_write_reaches_caller_2026-12-25`: the seed lets the
  write through.
- `native_returned_array_param_aliases_caller_2026-12-23`
- `seed_interpreter_zeroize_not_guaranteed_2026_10_31.md`: the wipe case on the
  seed.
- `hal_environment_caller_owned_buffer_specs_vs_array_value_semantics_2026-10-30`:
  the HAL `result_bytes` parameters.

## Probe

```simple
struct H:
    a: [i64]
fn i_set(p: [i64]):
    p[0] = 9
fn i_push(p: [i64]):
    p.push(9)
fn i_re(p: [i64]):
    p = [9, 9]
fn b_set(p: [u8]):
    p[0] = 9u8
fn b_push(p: [u8]):
    p.push(9u8)
fn b_re(p: [u8]):
    p = [9u8, 9u8]
fn w_set(p: [u64]):
    p[0] = 9u64
fn w_push(p: [u64]):
    p.push(9u64)
fn w_re(p: [u64]):
    p = [9u64, 9u64]
fn t_set(p: [text]):
    p[0] = "z"
fn t_push(p: [text]):
    p.push("z")
fn t_re(p: [text]):
    p = ["z", "z"]
fn h_set(h: H):
    h.a[0] = 9
fn h_push(h: H):
    h.a.push(9)
fn h_re(h: H):
    h.a = [9, 9]
fn m_set(mut p: [i64]):
    p[0] = 9
fn m_push(mut p: [i64]):
    p.push(9)
fn m_re(mut p: [i64]):
    p = [9, 9]
fn mh_set(mut h: H):
    h.a[0] = 9
fn hop(mut p: [i64]):
    i_set(p)
fn main() -> i64:
    var a = [1, 2, 3]
    i_set(a)
    print "i64 set {a}"
    a = [1, 2, 3]
    i_push(a)
    print "i64 push {a}"
    a = [1, 2, 3]
    i_re(a)
    print "i64 reassign {a}"
    var b: [u8] = [1u8, 2u8, 3u8]
    b_set(b)
    print "u8 set {b}"
    b = [1u8, 2u8, 3u8]
    b_push(b)
    print "u8 push {b}"
    b = [1u8, 2u8, 3u8]
    b_re(b)
    print "u8 reassign {b}"
    var w: [u64] = [1u64, 2u64, 3u64]
    w_set(w)
    print "u64 set {w}"
    w = [1u64, 2u64, 3u64]
    w_push(w)
    print "u64 push {w}"
    w = [1u64, 2u64, 3u64]
    w_re(w)
    print "u64 reassign {w}"
    var t = ["a", "b"]
    t_set(t)
    print "text set {t}"
    t = ["a", "b"]
    t_push(t)
    print "text push {t}"
    t = ["a", "b"]
    t_re(t)
    print "text reassign {t}"
    var h = H(a: [1, 2, 3])
    h_set(h)
    print "field set {h.a}"
    h = H(a: [1, 2, 3])
    h_push(h)
    print "field push {h.a}"
    h = H(a: [1, 2, 3])
    h_re(h)
    print "field reassign {h.a}"
    a = [1, 2, 3]
    m_set(a)
    print "mut set {a}"
    a = [1, 2, 3]
    m_push(a)
    print "mut push {a}"
    a = [1, 2, 3]
    m_re(a)
    print "mut reassign {a}"
    h = H(a: [1, 2, 3])
    mh_set(h)
    print "mut field set {h.a}"
    h = H(a: [1, 2, 3])
    m_set(h.a)
    print "mut arg is field {h.a}"
    a = [1, 2, 3]
    hop(a)
    print "mut to non-mut hop {a}"
    0
```
