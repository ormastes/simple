# Strict braced-`use` default is blocked by unprovided imports (2026-11-27)

**Status:** open (1 row left after batch 5)
**Area:** stdlib and specs; seed loader `SIMPLE_STRICT_USE`

## Symptom
Since PR #12067, `use m.{x}` where `m` does not itself provide `x` gives a `[use-warning]` by default. With `SIMPLE_STRICT_USE=1` it is a hard error. The default cannot flip to strict while the tree still has these sites.

## Fixed so far
The first census found 6 sites. PR work/strict-use-census-sites-20261127 fixed 5 of them:
- `PureDatabase` and `PureDatabaseBitmapReducerV1`: now exported from the facade.
- `env_get_opt`, `dir_exists`: importers moved to the owner.
- `should_rewrite`, `rewrite_elementwise_add_guarded`: the exports were corrected.

Batch 2 (work/strict-use-census-batch2-20261127) fixed 50 of the 70 wider-census rows (plus the names each fix unmasked); the 20 left are below, with 2 newly unmasked rows:
- Facade exports added (`test_runner_args` `normalize_profile_name`, `app.io.cli_commands` `_run_normalize_profile_name`, async-family and `gc_*_immut` facades that lagged their owners): `gc_async_immut`, `gc_sync_immut`, `std.io_runtime`, `nogc_async_mut` `simd_kernels`, `sffi_signature`, `db.accel`, `security.types`, `test_runner.{test_runner_config,system_monitor,sdoctest.extractor,sdoctest.discovery}`, `io.{sqlite_sffi,metal_sffi}`, `driver.null_block_driver`, `concurrent.channel`, `spec`, `database.pure_sql` (both families), `common.compress`, `nogc_sync_mut.engine.build.build_config`.
- Importers repointed to the owner: simd specs (`std.simd.{fixed,scalable,scalable_adapter,vector}`), `TINY_KEY_*` (`tiny.gui.event_dispatch`), `describe` (`std.spec`), `DbValue` (`database.sql.types`), `bytes_to_text`/`text_to_bytes` (the `base_encoding_*` / `cbor_*` owner names via `as`), `RunRecord` -> `TrdRunRecord`.
- Stale names removed: `roots` (a doc-comment example leaked into `storage_roots/__init__`), `DbfsFsDriver` is a different type from `DbFsDriver`; `nogc_async_mut/db/__init__` named it from `dbfs_engine`, which does not provide it, so it now exports it from `dbfs_engine.fs_driver` (gc_async_mut and gc_sync_mut db facades resolve through it), unused `DbRow` import, unused `bytes_to_text` import in `os/userlib/_Window/client_methods`, `parse_signed_nth_length` -> `parse_signed_nth_length_milli` (rename left stale exports).

## Open
- (fixed in batch 4) `SYM_OS_CRC32_UPDATE_*`: the `os_crc32` rules were removed when SimpleOS and std shared one CRC32 (G3 C2/C4); the spec entries were dead and are dropped.
- **Wider census:** strict `test` over `test/01_unit/lib`, seed `simple-local-20261127e`. The list below is a lower bound, for two reasons:
  - strict mode stops at the first error in each spec, so later sites are masked;
  - the database, common, crypto, gc_async_mut, nogc_async_mut, nogc_sync_mut, orchestration, scv and skia directories timed out at 1500s.

Batch 3 (work/strict-use-census-batch3-20261127) fixed 4 of the 22 rows (plus names each fix unmasked); the rest are below, each re-checked as USED in its importer, so deleting the import would break the spec and the symbol exists nowhere (never stubbed):
- `compile_to_vhdl_module` (`soc_vhdl_gen_rv64_spec`), `synthesis_project_default` plus unmasked `add_verilog_sources`, `enable_axi_hp_port`, `SynthesisProject` (`synthesis_wrapper_vexriscv_spec`; the block also duplicated an existing `generate_vivado_tcl_rv64` import): unused imports deleted. That spec now loads and runs 16 examples; 5 fail on assertions that the import error had masked (separate pre-existing failures, not touched here).
- `chacha20_keystream`: unused in `chacha20_spec`, removed from that import. `dead_braced_import_reported_spec` keeps naming it on purpose (fixture text).
- `simple_web_layout_last_render_degraded` (+ `_degrade_reason`): the renderer facade now `export use`s them from `..._renderer_foundation`. Unmasked `_scalar_fill_row`: `gc_async_mut.gpu.engine2d.simd_kernels` facade lagged its owner, now exports it.

Batch 4 (work/strict-use-census-4-20261127) fixed 11 of the 18 rows plus `SYM_OS_CRC32_UPDATE_*` and 3 unmasked names; 7 rows remain, each a whole missing feature:
- `default_rate_limit_config`/`new_rate_limit_store`/`check_rate_limit` (rate_limit_spec), `validate_csrf_token`/`is_csrf_exempt_method`/`default_csrf_config` (csrf_spec), `default_security_headers_config`/`build_security_header_value` (security_headers_spec), `validate_request_path`/`validate_uri_length`/`default_max_uri_length` (request_validation_spec): phantom API; the specs now use the real classes (`X.default()`, `rate_limit_handler`, `request_validation_handler`, `constant_time_eq`, `build_hsts_value`). Two phantom zero-arg `generate_csrf_token` examples were deleted (they cannot run: the real call needs a secret and the HMAC extern). Specs now run 7/7, 12/12, 32/32, 6/6 (they executed 0 before).
- `fe_pow` + unmasked `fe_cond_swap`: implemented in `common/math/field/fe_p256.spl` (big-endian exponent bytes; `fe_cond_swap` is constant time). `fe_p256_full_spec`: 53/55; the 2 failures are pre-existing and were masked: `fe_to_bytes(p)` / `fe_is_zero(p)` do not reduce the non-canonical zero p.
- `create_slide_from_layout_id`: implemented in `app/office/slides/slide.spl` (registry-driven, activates the extension first); slides_layout_registry_spec 11/11, office_readers_activate_before_read_spec 2/2.
- `hal_smp_ipi_window`, `hal_smp_hsm_target`: implemented in `os/kernel/arch/riscv64/hal_smp.spl` (sparse hart IDs above 63) and now used by `hal_smp_cpu_start` / `hal_smp_ipi_send`; the dtb-capability accessors are exported. Both examples pass; 2 other examples in that spec (NUL-terminated ISA, handoff source order) fail and were masked (pre-existing). `hal_smp_ipi_broadcast` still sends one window-0 mask (sparse harts above 63 are not addressed there).
- `simd_isa_copy_span`: implemented in `simd_isa_provider.spl`, wired into `simd_span_batch_execute`; unmasked `_kernel_probe_copy_bucket` implemented in `backend_software.spl` and COPY_SPAN is now probe-registered per size bucket like the other ops. dispatch spec 11/11.
- `HTTP1_REQUEST_LINE_MAX_BYTES`: spec repointed to `http_core.MAX_REQUEST_LINE`; unmasked `http1_header_name_is_token` extracted from `parse_header_line` and exported; the partial request-line bound is now exact (max+1 bytes is allowed only when the last byte is CR). request_framing_strict_spec 4/4.
- `rt_vulkan_init` (+ 10 sibling names): `vulkan_backend3d` imported them from `io.vulkan_sffi`, which only imports them from `gpu.engine2d.sffi_vulkan`; they now come from `sffi_vulkan` (layout pinned by the ownership spec is untouched). The spec still has 2 pre-existing failures (`make_bind_font_texture_cmd`, `make_draw_cmd` not found).
- `rt_file_read_bytes`: `os_crypto_ref_helpers` declares its two externs locally (the repo pattern; `sffi.io` never owned them).
- Unmasked and fixed: `file_read_text` via `std.io_runtime` (riscv64_kernel_closure_hygiene_spec -> `io.file_ops`), `simple_web_layout_uses_legacy_widget_chrome` (renderer facade now re-exports it from the foundation).

Rows left (all re-checked, symbol exists nowhere, spec is the only caller):
```
1	generate_k26_soc_top_vexriscv	lib.hardware.fpga_k26.k26_soc_top.{...}	whole VexRiscv K26 top generator missing
```

## Fix direction
For each site, import from the defining module, or add an explicit `export` when the middle module really is the public facade. Flip the default once a full census, including the timed-out directories, is empty.

**Batch 3 follow-up (pre-existing failures, not a regression):** `test/01_unit/lib/hardware/fpga_linux/synthesis_wrapper_vexriscv_spec.spl` gives 11 pass / 5 fail. The 5 failures are AC-3 TCL assertions: `add_files` for `.v`, the VexRiscv filename, `.v` extension, `S_AXI_HP0` enable, `PSU__USE__S_AXI_GP`/HP config. The base commit before batch 3 gives the identical verdict without strict. The `describe` titles name `SynthesisProject add_verilog_sources` / `enable_axi_hp_port`, which exist nowhere. Either implement those generator features or rewrite the spec against `generate_vivado_tcl_rv64`.

**Batch 4 follow-up:** unmasked pre-existing failures are filed in `strict_census_batch4_unmasked_failures_2026-11-27.md`.

## Batch 5 triage (2026-11-28): `DescriptorTable` and `PropertyTrees` fixed 2026-12-05
The only importers of each missing name are specs, and each spec asserts a feature that does not exist, so neither a minimal provider nor an import removal is honest:
- `DescriptorTable` (fixed 2026-12-05): the 3 unported claims (handle resolve, miss coalescing via duplicate planner requests, forged-handle faults) now live in `descriptor_table_spec` (11/11, strict and non-strict) against the fn API, `object_vm_descriptor_spec` is deleted, and `gpu_mmu_spec` no longer names the class; the old spec's entity-handle, read_byte, metadata-size, no-pending-miss and eviction_count claims went with the class, since the fn API has no such surface (it stays unparseable for a pre-existing unterminated docstring and other stale names).
- `GpuCasStore` (FIXED 2026-12-06, no longer a row; owner decision: proceed with best judgment): the journaled on-disk store the specs pinned (`GpuCasStore.create/open` returning `Result`, `put_blob`/`bind`, journal + checkpoint + blob files, `gpu_cas:` error prefix) exists nowhere; the reconciled surface is the in-memory `CasStore` (`write_bytes`/`write_object_bytes`/`read_bytes`/`checkpoint(ObjectSetView)`/`cas_store_recover`), already covered by `cas_store_spec` and by the live `CasStore` scenarios in `gpu_mmu_spec`. `gpu_mmu_store_recovery_spec` is deleted with the phantom surface (same call as `object_vm_descriptor_spec`); in `gpu_mmu_spec` the three dead helpers naming `GpuCasStore`/the undefined `CasBlobId` (`setup_gpu_mmu_store_fixture`, `expect_recovery_result`, `expect_cas_blob_id`, none of them called) are removed. `gpu_mmu_spec` otherwise stays as found: unparseable for its pre-existing unterminated docstring and other stale lane names, which are not this row.
- `NVFS_STREAM_INGEST_PROVIDER_V1` (FIXED 2026-12-06, no longer a row): `NvfsDriver.stream_ingest_{begin,append,finish,abort}_v1` delegate to the bounded DBFS ingest in `db/dbfs_driver/stream_ingest.spl`; `nvfs_streaming_ingest_adapter_spec` (13/13) and `_source_spec` (1/1) pass normally and under `SIMPLE_STRICT_USE=1` (the async `nogc_async_mut/fs_driver/nvfs_driver.spl` facade re-exports the new names). Limits found in review: hex digests must be lower case; on a 512-byte-sector device the single-sector namespace snapshot caps live entries at about 10-15, so the 64-session bound is only reachable on a hosted driver or larger sectors (todo 917: O(n^2) append rebuild; todo 918: missing materializers). Still RED, not part of this row: `nvfs_staged_tree_materializer_v1_contract_spec` (0/4, `@tag:in-development`) pins `src/os/installer/nvfs_staged_tree_materializer_v1.spl` and `dbfs_staged_tree_materializer_v1.spl`, which exist nowhere in the tree, plus `NvfsPublicationStateV1`, `stream_ingest_finish_outcome_v1` and `mkdir_publication_outcome_v1`; that is a separate retained-tree materializer feature.
- `PropertyTrees` (FIXED 2026-12-05, no longer a row): `std.cc.entity.property_tree` now provides `ScrollNode` and `PropertyTrees`/`property_trees_new`. `PropertyTrees` holds arrays of the existing `TransformNode`, `ClipNode` and `EffectNode` (which gained `has_filter: bool = false`) plus `ScrollNode`, and reuses the `aggregator_compose` helpers. `property_tree_spec` passes 13/13 normally and 12/12 under `SIMPLE_STRICT_USE=1` via `run` (`test` itself trips on an unrelated `count_lines_containing` import). Compositor context: `doc/08_tracking/todo/cc_compositor_backend_incomplete_2026-08-09.md`. Low: `render_opt` also exports an unrelated public `PropertyTrees` class, a name collision to resolve separately.
- `generate_k26_soc_top_vexriscv`: a whole missing feature with a single spec caller.
The default stays non-strict; the census is not empty, so it was not re-run.

**Fixed 2026-12-05:** `build_gcm_explicit_nonce_hex` row cleared. `worker_wire` now implements RFC 5288 TLS 1.2 explicit-nonce AES-GCM records (8-byte explicit nonce in the record, plaintext-length AAD, short-record rejection) and `std.http_server.worker` exports `build_gcm_explicit_nonce_hex`/`build_aead_aad_hex`; `tls12_record_spec` gains round-trip and tamper examples. `io/tls.spl` (TLS stream path) still uses the implicit-nonce form; tracked in `doc/08_tracking/bug/db/tls_stream_implicit_nonce_aad_len_interop_2026-12-05.sdn`.

**Fixed 2026-12-05 (`TextBlitCache`):** implemented in `src/lib/gc_async_mut/gpu/engine2d/helpers_text.spl` (hot entry, direct-mapped bucket table, counted scan, bounded replace); `helpers_text_cache_spec` passes 4/4, normally and under `SIMPLE_STRICT_USE=1`; draw_text wiring is todo 914. Not yet wired into backend `draw_text` paths.

**Fixed 2026-12-05 (runner site):** `src/app/test_runner_new/test_runner_single.spl:60` imported `count_lines_containing` and `count_real_examples` from `std.test_runner.test_executor_parsing`, which resolves to the `nogc_async_mut` facade; the defining module (`nogc_sync_mut`) exports both but the facade's re-export list omitted them. Added both to the facade. This had stopped every `SIMPLE_STRICT_USE=1` spec run.
