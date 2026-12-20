# Bug: Per-File Unit Bootstrap Degrades 3 min -> 10+ min, Peaks 7.1-8.2 GiB RSS, and Scans/Rewrites Growing Cache & Queues

- **Date:** 2026-12-02
- **Status:** Diagnosed and fixed (PR targeting `release/1.0.0`)
- **Affected paths:**
  - `src/compiler/80.driver/driver_source_parse_streaming.spl`
  - `src/compiler/80.driver/driver_hir_pipeline_lowering.spl`
  - `src/compiler/80.driver/driver_unit_tldr_imports_v1.spl`
  - `src/compiler/80.driver/driver_aot_native_output.spl`
  - `src/compiler/80.driver/cache/gc/disk_cache_bound_v1.spl`

## Live Evidence (Phase 3-a Self-Hosted Release & Cranelift Builds)

Read-only inspection of `/home/yoon/.simple/prov/linux-release-d6f53351c75/unified-shs-release/phase3-a/cache` and `unified-shs-cranelift/phase3-a/cache` during live Stage 3 compilation (~406 to 459 compiled `.o` modules):

- **Worker RSS & CPU:**
  - Release `--hir-shard=0/1` (`pid 932725`, under `--file-worker=0/1`): `99.4%` CPU, `7,149,308 KiB` (~6.8 GiB / 7.3 GB) RSS prior to first batch claim.
  - Cranelift `--hir-shard=0/1` (`pid 932441`): `98.1%` CPU, `8,212,596 KiB` (~7.8 GiB / 8.4 GB) RSS prior to first batch claim.
  - `.peak_kib` recorded up to `25768252` KiB.
- **Cache/Ledger File Explosion (`cache/hir`, 199 MiB, 8,538 files at ~459 claimed modules):**
  - `658` `*.parser-v4.hir` files in `cache/hir/` vs `459` `.hirkey` files in `queue-652203-0/` (`199` cached `.hir` keys had no `.hirkey` sidecar in the HIR queue!).
  - `1,316` files in `cache/hir/.by-source/` (`658` `.idx` + `658` `.idx.lock`).
  - `3,264` files in `cache/hir/queue-652203-0/` (`918` `.claim`, `459` `.deps`, `36` `.done`, `459` `.hirkey`, `1` `unit_order.idx` 197,264 B, `1` `inventory` n=2305, `459` `.owner-hirkey`, `483` `.pick`, `1` `.pick_cursor`, `459` `.receipt`, `459` `.terminal` plus `owners/` and `owner_picks/`).
  - `1,910` files in `cache/hir/mir-queue-652203-0/` (`1,377` `.claim`, `36` `.done`, `459` `.object`, `459` `.receipt`, `459` `.terminal`, etc.).
  - `cache/build_cache.sdn`: `473,910` bytes (`409` lines / `407` entries) at 407 compiled `.o` files.
- **Per-Batch Latency Progression (`h0` .. `h36`, 12 claims per batch):**
  - `h0` (`06:25:48`): `.pick` -> `first_claim` **29s**, HIR **5s**, MIR **24s**.
  - `h1` (`06:27:48`): `.pick` -> `first_claim` **46s**, HIR **24s**, MIR **26s**.
  - `h28` / `h29` (`07:53` - `08:07`, 14 min): **251** `.parser-v4.hir` files written during a single 12-claim batch (`07:59:33` - `08:05:01`).
  - `h35` (`08:53:58` - `09:03:02`): `.pick` -> `first_claim` **214s (3m 34s)**, HIR **161s (2m 41s)**, MIR **169s (2m 49s)**; **10m 10s** total (including 66s pre-pick spawn/setup).
  - `h36` (release & cranelift): `.pick` -> `first_claim` **268s - 270s (4m 28s - 4m 30s)** while hitting 7.1-8.2 GiB RSS before the first claim.

## Root Causes

1. **Missing `.hirkey` sidecar publication for unclaimed fallback HIR stores (`driver_hir_pipeline_lowering.spl`):**
   - `unit_tldr_plan_v1` falls back to parsing/loading class/struct/const/enum/trait dependencies whenever `hir_shard_key_sidecar_published_v1(queue, src_path)` is false (`class-without-interface-hir` / `decl-without-interface-hir`).
   - Only claimed modules (`lower_streaming_hir_shard_receipt_transaction_v1`) called `hir_shard_key_sidecar_write_v1`. Unclaimed fallback modules lowered/stored into `cache/hir/` (`lower_streaming_surface_source` / `hir_cache_store`) wrote `.parser-v4.hir` files (producing 199 extra `.hir` files beyond the 459 claimed modules) without writing `.hirkey`.
   - Every subsequent 12-module batch continued to see `no-sidecar` and fell back on all ~200+ class/decl imports repeatedly.

2. **Fallback imports under `unit_tldr_on` retained full-body HIR instead of interface-only (`driver_source_parse_streaming.spl`, `driver_hir_pipeline_lowering.spl`):**
   - In `driver_source_parse_streaming.spl`, the `if unit_tldr_on:` branch populated `load_paths` with targets, advice, and all `unit_tldr_plan.parse_paths` without calling `file_worker_unit_keep_full_record_v1(keep_full_paths)`.
   - In `driver_hir_pipeline_lowering.spl`, `file_worker_unit_interface_hir_flag_v1` remained empty unless `SIMPLE_FILE_WORKER_INTERFACE_HIR=1` or `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` was explicitly set.
   - As a result, every unclaimed fallback import (~200+ modules) was loaded/promoted with full function bodies onto the persistent no-GC heap before `first_claim`, causing the 4.5-minute pre-claim stalls and 7.1-8.2 GiB RSS spikes.

3. **Repeated full-program reverse-reference receipt regeneration in every unit batch (`driver_aot_native_output.spl`):**
   - `driver_aot_native_output.spl` only used `build_cache.save_entries()` when `staged_flushing` was true.
   - Unit / MIR-shard workers (`native_mir_shard_queue_v1() != ""` and `native_mir_shard_link_ledger_v1() == ""`) have `staged_flushing == false`, so every 12-module batch ran `build_cache.save()` -> `build_cache_persist(cache, true)` -> full `incremental_reverse_reference_generation_v1` / `macro_rr_inventory_v1` across the entire program even though the final link worker (`native_mir_shard_link_ledger_v1() != ""`) runs `build_cache.save()`.

4. **Recursive `dir_walk` over queue/coordination subdirectories on HIR cache admission (`disk_cache_bound_v1.spl`):**
   - `shard_ledger_queue_dir` places `queue-<pid>-<n>` and `mir-queue-<pid>-<n>` directly inside `cache/hir/`, alongside `.by-source/` and `.used/`.
   - `disk_cache_admit_v1` called `disk_bound_measure_and_reap_v1(dir)` (when `known_total < 0`, i.e., first store in each worker and every 256 stores), which calls `dir_walk(dir)` recursively over all `8,538+` (growing past `20k+`) ledger/index/used files only to ignore coordination subdirectories and measure top-level cache files.

5. **Redundant disk reads and un-deduplicated root scans in `unit_tldr_plan_v1` (`driver_unit_tldr_imports_v1.spl`, `driver_source_parse_streaming.spl`):**
   - `unit_tldr_plan_v1` re-read every picked and visited dependency file with `file_read(src_path)` / `file_exists(src_path)` even when `self.ctx.source_contents_owner` was already loaded in memory, and passed duplicated alias values from `module_paths.values()` into `module_surface_admitted_roots_v1`.

## Fix Summary

1. Publish `.hirkey` sidecars (`hir_shard_key_sidecar_write_v1`) after passing HIR + representation validation whenever a HIR-shard/unit worker hits or stores `hir_stream_key` for a module whose `.hirkey` is not yet published.
2. Record `file_worker_unit_keep_full_record_v1` in the `unit_tldr_on` branch of `driver_source_parse_streaming.spl`, and arm unit interface-only HIR by default for `unit_tldr_imports_enabled_v1()` + `native_file_worker_unit_active_v1()` (unless explicitly disabled with `"0"` or refused by `file_worker_unit_interface_hir_refusal_v1`, e.g. `@no_gc(strict)` or whole-program flat rows).
3. Use `build_cache.save_entries()` for MIR/unit shard workers (`native_mir_shard_queue_v1() != "" and native_mir_shard_link_ledger_v1() == ""`) in `driver_aot_native_output.spl`, reserving full `build_cache.save()` reverse-reference receipt generation for the final link worker (`aot_link_mir_shards_v1`).
4. Make `disk_cache_bound_v1.spl` measure, reap orphans, and sweep flat cache directories via top-level `dir_list_or_empty(dir)` instead of recursive `dir_walk(dir)`, avoiding `queue-*`, `mir-queue-*`, `.by-source`, and `.used` subtree walks.
5. Pass preloaded in-memory source text into `unit_tldr_plan_with_sources_v1` from `driver_source_parse_streaming.spl` and deduplicate `root_candidates`.
