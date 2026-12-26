# P3 remaining work after the 2026-12-01 parallel sweep

Snapshot of release/1.0.0 P3 work that the 2026-12-01 sweep could not close.
Landed in 2026-12-01 sweep: #13212, #13216, #13230, #13249, #13258, #13264, #13280, #13288, #13350, #13386, #13464, #13472, #13476, #13478, #13484, #13488, #13489.
Landed in 2026-12-02 closeout sweep: #13551 (`panel2d` + `wine_process_session`), #13553 (`analysis_single_flight`), #13554 (`task_runner` journal cluster), #13582 (`file_capture`), #13592 (`sffi-v2-authority` 43/44 child guards).
Landed in 2026-12-02 Carbon/Pro-reviewed closeout PRs: #13735 (W1), #13737 (Z1), #13750 (Y1), #13758 (Y2), #13770 (`bodyless-block-parity`), #13773 (`seed-extern-registry`), #13777 (`wsffi` Windows `describe_v1`), #13782 (M6 default flip), #13800 (`file_ops` `_read_no_follow_failure_code` + `CompileContext.logger`), #13801 (`font_registry` + `native_glyph_contract` purity), #13804 (`widget_draw_ir` purity), #13807 (`arrow_primitive_slice` purity), #13811 (`wsffi` Windows `run_v1` + `_dynlib_lifetime_gate_v1`), #13812 (`AttributeStoreV1<i64>` cross-module MIR boxing), #13814 (`window_scene_draw_ir` purity + `SharedWmPixelBufferBackend`).

## Open items

1. ~~**core-lib-purity residue**~~ — **CLOSED (#13801, #13804, #13807, #13814)** (`scripts/check/check-core-lib-purity.shs`).
   The 2026-12-01 gate reported 44 new violations. Lanes A–D (#13464, #13386, #13472, #13476) cut that to 12; the 2026-12-02 sweep (#13551, #13553, #13554, #13582) cleared `task_runner` journal cluster (6 files), `analysis_single_flight.spl`, `file_capture.spl`, `panel2d.spl`, and `wine_process_session.spl`; and the remaining 4 files (`arrow_primitive_slice.spl`, `font_registry.spl`, `widget_draw_ir.spl`, `window_scene_draw_ir.spl`) closed via Carbon/Pro-reviewed PRs (#13807, #13801, #13804, #13814). Post-merge `check-core-lib-purity.shs` at `6e8ae6da390` passes: `selftest: 8 fixture(s) OK`, `core_purity_files_scanned=1666`, `core_purity_baselined=11`, `core_purity_current=11`, `PASS — 1666 file(s) scanned, 0 new, 0 stale`.
   - ~~task_runner journal cluster~~ — **LANDED (#13554)**: all 6 files moved to `src/lib/nogc_sync_mut/task_runner/`, importers repointed, 6 friend helpers kept `fn` + `internal_export`.
   - ~~`common/task_runner/analysis_single_flight.spl`~~ — **LANDED (#13553)**: `exists_fn` DI (`*_with_v1`) with fail-closed defaults + `nogc_sync_mut/task_runner/negative_dependency_fs.spl`.
   - ~~`common/spec/evidence/format/file_capture.spl`~~ — **LANDED (#13582)**: split impure `capture_file`/`file_json_to_evidence` into `nogc_sync_mut/spec/evidence/format/file_capture_io.spl` and repointed 36 test importers.
   - ~~`common/processing/arrow_primitive_slice.spl`~~ — **LANDED (#13807)**: pure `f64_from_bits` default + `decode_f64: fn(u64) -> f64` DI through `arrow_record_batch.spl` / `arrow_owned_stream.spl`, with host `arrow_c_stream.spl` injecting `_decode_exact_f64` (`spl_bits_to_f64`) to keep NaN payloads bit-exact.
   - ~~`common/encoding/font_registry.spl`~~ — **LANDED (#13801)**: split host I/O + env lookups into `src/lib/nogc_sync_mut/encoding/font_registry_io.spl` and `src/lib/nogc_sync_mut/renderdoc/native_glyph_contract_io.spl`, decoupled `common/renderdoc/native_glyph_contract.spl`, updated callers/specs, pruned 5 `private_import_baseline.txt` + 3 `raw_sffi_unsafe_baseline.tsv` rows.
   - ~~`common/ui/widget_draw_ir.spl`~~ — **LANDED (#13804)**: introduced pure `WidgetTextMetrics` DI + `core_widget_text_metrics` fallback, extracted host adapter `src/lib/nogc_sync_mut/ui/widget_draw_ir_font.spl`, updated callers/contracts, pruned 1 `use_target_resolves_baseline.txt` row.
   - ~~`common/ui/window_scene_draw_ir.spl`~~ — **LANDED (#13814)**: added `WidgetTextMetrics` DI + `core_wm_text_metrics`, extracted `shared_wm_pixel_buffer_sffi.spl`, `shared_wm_pixel_buffer.spl`, and `window_scene_draw_ir_font.spl` under `src/lib/nogc_sync_mut/ui/`, updated OS/app callers/contracts, pruned `no_direct_rt_allowlist.txt` (1), `ui_backend_isolation_baseline.txt` (1), `raw_sffi_unsafe_baseline.tsv` (5), `unsafe_call_site_baseline.txt` (1), and `private_import_baseline.txt` (8).
   Gate hole (**CLOSED #13489**): `scripts/check/check-core-lib-purity.shs` now matches `^(export )?use` (selftest 8), and Lanes C/D + #13489 removed the `font_provider`, `fs_module`, and `common/js/node/` re-export shims.
   Moving a file breaks path-keyed rows in `private_import_baseline.txt` and `use_target_resolves_baseline.txt`, and source-reading specs and scripts that hard-code the path. Repoint those in the same change.
2. ~~**seed-extern-registry**~~ — **LANDED (#13773)**: 64 existing runtime externs (60 C-backed under `src/runtime/`, 3 Rust `spl_winit`, 1 `rt_thread_sleep_ms` alias) registered (`runtime_symbols.rs`, `runtime_sffi.rs`, `interpreter_extern/{mod.rs,system.rs,winit_sffi_window.rs}`), 172 stale baseline rows pruned (`0` new, `0` stale); Fable hold lifted via Carbon/Pro review.
3. ~~**bodyless-block-parity**~~ — **LANDED (#13770)**: parser parity verified across Rust (`run`, `SIMPLE_NATIVE_BUILD_RUST=1` Cranelift, `bodyless_condition_block_gate` 5/5) & pure-Simple (`parser_bodyless_block_header_parity_spec.spl` 4/4, `parse_module` probes) for shapes A–D; `check-bodyless-block-parity.shs` non-vacuity hardened (`PASS — 8 case(s) checked, 0 divergent`); 3 unrelated pure-Simple `native-build` blockers (`SCV-E-ADMISSION` on `/tmp`, `_read_no_follow_failure_code` visibility, `BootLogger` vs `Logger` overload ambiguity) documented in `seed_accepts_bodyless_if_native_build_rejects_2026-08-22.md`.
4. **sffi-v2-authority**: 43/44 child guards now PASS individually on Windows; 1/44 (`sffi-unsafe-backlog.shs`) is `linux-only` (times out at >300s / >600s on Windows NTFS due to full-tree `find`+`xargs` across 48,953 `.spl` files inside `sffi-contract-inventory.shs` and `sffi-unsafe-backlog.shs`; `--rev` extraction lacks `.git`).
   Correction 2026-12-03: `sffi-unsafe-backlog.shs` is not only a Windows timeout. Run to completion on Windows against the committed release tree (`check-sffi-v2-authority.shs --rev origin/release/1.0.0`), it FAILS on a real ratchet in its dependency `sffi-contract-inventory.shs`: `source_variants=414/399 migration=4163/3546`. The limits were frozen 2026-08-21 (`b336abce59a`, `030a9bb1e6c`). Since then, 15 symbols have gained differently-typed duplicate extern declarations across files (e.g. `rt_actor_spawn`, `rt_array_bytes_basis_len/ptr`, `rt_arm_smf_elf_stub_size`), and declarations needing migration grew by 617. Do not raise the limits. Unify each symbol on one canonical declaration (import it instead of redeclaring), then migrate declarations to v2 contracts. This needs several lanes.
   Progress 2026-12-06 (**batch 1, #14781**, lane p3-k3): 6 symbols unified (`rt_io_file_read`, `rt_file_list_dir`, `rt_file_mmap_read_text`, `rt_base64url_encode`, `rt_io_file_write_all`, `rt_hostname`) — scoped per-symbol inventory `sigs=2 -> 1` each, expected `source_variants 414 -> 408`; `extern_return_shape`, `non_optional_nil_return_classa`, `private_import`, and `raw_sffi_unsafe` baselines all shrink-only; witnesses `base64url_crosslang_spec` 11/11 and `hir_cache_concurrent_store_spec` 1/1 on the Windows carbon seed. Remaining ~9 duplicate symbols (incl. `rt_actor_spawn`, `rt_array_bytes_basis_len/ptr`, `rt_arm_smf_elf_stub_size`) are batch 2+.
   Progress 2026-12-06 (**batch 2**, lane p3-k1): 5 more symbols unified (`rt_cli_run_tests`, `rt_vulkan_copy_to_buffer_array`, `rt_file_write_bytes_array`, `rt_glfw_present_argb`, `rt_rocm_launch_kernel`) — scoped source-only inventory (`SFFI_SOURCE_ONLY=1` + `SFFI_SOURCE_FILE_LIST`, the fast path that skips the tree-wide backing census) over all 164 declaring/referencing files: `sigs=2 -> 1` each (`rt_file_write_bytes_array` 3 decls -> 1 via the canonical generic + tagged facade import), every declaration `@unsafe`-tagged and contract-documented, so all 5 land in `evidence_required` and `migration_required` does not move; expected `source_variants 408 -> 403` against the frozen 399. Canonical types verified against `src/runtime` C sources and `RuntimeFuncSpec` (`rt_cli_run_tests` I8 flags, `rt_vulkan_copy_to_buffer_array` i64 status, `rt_rocm_launch_kernel` array-handle args per `rt_array_len_safe`, `rt_glfw_present_argb` `[u32]` per the production owner). `raw_sffi_unsafe` baseline pruned 8 rows (2 made stale by these tags + 6 pre-existing stale same-symbol rows). Re-triage of the 2026-12-03 candidate set against the current tree: 8 symbols were already unified by the sffi-remaining contract work (`rt_serial_open/read`, `rt_utf8_validate`, `rt_mem_write_u8`, `rt_random_getstate/setstate`, `rt_cuda_event_create`, `rt_cuda_stream_create`, `rt_array_bytes_basis_ptr`); the remaining variants are classified — seed-std duals needing a Rust seed lane (`rt_actor_spawn`, `rt_array_sort`, `rt_random_seed`, `rt_timestamp_get_microsecond`, `rt_mutex_free`, `rt_thread_local_get/set`), deliberate raw-ABI probes/fixtures (`rt_array_bytes_basis_len`, `rt_array_extend_i64`, `rt_typed_words_u64_at/set`, `rt_gui_get_glyph_8x16`, `rt_metal_buffer_download` — the last also has a stale raw-pointer perf proof needing macOS), platform-split (`rt_arm_smf_elf_stub_size`), layer-split noalloc-core vs lib facade (`rt_string_char_at`), providerless (`rt_tcp_connect`), and win32 probe title-marshal (`rt_win32_window_new`). Witnesses: `io_wordfreq_terminal_perf_spec` 6/6, `glfw_registration_spec` 4/4 (probe still deliberately refused), `devhub1_oss_interop_spec` 17/17 skipped (crypto gate; base A/B identical), seed `check` clean on the 4 type-changed files.
   Verdict 2026-12-06 (**batch 3**, lane p3-k1, analysis-only): the surgical-unification seam is EXHAUSTED at expected `source_variants ~402`. The full remaining variant space was mined (two-decl `rt_*`/non-`rt_*` plus all 287 `decls>2` symbols; scoped source-only inventory over the 98-file libc-family declaring set) and every remaining symbol is one of six non-surgical classes: (1) seed-std duals needing a Rust seed lane (`rt_actor_spawn`, `rt_array_sort`, `rt_random_seed`, `rt_timestamp_get_microsecond`, `rt_mutex_free`, `rt_thread_local_get/set`, `rt_actor_recv`, `free`'s odd decl, the ~20-symbol `native_*` family, `monoio_tcp_*`, `__rt_hashset_/btreeset_/hashmap_*`, `async_yield`, `sqrt`, `spl_wffi_try_call_i64_out`); (2) arch/platform splits correct by design (`rt_arm_smf_elf_stub_size`, `bm_*` i64/i32); (3) DELIBERATE camp splits — noalloc-core raw `i64` vs hosted-lib POSIX/`size_t`-true — where both camps are internally consistent and the "odd" camp is often the C-truthful one: `malloc` (`path_identity_abi.spl` `(size: u64)` with all consumers casting `as u64` vs 14× `(size: i64)`), `getpid` (`core_process.spl` `-> i64` vs 7× `-> i32` incl. 5 deliberate lint-collision fixtures), `close`/`closedir`/`lseek`/`fchmod`/`fcntl`/`fsync`/`socket`/`connect`/`mmap`/`memset`/`memcmp` (core_* vs lib/io `*_abi_v1` camps); (4) deliberate probes/fixtures (`rt_array_bytes_basis_len`, `rt_array_extend_i64`, `rt_typed_words_u64_at/set`, `rt_gui_get_glyph_8x16`, `rt_metal_buffer_download`, extern-name-collision lint fixtures); (5) homonymous distinct functions (`json_parse`: compiler `Result<JsonValue, text>` vs ffi_gen template `Result<Value, text>`); (6) providerless (`rt_tcp_connect`). Closing the last ~3 to the frozen 399 needs an OWNER RULING: either pick the canonical libc camp convention (POSIX-true i32/u64 vs noalloc raw i64) and fund the wide coordinated refactor, or exempt the deliberate camp-split class in the inventory (gate change — currently forbidden), or land the seed-std edits from a cargo-capable lane. Do NOT re-mine these symbols in future sweep lanes; the per-family hash evidence is in this lane's scoped inventory dumps.
   Fixed 13 stale/fork-heavy `.shs` guards (0 `seed-blocked`, 0 remaining `.spl` defects):
   - `backend-exhaustiveness-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`f6e5b673051`).
   - `bootstrap-main-sffi-authority.shs`: `rt_native_build` removed for pure compiler lineage (`20a103ecbe95`).
   - `bootstrap-probe-args-sffi-authority.shs`: `rt_get_args` -> `[text]?` (`f6e5b673051`).
   - `compiler-cache-lease-sffi-authority.shs`: 6 -> 7 raw-owner `unsafe(ffi)` blocks (`lease_dir_exists_raw`, `8e7e147fb79`).
   - `dashboard-remote-collector-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `dashboard-schedule-collector-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `engine-math2d-sffi-authority.shs`: `math3d.spl` 1 -> 3 `rt_math_*` externs/calls (`5e6101a56f2`).
   - `io-sffi-authority.shs`: replaced 70-grep loop + `sed` `_trim` with single-pass `awk` + POSIX trim (307s timeout -> 34s) and updated counts after `io_runtime` consolidation (`35/36/27/18`, `31/4/0` providers).
   - `lint-cross-ref-sffi-authority.shs`: `dir_list` -> `dir_list_or_empty` (`eaa5bf5f190`).
   - `play-session-store-sffi-authority.shs`: `rt_file_read_text` replaced by `std.io_runtime.{file_read}` (`578f255f228`).
   - `portal-template-sffi-authority.shs`: `rt_file_read_text` -> `text?` (`c74a8a2026f`).
   - `test-runner-single-sffi-authority.shs`: gated calls `10/1` -> `12/3` with total call-site ceilings (`9a2b898be64`, `fc256d936b6`).
   - `time-utils-sffi-authority.shs`: `raw_calls` `6` -> `7` after `timestamp_now()` (`ae2838529da`).

   | # | Guard (`scripts/audit/...`) | Before | After | Classification / Notes |
   |---|-----------------------------|--------|-------|------------------------|
   | 01 | `app-check-sffi-authority.shs` | PASS (29s) | PASS | unchanged |
   | 02 | `app-io-hub-sffi-authority.shs` | PASS (60s) | PASS | unchanged |
   | 03 | `backend-compile-c-sffi-authority.shs` | PASS (35s) | PASS | unchanged |
   | 04 | `backend-exhaustiveness-sffi-authority.shs` | FAIL(1) (20s) | PASS (14s) | fixed (`-> text?`) |
   | 05 | `bench-report-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 06 | `bootstrap-main-sffi-authority.shs` | FAIL(1) (17s) | PASS (12s) | fixed (`rt_native_build` removed) |
   | 07 | `bootstrap-probe-args-sffi-authority.shs` | FAIL(1) (19s) | PASS (8s) | fixed (`-> [text]?`) |
   | 08 | `compiler-cache-admission-sffi-authority.shs` | PASS (28s) | PASS | unchanged |
   | 09 | `compiler-cache-cas-store-sffi-authority.shs` | PASS (34s) | PASS | unchanged |
   | 10 | `compiler-cache-fast-gc-sffi-authority.shs` | PASS (50s) | PASS | unchanged |
   | 11 | `compiler-cache-lease-sffi-authority.shs` | FAIL(1) (20s) | PASS (9s) | fixed (6 -> 7 raw owners) |
   | 12 | `compiler-cache-mark-sweep-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 13 | `dashboard-remote-collector-sffi-authority.shs` | FAIL(1) (27s) | PASS (9s) | fixed (`-> text?`) |
   | 14 | `dashboard-schedule-collector-sffi-authority.shs` | FAIL(1) (28s) | PASS (7s) | fixed (`-> text?`) |
   | 15 | `dashboard-scheduler-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
   | 16 | `dashboard-stats-clock-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
   | 17 | `engine-math2d-sffi-authority.shs` | FAIL(1) (22s) | PASS (8s) | fixed (`math3d` 1 -> 3) |
   | 18 | `gpu-engine3d-math-sffi-authority.shs` | PASS (20s) | PASS | unchanged |
   | 19 | `interpreter-env-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 20 | `interpreter-error-sffi-authority.shs` | PASS (19s) | PASS | unchanged |
   | 21 | `interpreter-eval-ast-sffi-authority.shs` | PASS (19s) | PASS | unchanged |
   | 22 | `io-sffi-authority.shs` | TIMEOUT (307s) | PASS (34s) | fixed (awk/trim + drift) |
   | 23 | `jwt-clock-sffi-authority.shs` | PASS (47s) | PASS | unchanged |
   | 24 | `legacy-actor-hook-sffi-authority.shs` | PASS (31s) | PASS | unchanged |
   | 25 | `lint-cross-ref-sffi-authority.shs` | FAIL(1) (22s) | PASS (15s) | fixed (`dir_list_or_empty`) |
   | 26 | `log-sffi-authority.shs` | PASS (54s) | PASS | unchanged |
   | 27 | `parse-probe-all-sffi-authority.shs` | PASS (26s) | PASS | unchanged |
   | 28 | `play-session-store-sffi-authority.shs` | FAIL(1) (41s) | PASS (8s) | fixed (`std.io_runtime.{file_read}`) |
   | 29 | `portal-server-sffi-authority.shs` | PASS (57s) | PASS | unchanged |
   | 30 | `portal-template-sffi-authority.shs` | FAIL(1) (21s) | PASS (6s) | fixed (`-> text?`) |
   | 31 | `redis-clock-sffi-authority.shs` | PASS (36s) | PASS | unchanged |
   | 32 | `rt-time-contract.shs` | PASS (270s) | PASS | unchanged |
   | 33 | `scalar-math-sffi-authority.shs` | PASS (81s) | PASS | unchanged |
   | 34 | `sffi-unsafe-backlog.shs` | TIMEOUT (322s/>600s) | TIMEOUT | `linux-only` (48,953-file Windows NTFS walk) |
   | 35 | `simd-text-sffi-authority.shs` | PASS (55s) | PASS | unchanged |
   | 36 | `ssh-gcm-sffi-v2-authority.shs` | PASS (128s) | PASS | unchanged |
   | 37 | `ssh-unbacked-sffi-authority.shs` | PASS (38s) | PASS | unchanged |
   | 38 | `test-codegen-quick-sffi-authority.shs` | PASS (42s) | PASS | unchanged |
   | 39 | `test-runner-single-sffi-authority.shs` | FAIL(1) (29s) | PASS (7s) | fixed (`10/1` -> `12/3`) |
   | 40 | `tiered-jit-clock-sffi-authority.shs` | PASS (43s) | PASS | unchanged |
   | 41 | `time-utils-sffi-authority.shs` | FAIL(1) (23s) | PASS (9s) | fixed (`raw_calls` `6` -> `7`) |
   | 42 | `tls-oidc-clock-sffi-authority.shs` | PASS (44s) | PASS | unchanged |
   | 43 | `torch-dyn-sffi-authority.shs` | PASS (39s) | PASS | unchanged |
   | 44 | `wm-lane-boundary-sffi-authority.shs` | PASS (22s) | PASS | unchanged |
5. ~~**Held seed commits**~~ — **LANDED** (core held seed commits/PRs after Carbon/Pro review): `#12538`, `#12572`, `#12573` previously merged, plus `#13735` (W1), `#13737` (Z1), `#13750` (Y1), `#13758` (Y2), `#13777` (`wsffi` Windows `describe_v1`), `#13782` (M6 default flip), `#13800` (`_read_no_follow_failure_code` + `Logger`), `#13811` (`wsffi` Windows `run_v1` + `_dynlib_lifetime_gate_v1`, `dynamic_loader_spec` 7/7), `#13812` (`AttributeStoreV1<i64>` cross-module Cranelift boxing), and rebuilt local Windows seed `C:/dev/keep/seeds/simple-local-20261202-carbon.exe` (`SEED_REV=845c6d5818433931f5e960eb0a1255fa338fef61`, `70,977,536` B, SHA-256 `5F87D7F1B667CCF2A32DBF80C9D34DF000AB4C0ECBB3F8F250ADF6E7266A5C78`); `p3-x3` ledger `#12844` merged; only optional diagnostic tracer `a5560d8a016` (`SIMPLE_TRACE_IMPORT_LOAD`, reverted in `5685d3801bd` prior to `#12844`) remains unmerged on `work/p3-x3-20261129` (`windows_mcp_native_build_blocked_at_hir_entry_2026-09-01.md:225`). `use lazy` JIT-lane deferral (`seed_use_lazy_loads_eagerly_2026-11-29.md`) audited and deferred as a 4-layer cross-crate HIR/MIR/JIT-linker/runtime-bridge effort.
6. **Strict `use` default**: the census stands at 31.
   All remaining files are owner, deleted-API, CSS or no-definition cases. Owner decision: flip the default only when the census reaches 0.
7. ~~**CSS/HTML/browser work**~~ — **RESUMED (2026-12-26 owner ruling)**: the earlier postponement is lifted and todo 533 is closed under `crit_533_owner_resume_decision`. Ten of the 11 ledger bugs are closed; `wm_scene_web_lane_layout_scrambled_2026-07-03` remains independently `verification_pending` for Stage-4 native verification. See `doc/08_tracking/evidence/todo_533_owner_resume_2026-12-26.md`.
8. ~~**MCP CLI passthrough argv conversion**~~ — **LANDED (#13179 + #13484)**: `src/app/mcp/cli_passthrough.spl` uses `mcp_run_argv`, contract spec `mcp_cli_argv_passthrough_contract_spec.spl` (7/7) landed in #13484, bug `mcp_app_vcs_tools_shell_injection_2026-12-01.md` is `fixed-verified`, and `todo_db.sdn` row 534 is `closed`.

## Addendum 2026-12-06 (lane p3-k1, Kimi) — sweep continuation after the Claude session's spend-limit stop

The p3_open list (32 bug docs, Claude scratchpad 2026-12-06 06:58) was
re-triaged against tip `fa08a6360c9`. Actions landed:

- **PR #14664**: `activation_hook_builtin_registry_unreachable_2026-11-15`
  CLOSED (activation_hook_spec 11/11 on tip); `app_mcp_bugdb_resource_unloadable_2026-11-15`
  CLOSED (bugdb_resource_loads_spec 2/2); `caret_launcher_ignores_caret_entry_2026-11-14`
  header aligned to its 2026-11-29 shard closure;
  `seed_byte_len_on_nested_slice_call_not_found_2026-11-12` corrected to
  **partially fixed, open** — the p3d triage probe was ASCII-only; the
  original multibyte repro still fails inside a spec `it` block (plain `run`
  works; matrix in the doc addendum). New spec
  `test/01_unit/compiler/interpreter/nested_str_call_byte_len_spec.spl`
  pins the fixed ASCII chained dispatch (3/3).
- **PR #14681**: `child_cwd_drive_root_bare_drive_2026-12-06` (the deferred
  "child_cwd_spec C:/ root bug") FIXED — drive-root project resolved to the
  drive-relative bare `Q:`; parent walk now returns `X:/`; pinned by a new
  `child_cwd_spec` example (9/9) + subst-drive before/after matrix in the doc.

Re-triage verdicts for the rest of p3_open (no code change this lane):

- **Rust-seed-blocked** (need cargo build, out of pure-Simple lane scope):
  `coverage_probe_plan_skips_struct_method_decisions_2026-08-15`,
  `interpreter_it_block_dict_index_assign_not_persisted_2026-10-25`,
  `provable_class_rejection_rejects_tier_shim_structs_2026-11-28`,
  `worker_thread_panic_escapes_spec_catch_panic_2026-12-01`,
  `seed_spl_pat_001_location_names_importer_file_2026-11-13`,
  `seed_rust_build_not_reproducible_2026-11-02`, and the multibyte residual of
  `seed_byte_len_on_nested_slice_call_not_found_2026-11-12`.
- **lint_forced_jit_clean_target_unwrap_none_2026-11-27**: one symptom of the
  known-wrong lint JIT lane (driver pins lint to the interpreter,
  `lint-jit-parity-unproven`, see lint_jit_segv_text_as_string_array_2026-10-10).
  Fixing the unwrap in `entry_and_fixes.spl` cannot meet the acceptance
  (byte-identical diagnostics) while the lane miscompiles
  `_collect_indexed_call_replacements`; treat as part of the lint-JIT parity
  effort, not a point fix.
- **Host/tool-blocked**: baremetal_* (QEMU/board lanes),
  cuda_* / ide_cuda_* (CUDA host), linux_riscv32_hosted_unsupported,
  runtime_process_pin_dynamic_elf (Linux), engine2d/interp perf pair
  (perf isolation), lcd_text_hinted_at_dpr2_dpr3 (needs Chrome-parity
  harness), string_interp_malformed_brace (18k-site codemod needs a frozen
  lane), set_literal_s_brace (feature gap).
- **Already closed upstream**: `jit_block_use_same_name_class_segv_2026-11-27`,
  `rt_interp_cstr_built_name_unterminated_runtime_path_2026-11-26`,
  `untagged_specs_for_unbuilt_features_2026-09-20`,
  `engine2d_vulkan_software_showcase_frame_divergence_2026-07-02`
  (not reproducible note).

Open pure-Simple work carried forward:

1. `mir_unit_ordering_non_i64_units_2026-11-30` — extend the same-unit
   ordering lowering (`expr_dispatch.spl:7932-7970`,
   `binary_operand_i64_unit_symbol_v1` is i64-only) to float-backed and
   narrow-int units. Needs width/signedness-correct payload loads and a
   float compare path plus native-tier verification; the refusal is
   fail-closed and spec-pinned, so scope it as its own lane.
2. **Strict `use` default**: the census stands at 31 (item 6 above, 2026-12-01;
   down from 55 at the 2026-11-30 p3-y3 re-run). Remaining files are
   owner-decision, deleted-API, CSS (postponed), or no-definition cases —
   no mechanical repoints left; 2 stale-probe deletions are an owner call.
3. **sffi-v2-authority** duplicate-extern unification (item 4 above):
   batch 1 landed 2026-12-06 (#14781, 6 symbols, `source_variants` 414 -> 408
   expected); batch 2 landed 2026-12-06 (#14857, 5 symbols, -> 403 expected);
   batch 3 (2026-12-06, analysis-only) found the surgical seam EXHAUSTED at
   ~402 — the rest needs an owner ruling (libc camp convention), a gate
   exemption, or seed-std edits; see the item-4 batch-3 verdict before
   opening any new unification lane. Batch 4 (2026-12-06, #14905) opened the
   SECOND counter: 4 unified symbols migrated `migration_required ->
   evidence_required` via @unsafe tags + unsafe-wraps + truthful contract
   notes (`rt_serial_open/read`, `rt_cuda_event_create`,
   `rt_cuda_stream_create`), `migration` 4163 -> 4159 expected; baseline
   pruned 5 rows. The same tag+contract pattern applies to the remaining
   `migration_required` backlog (617 over the frozen 3546) in future lanes.
   Batch 5 (2026-12-06, #14930) scaled the pattern's cheapest form: 35
   already-tagged `sffi/cli.spl` externs gained truthful contract notes only
   (33 uniform exit-status handlers + 2 `(bool, text)` compile twins),
   `migration` 4159 -> 4124 expected; 35 pre-existing stale baseline rows
   pruned. Mining: 368 tagged-but-contract-missing single-decl symbols sit
   in the scoped candidate set (`sffi_vulkan` 96, `simd` 47, `simple_glfw`
   37, `cuda/sffi` 33, `rocm_sffi` 16, `metal_lane_session` 13, `ffi_rocm`
   8) for future note-only batches; 30 more are in seed-std files (Rust
   lane). Batches 6–7 (2026-12-07, #14941, #14948) continued the note-only
   pattern: 33 `cuda/sffi.spl` externs (`migration` 4124 -> 4089 expected;
   no baseline rows for that file) and 47 `simd.spl` externs (`migration`
   4089 -> 4042 expected; 47 stale rows pruned, 11429 -> 11382) — contracts
   verified per family against the Rust twins before writing (cuda negative
   -means-failed convention; simd total-vector / ISA-probe / tier-0-8
   families). Remaining note-only clusters in the scoped set: `sffi_vulkan`
   96 (mixed shapes — the bool family is uniform, the i64 handle/status
   ones need per-symbol semantics), `simple_glfw` 37, `rocm_sffi` 16,
   `metal_lane_session` 13, `ffi_rocm` 8. Batch 8 (2026-12-07, #14954)
   cleared those three small GPU clusters (37 symbols; `migration` 4042 ->
   4005 expected; 37 stale rows pruned, 11382 -> 11345) with per-twin
   verified phrases (rocm 0-means-failed handles / false-means-failed bool
   / engine2d negative-means-failed; metal 0-means-failed-or-unavailable /
   empty-means-unavailable text). Remaining in the scoped set:
   `simple_glfw` 37 (FOUR conventions — WINDOW_STATUS enum 0=OK with
   POSITIVE error codes, window handles, void terminate, static event
   text) and `sffi_vulkan` 96 (mixed bool/i64/[u8] shapes) — both need a
   per-symbol semantics pass, not uniform family notes. Batch 9
   (2026-12-07, #14962) cleared `simple_glfw` (37 symbols, FOUR verified
   conventions — init 1/0, create 0-failed, pop-returns-event-KIND,
   WINDOW_STATUS positive-refusal window ops, should_close -1-invalid,
   per-window 0-when-invalid, event-record fields, non-negative counts;
   `migration` 4005 -> 3968 expected; 37 stale rows pruned, 11345 -> 11308).
   Batch 10 (2026-12-07, #14967) took the cleanly-verifying vulkan slice
   (33 bool on strict 0/1 twins + 7 text empty-means-unavailable;
   `migration` 3968 -> 3928 expected; no baseline rows for that file).
   Remaining in the scoped set: ~56 `sffi_vulkan` i64/bytes symbols holding
   THREE different numeric conventions (handle-0-failed, truthy-1-success,
   counts where 0 is valid — async-session family, raw copy/status ops,
   init/present/submit, creators, counts/identity hashes) — batch 11 needs
   a per-subfamily pass against the vulkan_graphics_runtime_*.rs twins.
   Batch 11 (2026-12-07, #14974) did that pass and COMPLETED the
   single-declaration contract-missing-only seam mined in batch 5 (368
   symbols total across batches 5-11): 45 -> evidence_required, and
   `rt_vulkan_async_session_receipt` -> evidence_claim_unverified (its own
   NAME matches the inventory evidence regex — unavoidable, still out of
   migration_required); `migration` 3928 -> 3882 expected. Subfamily
   conventions verified per twin (init/present 1-success, checksums/export
   fds negative-failed, async value-getters 0-invalid-OR-genuinely-zero,
   bytes empty-failed, everything else 0-failed per the set_error idiom).
   Remaining in the scoped set: 199 `migration_required` rows in OTHER
   classes (multi-declaration symbols, untagged decls needing tag+wrap) and
   65 `source_signature_variants` rows (the batch-3 non-surgical classes);
   beyond the scoped set, the wider backlog needs fresh/widened scoped
   inventories.
   Correction 2026-12-07 (post-batch-11 mining): the "seam complete" claim
   above covers only the 8 NAMED clusters (295 of the 368 mined symbols).
   The remaining 199 migration rows decompose as: 93 single-decl tagged
   contract-missing TAIL symbols — the same note-only recipe applies, in
   `core_array_ops` 27, `core_string` 22, `sffi/concurrent` 22,
   `concurrent_wrappers_spec` 22, `core_array` 19, `metal_sffi` 13 and
   smaller files (CAVEAT: skip `simple_core_packed_bytes_native.spl`'s 15 —
   the deliberate raw-ABI production-owner probe whose spec pins
   disassembly/line shapes; and 25+11 sit in seed-std alloc/synchronization
   = Rust lane); 45 dual-decl with one untagged (batch-4 tag+wrap+notes
   pattern); 21 dual-decl tagged (notes on both); ~40 in smaller multi-decl
   classes. Batch 12 = the 93-symbol tail; batch 13 = the 45+21 dual-decl
   classes. Batch 12a (2026-12-07, #14979) cleared the GPU cluster of the
   tail (27 symbols: the 10 vulkan leftovers batch 11's target derivation
   dropped via a `grep -v -f` substring collision — no wrong edits — plus
   gpu_solver 6, backend_dispatch 6, metal_sffi 5); `migration` 3882 ->
   3855 expected; 8 stale rows pruned. Batch 12b = the core/runtime cluster
   (~24: `core_array_ops`/`core_array`/`core_string`/`core_thread` —
   in-file owner verification — `time_utils`, `thread_local`); batch 12c =
   the misc cluster (~11: `file_bytes`, `asm_constraints`, spec/fixture/
   compiler singles); batch 13 = the dual-decl classes (45 one-untagged +
   21 tagged). Batch 12b (2026-12-07, #14985) cleared the core/runtime
   cluster (24 symbols, in-file owner verification: array_reserve 1/0 at
   core_array.spl:936, rt_native_eq 1/0 at core_string.spl:1549, scope
   readers mechanism-true fuel phrasing, progress-TLS 0-when-unset,
   usleep POSIX, exit never-returns); `migration` 3855 -> 3831 expected;
   9 stale rows pruned (11300 -> 11291). Only batch 12c (~11 misc:
   `file_bytes` 3, `asm_constraints` 3, spec/fixture/compiler singles)
   remains of the 93-tail before batch 13. Batch 12c (2026-12-07, #14995)
   cleared it (11 symbols: string-builder family, coff baseline, actor
   try_send, io_file_write POSIX, file_bytes validate/atomic/under-root —
   the three generic `<D>` decls and one multiline `@unsafe(` needed direct
   edits; spec math twins); `migration` 3831 -> 3820 expected; no baseline
   overlap. Post-batch inventory confirms the scoped set now holds exactly
   31 single-decl contract-missing rows = the 30 seed-std + 1 probe
   exclusions, so THE 93-TAIL IS COMPLETE. Next: batch 13 (dual-decl: 45
   one-untagged via the batch-4 tag+wrap pattern, 21 tagged needing notes
   on both decls), then the out-of-scope classes and fresh scoped
   inventories for the wider backlog. Batch 13a (2026-12-07, #15000)
   cleared the tagged dual-decl class: 21 symbols, BOTH declaration sites
   annotated (42 sites, 14 files; core array/value helpers, cuda status,
   rocm family with device_count's honest 0-when-none, dl family, raw/
   trampoline siblings); `migration` 3820 -> 3799 expected; 22 stale rows
   pruned (11291 -> 11269). Batch 13b remains: the 45 one-untagged dual
   symbols (batch-4 tag + unsafe-wrap + notes on both) — the last
   scoped-set class with a proven recipe. Batch 13b-i (2026-12-07, #15004)
   took the small-file cluster (8 symbols): 4 with editable partners
   reached evidence_required (`rt_array_data_ptr`, `rt_serial_write` —
   neutral short-or-negative phrase covering the two files' conflicting
   0/-1 docs — `rt_cuda_module_get_function`,
   `rt_vulkan_compile_spirv_array`); 4 seed-std-paired
   (`rt_string_len`/ends_with/starts_with, `rt_thread_local_free`) got the
   editable side tagged+wrapped+noted (unsafe_missing 1 -> 0; state stays
   migration_required until a Rust lane notes the seed partner — a new
   recorded Rust-lane item). 3 stale rows pruned (11269 -> 11266);
   `migration` 3799 -> 3795 expected. Remaining in the 45-class:
   `concurrent_wrappers_spec` 16 (spec-internal wraps),
   `cuda_native_profile` 8 (batch-4 pattern), `metal_readback_proof_spec`
   8 (macOS-verify lane), packed-bytes probe 5 (excluded). Batch 13b-ii
   (2026-12-07, #15008) cleared `cuda_native_profile` (8 symbols, 12 wraps;
   usage/twin-verified contracts — note `rt_cuda_init` is 0-SUCCESS here,
   unlike the glfw 1-success init; `ctx_set_current`/`event_destroy`
   negative-failure per twins); `migration` 3795 -> 3787 expected; the 8
   newly-stale rows pruned (11266 -> 11258); spec witness 8/14
   SPEC_FAILURES_IDENTICAL vs base. Remaining in the 45-class:
   `concurrent_wrappers_spec` 16 (spec-internal wraps) and the two
   exclusions above; then the ~40 smaller multi-decl classes. Batch 13b-iii
   (2026-12-07, #15011) cleared `concurrent_wrappers_spec` (the 16-symbol
   atomic bool/int family: tags + 50 spec call-site wraps incl. 8 hoists
   out of `expect(...)` args + 16 partner notes in `sffi/concurrent.spl`);
   `migration` 3787 -> 3771 expected; 32 stale baseline rows pruned
   (11258 -> 11226); the spec runs 40/41 identically on edited and base.
   THE WORKABLE 45-CLASS IS COMPLETE — remaining are the two exclusions
   (`metal_readback_proof_spec` 8 macOS lane, packed-bytes probe 5) and the
   4 seed-paired half-migrations (Rust lane). Next: the ~40 smaller
   multi-decl classes, then fresh scoped inventories for the wider backlog.
   Batch 14 (2026-12-07, #15014) took the tractable slice of those classes
   (11 symbols: malloc/realloc/memcpy notes at 2 sites each,
   rt_value_as_int, signed_integer_is_valid ×3, the last untagged serial
   close/flush/set_timeout tags + 3 wraps, the io_wordfreq perf-spec
   mmap/tcp tags + 5 wraps); `migration` 3771 -> 3760 expected; 3 stale
   rows pruned (11226 -> 11223); perf spec 6/6 identical edited-vs-base.
   Honest skips recorded: `rt_simple_core_transient_note` (semantics
   unverified), `rt_array_bytes_basis_ptr` (probe-file decl), 5
   seed-side-cm1 (Rust lane). What remains in the scoped set is now ONLY:
   the exclusions (30 seed-std single-decl + probe + metal proof 8 +
   basis_ptr), the Rust-lane seed-side phrases, `transient_note`
   (needs owner semantics), and the ~15 heavily-untagged multi-decl rows
   (4d3u/3d1u classes) for a future tag+wrap batch. Batch 15 (2026-12-07,
   #15017) took the last 3 workable light symbols (`rt_string_builder_len`
   and `rt_time_now_nanos` -> evidence_required; `rt_thread_local_new`
   half-migrated, seed partner); `migration` 3760 -> 3758 expected; 7 of
   the 12 light symbols turned out exclusion-bound (probe x6, metal proof
   x1). THE SCOPED SET'S REMAINDER IS NOW EXACTLY: the standing exclusions,
   the Rust-lane items (seed-side phrases x5, seed-std duals), the owner
   item (`transient_note` semantics), and the HEAVY per-family lanes
   (`rt_file_read_text` 10 untagged decls, `rt_alloc`/`rt_env_get` 7-decl,
   `rt_file_read_bytes` 5, `rt_thread_*` family, `rt_channel_is_closed`,
   `calloc`/`free`) — each a multi-file tag+wrap campaign of its own.
   Batch 16a (2026-12-07, #15019) opened the `rt_file_read_text` lane: 5 of
   its 10 files tagged+wrapped (`unsafe_missing` 10 -> 5; the symbol
   completes in 16b/16c — the remaining 5 spec decls carry ~41 call sites:
   `actor_runtime_abi_contract` 7, `runtime_timestamp_owner_source` 7,
   `stage4_final_symbol_closure` ~9, `exec_memory_wx_lifecycle` ~11,
   `simpleos_freestanding_array_sort_provider` ~6). Mining correction:
   `calloc`/`free` are probe-bound (their one untagged decl is in the
   packed-bytes probe) — exclusions alongside `rt_array_bytes_basis_ptr`.
   Batch 16b (2026-12-07, #15022) COMPLETED the `rt_file_read_text` family
   (last 5 spec decls tagged, 39 wraps incl. one for-in-lines hoist and one
   manual multiline wrap caught by the straggler check): um 5 -> 0,
   `migration_required -> evidence_required`; `migration` 3758 -> 3757
   expected; baseline -2 (11220 -> 11218). Remaining heavy lanes:
   `rt_alloc`/`rt_env_get` (7-decl), `rt_file_read_bytes` (5), the
   `rt_thread_*` family, `rt_channel_is_closed`. Batch 17 (2026-12-07,
   #15024) COMPLETED `rt_env_get` (4 decls tagged, all 31 call sites
   wrapped across 4 files — incl. the parenthesized-chain and
   if-condition forms in `llvm_backend_tools` via hoist-and-rebind);
   um 4 -> 0, `migration_required -> evidence_required`; `migration`
   3757 -> 3756 expected; baseline -3 (11218 -> 11215). Remaining heavy
   lanes: `rt_alloc` (7-decl, 4 untagged, 7 contract-missing),
   `rt_file_read_bytes` (5 untagged), the `rt_thread_*` family,
   `rt_channel_is_closed`. Batch 18 (2026-12-07, #15029) COMPLETED
   `rt_file_read_bytes` (5 decls tagged, 6 wraps; the llvm_backend grep
   straggler is an LLVM IR string literal, correctly untouched): um 5 -> 0,
   `migration_required -> evidence_required`; `migration` 3756 -> 3755
   expected; baseline -3 (11215 -> 11212). `rt_alloc` is BLOCKED on both
   axes (one untagged decl in the macOS `metal_readback_proof_spec`, one
   tagged decl seed-std) — recorded with `calloc`/`free`/`basis_ptr` in the
   blocked list. Remaining workable heavy lanes: the `rt_thread_*` family
   (sleep/yield/id/is_done/free) and `rt_channel_is_closed`. Batch 19
   (2026-12-07, #15036) COMPLETED that lane: `rt_channel_is_closed`,
   `rt_thread_free`, `rt_thread_is_done` -> evidence_required (18 spec tags,
   14 wraps/hoists, 6 partner notes); `rt_thread_sleep`/`id`/`yield`
   half-migrated, blocked only on the seed-std side (sleep needs a
   Rust-lane contract note on its tagged seed decl; id/yield need seed-side
   tags) — added to the Rust-lane list. `migration` 3755 -> 3752 expected;
   baseline -18 (11212 -> 11194). THE WORKABLE HEAVY LANES ARE COMPLETE:
   every remaining scoped-set row is a standing exclusion, a recorded
   blocked symbol (`rt_alloc`, `calloc`/`free`, `basis_ptr`), a Rust-lane
   item (seed-side tags/notes: the 3 thread symbols + 5 earlier
   half-migrations + the ~30 seed-std duals), or an owner item
   (`transient_note`, libc camp, `<=`/`>=`, census, CSS). The lane's next
   step is a FRESH scoped inventory over a wider file set. Global
   re-measurement 2026-12-07 (lane p3-k1): the FULL-TREE source-only
   inventory (`SFFI_SOURCE_ONLY=1`, no file list) COMPLETED on this Windows
   host in ~17 min — the earlier >40-min intractability was the backing
   census, which source-only skips. True gate numbers: `source_variants`
   356/399 — THE VARIANT HALF OF THE RATCHET NOW PASSES (the 12-03
   correction's 414/399 is stale); `migration` 3968/3546 per-declaration
   debt (422 over; the gate counts DECLARATIONS, not symbols — 2354 symbols
   sit in migration_required state). Global composition for future lanes:
   1361 single-decl tagged contract-missing symbols (the note-only recipe;
   top clusters `nogc_sync_mut/io` 588, `torch` 138, `nogc_sync_mut/sffi`
   121, `nogc_async_mut/io` 62, `simple_core` 46, seed-std infra 40,
   `engine2d` 38, `app/interpreter/ffi` 17) and 1614 untouched symbols
   (tag+wrap recipe). Future lanes should run the full-tree source-only
   inventory directly (~17 min) instead of scoped file lists. Batch 21
   (2026-12-07, #15043) opened the beyond-scope frontier: the 16 Winsock2
   externs in `windows_tcp_abi.spl` contract-documented from the public
   Win32 semantics (one-file source-only inventory verified 16 ->
   evidence_required; the file passes the single-file check outright, exit
   0 both sides). Next frontier files by size: `process_ops` 59 (30 scalar
   + 29 value-bridge), `rapier2d_sffi` 48, `graphics2d_sffi` 48,
   `audio_sffi` 36, `vulkan_sffi` 34. Batch 22 (2026-12-07, #15048) took
   `opengl_sffi` 17 (runtime's own rt_opengl_* wrappers — conventions
   verified against the hosted-stub C, NOT public GL docs: bool
   false-failed-or-no-backend, create_fbo negative-failed, is_available
   1/0; baseline -17). Batch 23 (2026-12-07, #15052) took `simple_sdl3`
   18 (the SDL3 family mirrors batch-9 glfw exactly, verified against
   runtime_sdl3.c: available 1/0, create 0-failed, destroy WINDOW_STATUS,
   pop returns event KIND 0-when-none, event-record getters; baseline
   -18). Batches 24-26 (2026-12-07,
   #15059, #15063, #15071) took `audio_sffi` 36 (miniaudio wrappers,
   twin-verified; baseline -35), `io/vulkan_sffi` 34 (the
   graphics-pipeline vulkan family, twin-verified; no baseline rows), and
   `graphics2d_sffi` 48 (the Lyon tessellation family, conventions from
   the file's own hints + docs.rs/lyon; baseline -48). Batch 27 (2026-12-07, #15074) took
   `rapier2d_sffi` 48 (creators non-positive-failed per the file's own
   hint, bool ops, queries; baseline -48). Batch 28 (2026-12-07, #15076)
   took `process_ops` 59 (run-family -1 sentinel tuples, runtime-kind
   probes, last-child metrics, the v3/v4/inspection 'runtime-owned
   versioned result projection' value bridges, scalar families; 53
   evidence_required + 6 evidence_claim_unverified name-triggered) — THE
   nogc_sync_mut/io FRONTIER CLUSTER (588 symbols at the re-measurement)
   IS FULLY WORKED. Batch 29 (2026-12-07, #15082) took the
   entire `torch` cluster (138 in one file — the largest single batch;
   opaque-handle 0-failed idiom per the file header + the in-tree
   value/torch twins; no baseline rows). Batch 30 (2026-12-07, #15093) took the
   entire `sffi` cluster (121 across 22 files; baseline -55; 22x check A/B
   IDENTICAL). OFFICIAL RE-MEASUREMENT after batch 30: the full-tree
   source-only inventory EXITS rc=0 — THE FAIL-CLOSED GATE CHECK NOW
   PASSES BOTH COUNTERS (the same check that reported
   `source_variants=356/399 migration=3968/3546` rc=1 at the first
   re-measurement now reports no failure: variants within 399, migration
   within 3546 by the gate's own per-declaration counter). Symbols in
   migration_required state: 4163-class (12-03) -> 2354 (first full-tree)
   -> 1819 (now). The sffi-v2-authority item's measurable ratchet goals
   are MET; the remaining migration_required symbols (nogc_async_mut io,
   simple_core, engine2d, ffi, + rest) and the 1614 untouched are
   continued burn-down below the limit, no longer gate-blocking.
   Post-gate burn-down (all note-only, claim-free failure-status
   contracts on single-declaration @unsafe externs; every batch verified
   with scoped SFFI_SOURCE_ONLY inventory rc=0 all-targets-
   evidence_required plus per-file seed check A/B IDENTICAL edited vs
   stashed base): batch 31 (2026-12-07, #15105) took 62
   `nogc_async_mut/io` externs (driver, platform_event, rdma; baseline
   -15); batch 32 (2026-12-07, #15108) took 46 `simple_core` externs
   (core_env, core_fs, core_memory, core_net, core_process; baseline
   -26); batch 33 (2026-12-07, #15111) took 39 `engine2d` GPU-backend
   externs (sffi_cuda, sffi_opencl, webgpu_sffi, sffi_vulkan; baseline
   -30); batch 34 (2026-12-07, #15113) took 17 `app/interpreter/ffi`
   externs (env_ffi 11, span_ffi 6; baseline -11). Post-gate total so
   far: 164 symbols, baseline 10973 -> 10891. Remaining frontier:
   the rest of the single-decl note-only tail (re-mine
   `$4==1 $6==0 $7==1` from the newest full-tree TSVs), then the
   `$6>0` tag+wrap classes (batch-4/13b recipe), then the 1614
   untouched at scale.
   Parallel phase (2026-12-07, four lanes, disjoint file sets from
   the post-batch-30 full-tree TSV; same note-only recipe and
   per-lane verification: scoped inventory rc=0 all-targets-
   evidence_required + per-file seed check A/B IDENTICAL): batch 36
   (#15127) took 111 windows io externs (19 files, baseline 0 rows);
   batch 37 (#15134) took 120 nogc_sync_mut io-rest externs (24
   files, baseline -42); batch 38 (#15131) took 90 src/os externs
   (23 files, baseline -31); batch 39a (#15123) took 28
   gpu/engine3d externs (6 files, baseline -12); batch 39b (#15139)
   took 145 mixed lib/compiler/app/test externs (48 files, baseline
   -41; 1 documented skip: `rt_fixture_unsafe` in the census
   fixture uses the keyword `unsafe extern fn` form with no
   annotation slot — converting it would change what the fixture
   tests). Parallel-phase total: 494 symbols, baseline 10891 ->
   10765. THE SINGLE-DECL NOTE-ONLY TAIL IS NOW EXHAUSTED (826
   mined: 739 landed in batches 31-39b, 85 seed-std excluded to the
   Rust lane, 1 probe excluded, 1 fixture skip). Next phases: the
   `$6>0` tag+wrap classes (993 mined from the same TSV: 625
   tag_and_contract, 227 multi_decl_contract of which most are the
   batch-3-exhausted owner/Rust items, 141 tag_only_missing), then
   the 1614 untouched, guided by a fresh full-tree inventory.
   Tag+wrap wave landed (2026-12-08): batch 43 pilot (#15203,
   minimal_runtime_ops 19 externs, recipe proof), batch 44 (#15296,
   35 processing/os externs), batch 45 (#15315, 65 test/tools
   externs incl. baseline -37), batch 46 (#15312, 48 app/lib/
   compiler externs, 47 files, baseline -32; 4-commit split to fit
   the pre-push gate window). Tag+wrap recipe: @unsafe tag with
   claim-free shape-keyed contract note (reason from the file's own
   doc comment or owner-module convention) + every call site wrapped
   in unsafe(capabilities: [ffi]) blocks (val/bare/tail/assign/
   match forms; block headers wrap their whole indented body). All
   batches verified with scoped inventory rc=0, straggler sweep 0,
   per-file seed-check A/B IDENTICAL. Baseline now 10545 -> further
   prunes by other lanes. Remaining: tag_and_contract tail (~563
   fully-Simple symbols; wave-4 inputs mined: 2685 untagged decls
   in /tmp/tc_untagged.tsv), the 1614 untouched, seed-std Rust-lane
   items, owner rulings.
