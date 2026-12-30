# Wave 4b Evidence: P0 TODO `#952` / `#963` — Audit & Reconciliation of 98 Stale-Header Bug Docs and 14 Legacy `bug_db.sdn` Rows

- **Date:** 2026-12-30
- **Branch:** `work/rel100-c6-todo952-stale-headers-20261230`
- **Base commit (`origin/release/1.0.0`):** `eff989ea3424d52d5f1dea790402eb5298006520`
- **Companion PR (disjoint file set):** PR `#22446` (`work/rel100-c6-todo952-docreg-20261230` — `--selftest` repair + 30 verified 1:1 `bug_alias` mappings)
- **Environment:** `linux_aarch64_gb10` (`aarch64`)
- **Guardrails enforced:** Zero `.sdn` or `.csm` files modified; zero files owned by PR `#22446` or Coordinator (`todo_db.sdn`, `carbon_lib_packs.sdn`) touched; zero synthetic bug documents or closures fabricated. Top `Status:` headers were changed to `FIXED (...)` **only** where the document's own body explicitly records the completed, verified fix covering the full bug scope with no remaining open items.

---

## 1. Executive Summary & `check-tracking-doc-registration.shs` Counts

### 1.1 Check Metrics Before vs. After

| Check / Metric | Base (`eff989ea3424d`) | After Wave 4b (This PR) | Delta (Wave 4b) | Combined with PR `#22446` |
|---|---:|---:|---:|---:|
| `rows` (`bugs` + `bugs_active` + `todos`) | 6,675 | 6,675 | 0 | 6,675 |
| `documents` (non-generated `.md` in `bug/` + `todo/`) | 9,475 | 9,475 | 0 | 9,475 |
| `explicit-unresolved` | 1,538 | **1,534** | **-4** | **1,534** |
| `unregistered-bug-document` | 638 | **634** | **-4** | **634** |
| `bug-row-without-exact-document` | 1,382 | 1,382 | 0 | **1,352** (-30) |
| `duplicate-bug-semantic-id` / `malformed-row` / `todo-*` | 0 | 0 | 0 | 0 |
| **Total findings** | **2,020** | **2,016** | **-4** | **1,986** (-34) |
| `check-tracking-db-unique-ids.shs` | PASS (6,675 rows) | **PASS (6,675 rows)** | Green | Green |
| `bug-db-shard.shs check doc/08_tracking/bug/bug_db.sdn` | PASS (4,671 shards) | **PASS (4,671 shards)** | Green | Green |
| `check-sdn-crc32-sealed.shs --rev HEAD` | PASS (4,688 `.sdn`) | **PASS (4,688 `.sdn`)** | Green | Green |

### 1.2 Summary of the 98 Audited Prose Documents

The 98 `unregistered-bug-document` files audited here are the exact 98 documents at `eff989ea3424d` whose top `Status:` line matched `check-tracking-doc-registration.shs`'s `unresolved()` predicate while their body contained at least one `## Fix*` / `## Resolution*` / `## Resolved*` / `## Closed*` section heading (`(?im)^##+\s*(fix|resolution|resolved|closed)\b`):

| Bucket | Classification | Count | Top `Status:` Action | Remains in `unregistered-bug-document`? |
|---|---|---:|---|---|
| **Bucket A** | **Genuinely Fixed / Resolved In-Body** (complete fix + verification in body, zero open remainders) | **4** | Updated stale `open` / `PARTIAL` -> **`FIXED (...)`** | **No** (`explicit-unresolved` `-4`) |
| **Bucket B1** | **Partially Fixed or Pending Verification In-Body (Stale Header)** (`7` partial, `6` pending verification) | **13** | Updated stale `open` / outdated `partial` -> **`Partially Fixed (...)`** or **`Pending Verification (...)`** | **Yes** (`unresolved() == 1` preserved) |
| **Bucket B2** | **Partially Fixed / Mitigated / Multi-Item Umbrella (Header Already Accurate)** | **15** | Left untouched (top header already accurately states partial/umbrella state) | **Yes** (`unresolved() == 1` preserved) |
| **Bucket C** | **Still Genuinely Open** (body heading is `## Fix direction`, `## Fix plan`, `## Fix wanted`, `## Resolution: Open`, or call-site workaround only) | **66** | Left untouched (`OPEN` / `open`) | **Yes** (`unresolved() == 1` preserved) |
| **Total** | **All 98 Wave 4a Candidate Prose Documents** | **98** | **17 headers reconciled, 81 untouched** | **4 resolved, 94 honestly kept unresolved** |

> **Checker Gate Invariant (`Pending Verification` vs. `Verification Pending`):** In `scripts/check/check-tracking-doc-registration.shs:166`, `unresolved(s)` matches `^(open|blocked|pending|unresolved|deferred|in[- ]progress|partial|partially)([^a-z]|$)`. Writing `Status: Verification Pending` on an **unregistered** document (one with no `bug_db.sdn` row) would evaluate `unresolved() == 0` and silently hide an unverified, unregistered bug from `unregistered-bug-document`. Using **`Pending Verification (...)`** (leading token `pending`) and **`Partially Fixed (...)`** (leading token `partially`) records the exact in-body state honestly for `#963` release audit reviewers while keeping `unresolved() == 1` so zero unverified bugs disappear from the registration gate.

---

## 2. Complete Classification of All 98 Documents

### 2.1 Bucket A — Genuinely Fixed / Resolved In-Body (`4` Docs Updated to `FIXED`)

| # | Document (`doc/08_tracking/bug/...`) | Previous Top `Status:` | New Top `Status:` | In-Body & In-Tree Verification Evidence |
|---:|---|---|---|---|
| 22 | `default_font_family_serif_vs_sans_2026-11-17.md` | `Status: open. Found while re-pinning the 8 px text in simplewebrendererspec.` | `Status: FIXED (...)` | `## Resolution (2026-11-18)` lines 29–34: default `Style.font_family` changed to `serif` matching Chrome 159 / Linux while preserving UA form-control sans and code/kbd mono overrides; pinned by `test/01_unit/browser_engine/default_font_family_chrome159_spec.spl` (3 cases); zero open items. |
| 32 | `hir_worker_v4_remaining_budget_expires_pre_spawn_2026-11-13.md` | `Status: OPEN (observed 2026-11-13 ~04:30 KST, aarch64 Linux, s3j/J2 lane, stage2-compiler-tests compilerclibuild row)` | `Status: FIXED (...)` | `## Fix landed (2026-11-13 ~04:45)` lines 58–68: `worker_hir_remaining_budget_v1` clamps budgets exceeding `PROCESS_OBSERVATION_MAX_DEADLINE_MS` to `3600000` ms instead of returning `-1`; pinned by `test/01_unit/app/cli/worker_hir_profile_v1_spec.spl`; zero open items. |
| 34 | `internal_elf_linker_widened_inputs_oom_at_full_cli_scale_2026-10-20.md` | `Status: open` | `Status: FIXED (...)` | `## Update 2026-10-20` & `## Update 2026-10-20 (later)` lines 49–122: hosted internal ELF linker keeps inputs packed `[u8]` (`native_linking.spl:2328-2331`), cutting input read from 16.7 GB OOM to 2.2 s, and linked the full Phase 4 CLI (2,793 objects, 58 MB) in 79 s via `test/05_perf/compiler/linker/internal_link_spec_driver.spl` passing all `ld.lld` acceptance checks. |
| 44 | `native_build_scv_cold_init_runs_interpreted_after_jit_demotion_2026-11-27.md` | `Status: PARTIAL — the three source-fixable demotion causes are fixed (see "Fix log"); smoke result recorded below` | `Status: FIXED (...)` | `## RESOLVED: backend session open dispatch gap, exe produced (2026-11-28)` lines 350–370: coordinator and worker JIT demotions plus `Codegen` alias dispatch gap fixed (`backend_declaration_name_collision_spec.spl`); real `dir_sync` native-build smoke exe verified (`rc=0`, prints `true`/`false`); doc states `Todo 478 acceptance met; closure stands`, with the underlying seed alias bug tracked separately in `#72` (`seed_jit_type_alias_captures_same_named_trait_dispatch_2026-11-28.md`). |

### 2.2 Bucket B1 — Partially Fixed or Pending Verification In-Body, Stale Header Reconciled (`13` Docs Updated, Kept Unresolved)

| # | Document (`doc/08_tracking/bug/...`) | Reconciled Status Prefix | Header Transition | Landed Fix vs. Remaining Open / Unverified Scope |
|---:|---|---|---|---|
| 25 | `draw_ir_text_lane_ignores_letter_word_spacing_text_shadow_2026-11-19.md` | `Partially Fixed` | Updated from bare `open` | `letter-spacing`, `word-spacing`, sharp `text-shadow`, and blurred `text-shadow` on Draw IR (`cpu_simd`/`vulkan`) fixed 2026-11-19..20; Devanagari general `dev2` cluster shaping/spacing, >=2px sigma 0.3px x-centroid offset, and software `raster` blur remain open. |
| 27 | `enumerate_tuple_element_typed_unit_native_2026-11-13.md` | `Pending Verification` | Updated from `OPEN (workaround...)` | `## Fix (2026-11-13)` landed HIR tuple-destructuring & array-method lambda element typing (`enumerate_lambda_element_type_spec.spl` 4/4 under seed); native rebuilt Phase 2 verification and `service_v1.spl` indexed-loop workaround retirement remain pending. |
| 39 | `linux_gb10_n2_qualification_executable_blockers_2026-11-18.md` | `Partially Fixed` | Updated stale blocker list (`8 and 10 open`) | Blockers 2, 3, 4, 7, 8, 9, 10 and `corpus-case02` Engine2D leg were all fixed by 2026-11-23 (`web-box`, `case01`, `case06` byte-identical Engine2D == Skia on GB10); Blocker 1 (interpreted pure-Simple `native-build` throughput), Blocker 5 (seed interpreter `rt_gpu_provider_loaded`), pure-Simple `host-gpu-native-all` link verification, and `case02` Skia edge policy remain open. |
| 40 | `lsp_mcp_hover_definition_hang_windows_2026-10-27.md` | `Partially Fixed` | Updated from bare `open` | Three `## Resolution` sections fixed the multibyte newline-trim hang (`lsp_definition_bounded_spec.spl` 3/3), UTF-8 byte/char indexing (`lsp_non_ascii_paths_spec.spl` 7/7), and `O(n^2)` `_char_at` scans (`_json_chars`); runtime latency measurement, forwarded-symbol hover/definition resolution, and nonposition timeout handling remain open. |
| 45 | `native_cli_ignores_layout_phase_2026-12-11.md` | `Pending Verification` | Updated from `open — pure-Simple wiring landed...` | `## Fix (pure-Simple, 2026-12-12)` + follow-up 2 landed `@layout(phase=...)` and `--layout-optimize` (`layout_phase_link_order_spec.spl` 19/19); `## Still open: verification-pending` awaits a self-hosted native binary for ELF symbol-order e2e verification. |
| 50 | `native_slice_of_dead_list_freed_2026-12-30.md` | `Partially Fixed` | Updated from `OPEN (fix written on...)` | `## Fix` landed 1D text-list slice/copy/concat lifetime extension (`native_slice_of_dead_list_freed_repro_spec.spl`); line 56 explicitly keeps nested list slice `rows[0][1:3]` in `m6_borrowed_projection_ok` open. |
| 54 | `p4_single_mir_worker_over_60gb_2026-11-30.md` | `Partially Fixed` | Updated from bare `open` | Batch-11 `O(N^2)` `mir_json.spl` operand serialization spike (+32 GB) fixed 2026-11-30 (`mir_json_linear_aggregate_spec.spl`); >41–51 GB single-worker HIR/`mir_setup` footprint, capsule fork-worker routing, and interface-HIR closure identity mismatch remain open. |
| 64 | `runtime_api_regression_guard_release_range_and_static_fp_2026-11-23.md` | `Pending Verification` | Updated from `open (defects 1 and 2 fixed, verification-pending)` | `## Defect 1 fix` (`check-push-must-pass.shs` selftest 34/34) and `## Defect 2 fix` (`defined_symbols_c` static exclusion selftest 6/6) both landed 2026-11-23; live push verification marked pending. |
| 65 | `runtime_c_twin_first_definition_wins_linux_divergence_2026-10-20.md` | `Partially Fixed` | Updated from bare `open` | 2026-11-28 audit repaired `rt_bytes_to_text` + 9 divergent C twin winners and wired `check-runtime-c-twin-bodies.shs` (12 selftest fixtures); single-owner ELF weak-twin decision (78 link-order-dependent `runtime.c` winners), 4 allowlisted design differences (`rt_process_kill`, etc.), and unwired duplicate-symbols script remain open. |
| 80 | `seed_text_opt_rewrite_breaks_native_build_2026-11-14.md` | `Partially Fixed` | Updated stale `partial (... stall still open)` | `normalize_text_opt_if_unparseable` verified by `text_opt_` Cargo tests (2/2) AND `## Resolution of the stall (2026-11-14)` resolved the timeout via `SIMPLE_NATIVE_BUILD_RUST=1` (`devhub` 5.8 MB, `mail_credentials` 2.6 MB); cross-module constant-default inlining and `llm_caret` bare-name `HttpStatus` enum collision remain open. |
| 86 | `slang_tree_kv_gemma_branching_digest_differs_on_vulkan_2026-11-22.md` | `Pending Verification` | Updated from `open (C1 mitigated... C2 landed...)` | `## Resolution of C1` (`GGML_VK_DISABLE_FUSION=1`) and `## Resolution of C2` + `## C2 follow-up` (zero-on-recycle mode 3 + opt-in host prefix restore mode 4) landed 2026-11-23..24 with 5/5 live Vulkan digest pass and `tree_cache_test.c`; bit-level logits exactness re-measurement remains pending. |
| 91 | `stage2_cli_build_rss_cap_leak_check_closure_2026-11-27.md` | `Pending Verification` | Updated stale `open (... first run can still reach the cap)` | 25% recorded-peak margin, `## First-run fix` (30 GiB Linux HIR worker pricing), and `## Second-run fix` (`leak_check` driver-closure removal + `shard_worker_estimate_kib_v1` floor, `external_runner_closure_isolation_spec.spl`) all landed 2026-11-27..28; full 3.5h `stage2-compiler-tests` `compiler_cli_build` bootstrap rerun verification remains pending. |
| 92 | `stage3_enum_payload_type_mismatch_nil_unit_2026-11-13.md` | `Pending Verification` | Updated from `OPEN (observed 2026-11-13...)` | Source payload alignments, `bootstrap_mode` per-module enum re-registration (`module_lowering.spl:3205-3244`), and 3 `HirStmtKind.Let` unwrap sites (`statements.spl`) landed 2026-11-13..14; full 1,650-module compiled Stage 3 MIR run verification was still pending at handoff. |

### 2.3 Bucket B2 — Partially Fixed / Mitigated / Multi-Item Umbrella, Top Header Already Accurate (`15` Docs Left Untouched)

| # | Document (`doc/08_tracking/bug/...`) | Existing Top `Status:` | Why Left Untouched / Open Remainder |
|---:|---|---|---|
| 6 | `agent_v4_source_return_never_completes_after_effect_2026-11-18.md` | Already `PARTIAL` | Source-return settled-retained path fixed, but final retained-workspace `close_native_v2` / `close_workload_v3` remains blocked on owner retention policy and specs are `AUTHORED_NOT_RUN`. |
| 19 | `compiler_unit_sweep_seed_run_open_items_2026-11-12.md` | Umbrella `open` | Compiler unit-spec sweep ledger: 5 specs listed under `## Resolved since filing`, while dozens of HIR/MIR/bootstrap owner-decision and behavioural failures remain open. |
| 24 | `devhub_native_http_server_owner_missing_2026-11-13.md` | Already `OPEN (link blocker fixed...; SOSIX gap open)` | Import narrowing in `http_client/transport.spl` fixed the link blocker (`## Fix`), while the SOSIX TLS/HTTP-client owner gap remains open. |
| 36 | `item5_phase3_open_failures_2026_10_14.md` | Umbrella `OPEN` | Item 5 Phase 3 umbrella doc: `item5_backend_error_opaque_enum` and `item5_cranelift_module_data_support` closed, `smf_object_spool_v1` landed pending Stage 3 verification, 4 sibling Item 5 sub-bugs remain open. |
| 51 | `oci_journal_update_failed_under_churn_2026-12-03.md` | Already `PARTIAL` | Pre-native implicit-prepare residue leak and step diagnostics fixed (`oci_journal_failure_step_spec.spl` 11/11), external ENOSPC corroborated; errno surfacing extern and inode-revalidating lock file pruning remain open. |
| 53 | `p3_compile_error_reporting_catalog_2026-11-13.md` | Already `OPEN (catalog; fix groups (b) and (c) committed...)` | 30-row Phase 3 error-reporting catalog: groups (b) and (c) fixed; silent type mismatch (row 6), crash repros (rows 22–24), and driver `Diagnostic.code` propagation (row 28) remain open. |
| 55 | `parse_phase_rss_growth_2026-12-07.md` | Already `OPEN, partly fixed (...)` | Multiple parse-phase RSS reductions landed (`2723 -> ~1453-1783 MiB` depending on checkout path); 220 KiB/row target, frozen seed archive `rt_enum_box_free` refresh, and replaced-dict free remain open. |
| 58 | `process_result_tuple_facade_leaks_owner_array_2026-10-25.md` | Already `PARTIALLY FIXED` | C `rt_process_result_to_tuple` owner-array free landed (`55f705bb0ee`, `3.02 -> 1.01` blocks/call); raw 3-word tuple block, `rt_cpuid_tuple_block`, and Rust twins remain open. |
| 59 | `raw_dng_demosaic_missing_2026-12-09.md` | Already `PARTIALLY FIXED` | Uncompressed Bayer CFA DNG slice landed (`photo_pipeline_fidelity_spec.spl` 7/7); compressed DNG, LinearRaw, camera colour matrices, and AHD/Malvar demosaic remain open. |
| 71 | `seed_jit_lane_unprovided_braced_use_not_checked_2026-11-27.md` | Already `partially fixed` | Direct provided-set `use` check wired on seed JIT lane (`check-undefined-import-run-exit-code.shs` PASS); re-exposed-import census class (`MultiUse`/`CommonUse`/`__init__.spl`) remains lenient on JIT. |
| 73 | `seed_legacy_spec_dsl_builtin_harness_state_gaps_2026-12-06.md` | Already `partially fixed` | Legacy `std.spec.dsl` `ignore_it`/`pending` panic and hooks bridged in `bdd.rs`; `let`/`given`/`shared_examples` and closure-capture write-back (14/39 red) remain open. |
| 88 | `smux_native_provider_lane_blocked_on_windows_seed_2026-10-31.md` | Umbrella `OPEN` | Windows smux native-provider umbrella: `## Resolved RED: split UTF-8 fragments` + JIT arena panic fixed, while 8 native overlay/console-handle/link blockers remain open. |
| 90 | `stage2_candidate_env_get_infinite_recursion_sigill_2026-09-26.md` | Already `PARTIALLY FIXED` | `io_runtime.spl` `host_os` infinite recursion fixed (`platform_name()`), clearing standalone build; sandboxed Stage 2 sanity probe still exits `rc=132` (`## Post-fix state — Stage 2 admission is STILL RED`). |
| 94 | `strict_use_default_blocked_by_unprovided_imports_2026-11-27.md` | Already `open — census row cleared...` | Batches 1–6 cleared all enumerated unprovided-`use` rows (incl. `generate_k26_soc_top_vexriscv`), but flipping `SIMPLE_STRICT_USE=1` default remains gated on a non-timed-out full-tree census. |
| 97 | `ui_session_dispatch_cost_per_pointer_event_2026-12-21.md` | Already `OPEN (mitigated 2026-12-23...)` | Layout/scene/chrome caching cut body `down` from ~46 ms to median 6.6–7.7 ms; 120/144 Hz buffered `move` coalescing (`TcpStream`/TLS peek) and per-connection press capture remain open. |

### 2.4 Bucket C — Still Genuinely Open (`66` Docs Left Untouched)

Every document below matched the Wave 4a heading scan only because it contains a proposed `## Fix direction`, `## Fix plan`, `## Fix wanted`, `## Fix obligation`, `## Resolution criteria`, `## Resolution: Open`, diagnosis-only section, or a source workaround whose underlying compiler/runtime defect remains unfixed:

| # | Document (`doc/08_tracking/bug/...`) | Matched Body Heading(s) | Audit Finding (Why Genuinely Open) |
|---:|---|---|---|
| 1 | `2026-11-12_cli_debug_unprefixed_stdout_write_extern.md` | `## Fix direction` | `## Fix direction` only — proposed rename of 4 `cli_debug` `stdout_write` externs to `rt_stdout_write_text`. |
| 2 | `2026-11-12_dir_create_all_same_signature_collision_swaps_bodies.md` | `## Fix direction` | `## Fix direction` only — cross-module `dir_create_all` same-signature collision remains open codebase-wide debt. |
| 3 | `2026-11-12_provider_cli_abi_digest_placeholder.md` | `## Fix direction` | `## Fix direction` only — `provider_cli` 64-`c` placeholder `abi_digest` remains unfixed. |
| 4 | `2026-11-12_pure_db_reopen_crashes_under_seed.md` | `## Fix direction` | `## Fix direction` only — pure-db reopen stack-overrun and `sqlite_sffi` asymmetry under seed remain open. |
| 5 | `2026-11-17_nvme_emu_nand_onfi_array_get_optional_div_jit_demotion.md` | `## Fix direction` | `## Fix direction` (`Not fixed here`) — `nand_onfi.spl` `T?` division JIT demotion remains open. |
| 7 | `aop_join_point_id_same_named_methods_collide_2026-11-28.md` | `## Fix direction` | `## Fix direction` only — AOP `ForwardJoinPoint` same-named method ID collision remains open. |
| 8 | `arm64_unwrap_or_result_ordinal_parity_2026-11-23.md` | `## Fix direction` | `## Fix direction` only — freestanding `rv_unwrap_or_pick` / arm64 `rt_unwrap_or_trap` `Result` ordinal parity gap remains open. |
| 9 | `array_join_any_boxed_float_reads_box_as_text_2026-12-01.md` | `## Fix direction` | `## Fix direction` only — C `rt_array_join_any` boxed-float `RtCoreFloat` header-as-text bug remains open. |
| 10 | `baremetal_32bit_pointer_abi_backend_2026-11-18.md` | `## Fix plan` | `## Fix plan` only — 32-bit pointer/handle width vs `bm_rt.spl` `i64` ABI mismatch only has per-arch shims. |
| 11 | `baremetal_backend_specs_zero_examples_os_import_2026-11-14.md` | `## Fix direction` | `## Fix direction` only — `BaremetalBackend` unit specs still fail `os.drivers` import resolution (0 examples). |
| 12 | `bug_xc_baremetal_shared_diag_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — `--emit-shared` for bare-metal `-none-` triples not yet rejected up front. |
| 13 | `bug_xc_cpu_flag_ignored_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — `native-build --cpu=<level>` still ignored / space form rejected. |
| 14 | `bug_xc_cross_exe_link_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — Windows host cross-target executable linking in `hosted_c_compiler_plan` still open. |
| 15 | `bug_xc_elf_on_win_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — Windows host `i686-unknown-linux-gnu` object format still emits COFF instead of ELF. |
| 16 | `bug_xc_host_gnu_link_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — `x86_64-pc-windows-gnu` `llvm-mingw` CC admission / sysroot library path still open. |
| 17 | `bug_xc_shared_link_dflag_2026-10-27.md` | `## Fix direction` | `## Fix direction` only — `--emit-shared` passes `/DSPL_SHARED_LIBRARY` to `lld-link` and dispatches on `host_os()`. |
| 18 | `builtin_trait_where_bounds_erased_unchecked_2026_10_19.md` | `## Fix direction` | `## Fix direction` only — builtin trait `where`-bounds (`Eq`/`Ord`/etc.) remain erased without obligation checks. |
| 20 | `coverage_closure_body_hits_filed_under_invoker_2026-11-14.md` | `## Fix direction` | `## Fix direction` (`Still OPEN; not fixed by that change`) — closure-body `exec_node` and decision coverage still file under invoker module. |
| 21 | `cranelift_cmov_memory_operand_unconditional_load_2026-10-23.md` | `## RESOLVED 2026-10-24: the producer is located, and it is not a hash` | `## RESOLVED 2026-10-24: the producer is located` — only the producer diagnosis (`HeapHeader` `RuntimeEnum` `Option::Some(NULL)` + `OPTION_ENUM_ID == RT_VALUE_TAG_HEAP == 1`) was resolved; Stage 2 still aborts with SIGSEGV. |
| 23 | `desktop_shell_jit_untyped_param_cap_read_pixel_2026-12-01.md` | `## Fix direction` | `## Fix direction` only — untyped `backend` parameter in `os/compositor/glass_dispatch.spl` still blocks JIT. |
| 26 | `enum_payload_nil_into_nonoptional_hir_slots_2026-10-20.md` | `## Fix` | `## Fix` is a proposal later refuted at line 88 (`does not work as written`; `### Still open: the non-optional sites`). |
| 28 | `fat32_mount_table_dispatch_drops_core_mutations_interpreter_2026-09-28.md` | `## Fix direction` | `## Fix direction` only — `MountTable` value-copy dispatch still drops `Fat32Core` mutations in interpreter. |
| 29 | `funcptr_param_32bit_extern_abi_unproven_2026-10-10.md` | `## Fix direction` | `## Fix direction` only — 32-bit ABI for `fn`-typed `extern` parameters (`ptr` vs `u64`) remains unproven/unfixed. |
| 30 | `gc_payload_cycles_never_reclaimed_2026-12-01.md` | `## Fix direction (owner decision)` | `## Fix direction (owner decision)` only — cyclic GC-family payloads are never reclaimed during execution. |
| 31 | `generic_need_any_alias_bypasses_text_check_2026-11-30.md` | `## Fix obligation` | `## Fix obligation` only — `type Dyn = any` alias still bypasses text-based `GENERIC_NEED_ANY_NAMES_V1` projection. |
| 33 | `hosted_compositor_jit_hub_reexport_ambiguity_2026-12-01.md` | `## Fix direction` | `## Fix direction` only — seed JIT `module_loader.rs` still treats hub-re-exported names as ambiguous. |
| 35 | `isolated_thread_args_drop_arrays_structs_2026-11-16.md` | `## Fix wanted` | `## Fix wanted` — native isolated threads verified working, but seed interpreter `InterpreterThreadState::capture` and JIT array-arg spawn remain broken. |
| 37 | `jit_nested_field_place_array_takeoff_copies_2026-12-01.md` | `## Fix direction` | `## Fix direction` only — two-level `self.live.pixels` array take-off still copies in seed JIT (`array_move.rs`); only worked around in `font_renderer.spl`. |
| 38 | `jit_verifier_dominance_walk_quadratic_long_chain_2026-12-02.md` | `## Fix option` | `## Fix option` only — `#13407` fixed `cold_outline`, but vendored Cranelift verifier `DominatorTree::dominates` quadratic walk remains open. |
| 41 | `mail_pop3_credentials_spec_msys_fork_cost_2026-11-28.md` | `## Fix plan (not yet implemented)` | `## Fix plan (not yet implemented)` — MSYS bash fork overhead in `tools/mail-cli` still exceeds spec runner timeout. |
| 42 | `mir_canonical_fingerprint_type_row_hash_order_seed_2026-11-14.md` | `## Fix shape (not done here)` | `## Fix shape (not done here)` — `mir_fp_type_row` still stringifies `{t.kind}` using seed hash-ordered struct `Display`. |
| 43 | `native_build_link_reuse_ignores_simpleos_boot_c_2026-12-22.md` | `## Fix` | `## Fix` is a 2-line requirement only — SimpleOS boot C/header/assembly/lds digests not yet included in `native-build` link-reuse checks. |
| 46 | `native_extern_runtime_tuple_result_reads_header_words_2026-12-15.md` | `## Fix direction (needs a compiler redeploy)` | `## Fix direction (needs a compiler redeploy)` — non-facade tuple-returning C externs still read `RtCoreArray` header words (`258x2`) natively; only `terminal_size_raw` / `io_udp_recv_from` have lib workarounds. |
| 47 | `native_project_ambiguous_bare_name_ignores_explicit_import_2026-10-20.md` | `## Fix wanted` | `## Fix wanted` — `native_project/imports.rs` process-wide `ambiguous` bare-name map still ignores caller's explicit `use` list; only source renames landed. |
| 48 | `native_result_call_cost_2026-11-16.md` | `## Fix direction` | `## Fix direction` — native `Result<scalar, text>` heap-box allocation + leak (~4.8–9 us/call) remains open in codegen; only ELF linker hot-path workaround landed. |
| 49 | `native_result_ok_u64_unannotated_local_unboxed_2026-12-08.md` | `## Fix Needed` | `## Fix Needed` — native MIR `lower_enum_construct_named` still leaves unannotated `u64` local unboxed in `Ok(local)` while `?` shifts via `rt_value_as_u64`. |
| 52 | `on_assert_debug_ignored_by_seed_2026-12-09.md` | `## Fix / verification` | `## Fix / verification` — deployed Rust seed ignores `--on-assert=debug`; awaits pure-Simple full-CLI deployment. |
| 56 | `perf_lint_verifier_post_loop_misses_and_c10_accumulator_gap_2026-11-28.md` | `### Fix direction` | `### Fix direction` — `perf_hir_lint_verifier_v1.spl` `IfChain`/index-assign/lambda post-loop misses and `PERF-ALLOC-001` C10 detector gap remain open. |
| 57 | `phase2_llvm_untyped_match_local_field_void_2026-11-16.md` | `## Resolution` | `## Resolution` literally states `Open. Remove the workaround once the compiler infers the type of a match result bound to an untyped local.` |
| 60 | `rc1_packaged_simple_is_bootstrap_cli_specs_fail_smf_compile_2026-10-20.md` | `## Fix` | `## Fix` is a future plan only — `release.yml` `build-bootstrap` still packages bootstrap Stage 1 CLI with accepted SMF degradation. |
| 61 | `release_stage2_llvm_sanity_cold_start_2026-10-03.md` | `## Resolution criteria` | `## Resolution criteria` only — ~15m18s unaccounted cold-start delay in Stage 2 LLVM sanity child remains unattributed/unfixed. |
| 62 | `retained_parse_route_skips_capture_and_resolve_owners_2026-12-09.md` | `## Fix direction` | `## Fix direction` only — `parse_exact_frontend_selected_v1` retained route still skips promoting capture registry and module-resolve memo. |
| 63 | `rt_file_lock_divergent_owner_implementations_2026-11-24.md` | `## Fix direction (owner decision)` | `## Fix direction (owner decision)` only — `runtime_native.c` and `runtime_host_file_exports.c` still export divergent `rt_file_lock`/`rt_file_unlock` contracts. |
| 66 | `seed_bool_unit_always_truthy_in_condition_2026-11-26.md` | `## Fix direction` | `## Fix direction` only — seed interpreter still treats `unit Flag: bool` (`Flag(false)`) as truthy in conditions. |
| 67 | `seed_compact_suite_semicolon_binds_only_first_statement_2026-10-20.md` | `## Fix wanted` | `## Fix wanted` only — Rust seed `parse_inline_or_block` still binds only the first `;`-separated statement on compact `if`/`while` lines. |
| 68 | `seed_interp_dict_remove_is_o_n_2026-11-06.md` | `## Fix direction` | `## Fix direction` only — seed interpreter `Dict.remove` (`IndexMap::shift_remove`) remains `O(n)`. |
| 69 | `seed_interp_inline_if_stmt_path_cost_2026-11-14.md` | `## Fix direction` | `## Fix direction` only — seed interpreter one-line `if c: a else: b` still pays block-scope `exec_if_core` overhead. |
| 70 | `seed_interpreter_missing_spl_externs_adaptive_containers_2026-11-14.md` | `## Fix` | `## Fix` is a 2-line instruction (`diagnosed, not fixed`) — `spl_ordered_key_cmp` and `spl_collection_capture_*` still missing from seed `interpreter_extern`. |
| 72 | `seed_jit_type_alias_captures_same_named_trait_dispatch_2026-11-28.md` | `## Fix in source` | `## Fix in source` removed the unused `type Codegen` alias workaround, while `## Seed bug to fix` (seed JIT `type X = Y` shadowing traits across modules, plus latent `type Backend`) remains open. |
| 74 | `seed_option_question_mark_returns_tagged_int_2026-11-06.md` | `## Fix direction` | `## Fix direction` only — seed `run` engine `?` on `Option<i64>` still returns tagged integer word (`value << 3`). |
| 75 | `seed_reexport_cycle_loses_owner_bindings_2026-11-13.md` | `## Fix direction` | `## Fix direction` only — seed `module_cache.rs` records no `owner_bindings` for modules entered via an `export use` cycle. |
| 76 | `seed_struct_bare_name_shadowing_elf_symbol_2026-11-06.md` | `## Fix direction` | `## Fix direction` only — seed keys struct definitions by bare name (`ElfSymbol` shadowing across `elf_writer.spl` and `elf_parser.spl`). |
| 77 | `seed_tcp_accept_timeout_1ms_sleep_poll_idle_cpu_2026-12-16.md` | `## Fix direction` | `## Fix direction` only — both Rust `rt_io_tcp_accept_timeout` twins still busy-poll with 1 ms sleeps instead of `poll()`. |
| 78 | `seed_test_mode_file_read_unknown_close_value_extern_2026-10-25.md` | `## Fix direction` | `## Fix direction` only — Windows seed `test` mode extern table still lacks `rt_io_file_close_value`. |
| 79 | `seed_test_mode_missing_rt_io_file_open_read_2026-10-24.md` | `## Fix direction` | `## Fix direction` only — Windows seed `test` mode extern table still lacks `rt_io_file_open_read`. |
| 81 | `sfnt_autohint_gsub_sups_style_differs_2026-12-23.md` | `## Fix and test` | `## Fix and test` is proposed work only — `sfnt_glyf.spl` `_af_gsub_claim_style_coverage` `sups` autohint style mismatch vs FreeType remains open. |
| 82 | `shared_macos_seed_predates_when_stripping_showcases_unrunnable_2026-10-04.md` | `## Fix` | `## Fix` is a redeploy instruction only — shared macOS `bin/simple` seed predating `@when` stripping needed redeploy. |
| 83 | `simple_module_const_scalars_need_runtime_init_on_baremetal_2026-09-19.md` | `## Fix wanted` | `## Fix wanted` — baremetal module-level `const` scalars still emit `.bss` `.L_MergedGlobals` + `__module_init_*_dynamic` instead of compile-time folding (only C shim workaround landed). |
| 84 | `slang_kind_runners_reload_model_per_request_2026-11-22.md` | `## Fix direction` | `## Fix direction` only — `slang` pooling/TTS/SD kind runners still reload models from disk per request under interpreter thread-local globals. |
| 85 | `slang_sd_busy_flag_not_released_on_panic_2026-11-22.md` | `## Fix direction` | `## Fix direction` only — `SD_BUSY` gate uses `defer` on normal/early return, but remains unleased on panic unwinding. |
| 87 | `smux_capture_pane_merged_history_2026_11_12.md` | `## Fix direction` | `## Fix direction` only — `smux` `agent_workspace_spec` own-pane broadcast exclusion failure (`OWN_SKIPPED` appearing in owner pane) remains open. |
| 89 | `smux_pane_readline_typed_input_per_char_latency_2026-11-12.md` | `## Fix` | `## Fix` landed ConPTY 4-byte pacing in `#8677`, but `## Re-measurement 2026-11-13: 6.1-6.8 s` exceeded the 5 s spec budget and explicitly set line 109 back to `Status: open`. |
| 93 | `stage4_request_filter_drops_unprefixed_runtime_api_2026-10-20.md` | `## Fix wanted` | `## Fix wanted` — Stage 4 `stage4_live_runtime_requests` filter still drops unprefixed public `runtime.h` symbols like `stdin_read_char` (only `tui_shell.spl` call-site workaround landed). |
| 95 | `test_fixtures_import_unresolved_below_depth4_2026-11-13.md` | `## Fix path` | `## Fix path` only — `use test.fixtures.*` fails module resolution from specs deeper than depth 4 under `test/`. |
| 96 | `tool_code_authority_twin_slower_than_python_2026-11-27.md` | `## Fix direction` | `## Fix direction` only — `tool-code-authority.spl` twin remains ~3.7x slower than Python due to `git hash-object` spawn / missing `rt_file_git_blob_sha1`. |
| 98 | `unguarded_optional_record_to_plain_param_accepted_2026_11_14.md` | `## Fix direction` | `## Fix direction` only — passing unguarded `T?` to a `T` parameter remains `Advisory` (log-only) in default HM profile and unchecked in Rust seed. |

### 2.5 Adjacent Audit Note — `## FIXED` / `## Fixed` Heading Variant Outside the 98-Doc Cohort

Widening Wave 4a's word-bounded regex `\bfix\b` to `\bfix(ed)?\b` across all 638 baseline `unregistered-bug-document` files surfaces 16 additional files containing `## FIXED` / `## Fixed` headings. To keep this PR strictly scoped to the 98-doc cohort, none of those 16 files were edited here, but for `#963` release audit completeness:

- **2 appear genuinely and completely fixed in-body** (candidates for a follow-up 2-line header reconciliation if desired by owner):
  1. `doc/08_tracking/bug/compiler_enum_discriminant_adapter_immutable_array_2026-11-12.md` (`Status: open`, `## FIXED 2026-11-13` — all 15/15 examples in `enum_discriminant_adapter_spec.spl` pass, zero remainders).
  2. `doc/08_tracking/bug/seed_jit_hir_positional_after_named_arg_2026-11-04.md` (`Status: open (compiler)...`, `## Fixed — 2026-11-05 (PR #6890)` — `bind_named_call_args` fixed with Rust regression `positional_args_after_named_fill_lowest_unfilled_slots` and 61/61 named-argument tests passing).
- **3 have landed primary fixes with explicit in-body remainders or seed-redeploy notes** (`compiler_collection_builtin_typed_array_resolution_2026-11-12.md`, `compiler_seed_cranelift_cross_module_call_abi_2026-11-12.md`, `compiler_seed_missing_array_reserve_2026-11-12.md`).
- **11 are multi-item ledgers/investigations with explicit `## Open...` / `## Still blocked...` sections** (`browser_4k_whole_module_dejit_name_collisions_2026-10-04.md`, `browser_real_site_rendering_gaps_2026-10-04.md`, `p3_to_p3_shard_worker_av_surface_build_and_closure_divergence_2026-11-23.md`, `phase2_product_queue_residuals_2026-11-12.md`, `seed_native_cross_module_wrong_values_found_by_cache_probes_2026-12-09.md`, `stage2_windows_frontend_hir_cold_receipt_perf_2026-10-16.md`, `test_runner_kinds_windows_seed_audit_2026-11-16.md`, `web_layout_cascade_selector_paint_chrome159_round4_divergences_2026-11-15.md`, `windows_phase1_stage2_not_yet_completed_2026-09-27.md`, `wp17_quote_invoice_owner_gaps_2026-12-09.md`, plus `simple_lsp_mcp_inproc_symbols_rss_and_latency_2026-11-22.md` which already has `Status: partially fixed`).

---

## 3. Complete Classification of the 14 Legacy `bug_db.sdn` Rows Without Exact `.md` Documents

At baseline `eff989ea3424d`, out of `1,382` `bug-row-without-exact-document` findings, `1,368` correspond to sharded `doc/08_tracking/bug/db/<id>.sdn` records and **14** reside directly in monolithic `doc/08_tracking/bug/bug_db.sdn` without a shard. Note that **2 of these 14** (`#7` and `#10` below) are **already resolved by verified 1:1 `bug_alias` mappings in companion PR `#22446`**, leaving only **12** unmapped legacy rows once `#22446` merges (`8 closed`, `1 verification_pending`, `3 open`). Per policy, no synthetic `.md` files were fabricated and no DB rows were deleted:

| # | Legacy `bug_db.sdn` ID | Sev | DB Status | `bug_db.sdn` Lines | Classification & Exact Disposition |
|---:|---|---|---|---:|---|
| 1 | `native_parser_nested_quotes_in_interpolation_2026_10_19` | `P2` | `closed` | `17, 772, 1695, 1889` | **Closed stale DB-only record** (closed 2026-11-04: `h1_client.spl:649` no longer interpolates; also in `triage_20261027/evidence_v3/lane05_accepted.md`). No standalone `.md` authored. |
| 2 | `seed_windows_duplicate_rt_secure_temp_dir_set_parent_2026_11_03` | `P1` | `closed` | `13, 767` | **Closed `NOT REPRODUCIBLE` DB-only record** (closed same day 2026-11-03 after Windows `clang-cl` verification). Full evidence lives in `bug_descriptions` line 13. |
| 3 | `scv_db_evidence_hydrate_100mib_sha256_timeout_on_seed_2026-12-19` | `P3` | `closed` | `916, 1521` | **Closed with in-DB evidence** (fixed 2026-12-21 by `978e21c03dd` `rt_sha256` stream; `scv_db_evidence_hydrate_it_spec.spl` 4/4 PASS in 8 s, 154 MB RSS). Pre-shard December `bug_db.sdn` row. |
| 4 | `seed_lexer_double_close_brace_in_string_collapses_2026-11-03` | `P2` | `closed` | `717, 1512` | **Closed `by-design` DB-only record** (closed 2026-11-04: `}}` is the literal `}` escape in interpolated strings; raw `'...'` strings serve JSON). |
| 5 | `stage2_compiler_cli_build_exceeds_14400s_row_timeout_aarch64_2026-12-20` | `P1` | `open` | `915` | **Active `open` DB-only record** (Linux aarch64 `thor` Stage 2 `compiler_cli_build` 4,480-module 2-worker build hit `14400 s` row timeout at `b03117070dc`). Genuine open P1 bootstrap-perf/timeout decision; keep open. |
| 6 | `md_slugify_string_corruption` | `P1` | `closed` | `794, 1576` | **Closed historical row covered by multi-bug umbrella `.md`** (filed 2026-06-12, closed 2026-09-13 in `doc/08_tracking/bug/bug_db_oldest_rows_reverified_2026-09-13.md`; cannot 1:1 `bug_alias` an umbrella doc). |
| 7 | `deferred_optional_tuple_owner_2026_10_11` | `P1` | `closed` | `29, 783, 1559-1561` | **RESOLVED in companion PR `#22446`** — exact 1:1 `bug_alias` from `doc/08_tracking/bug/c37_deferred_optional_tuple_owner_2026-10-11.md` (GitHub issue `#3051`). |
| 8 | `interp_flat_fn_table_load_config_shadowed_2026-11-03` | `P2` | `closed` | `727, 1513` | **Closed `premise outdated` DB record + multi-item handoff mention** (closed 2026-11-05 with `cross_module_name_collision_resolution_spec.spl` 3/3; mentioned in multi-bug `handoff_seed_devhub_caret_lib_2026-11-04.md`). |
| 9 | `md_diag_tuple_element_corruption` | `P1` | `closed` | `793, 1575` | **Closed historical row covered by multi-bug umbrella `.md`** (filed 2026-04-14, closed 2026-09-13 in `doc/08_tracking/bug/bug_db_oldest_rows_reverified_2026-09-13.md`; cannot 1:1 `bug_alias` an umbrella doc). |
| 10 | `stringlit_optional_array_owner_2026_10_11` | `P1` | `closed` | `30, 784, 1562-1564` | **RESOLVED in companion PR `#22446`** — exact 1:1 `bug_alias` from `doc/08_tracking/bug/stringlit_optional_array_type_substitution_2026-10-11.md` (GitHub issue `#3049`). |
| 11 | `item07_containers_ac05_ac07_ac08_unimplemented_2026-12-19` | `P3` | `open` | `917` | **Active `open` DB-only record** (`test/03_system/seven_items_pending/item07_containers_spec.spl` AC05/AC07/AC08 `NOT_IMPLEMENTED`; owner scope decision). Keep open. |
| 12 | `scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21` | `P2` | `verification_pending` | `914` | **Active `verification_pending` DB-only record** (fixed by `#19133` with seed specs `scv_pack_v2` 13/13, `scv_delta_pack` 8/8, `scv_network_remote` 18/18, `scv_allocation_bounds` 4/4; pending native run). Keep tracked. |
| 13 | `match_bare_ident_const_irrefutable` | `P2` | `closed` | `40, 795, 2018` | **Closed duplicate semantic row in `bug_db.sdn`** — `bug_db.sdn:795` cites `doc/08_tracking/bug/match_bare_ident_const_irrefutable_2026-07-20.md`, which is already bound to sibling closed row `match_bare_ident_const_irrefutable_2026-07-20` (`bug_db.sdn:1165`). Aliasing the `.md` to both would trip `duplicate-bug-semantic-id`; requires owner decision on retiring duplicate closed row. |
| 14 | `scv_fallback_parser_version_not_bumped_after_tail_node_fix_2026-12-19` | `P3` | `open` | `918` | **Active `open` DB-only record** (`#18474` removed phantom trailing-newline fallback node without bumping `builtin` version in `scv/parser.spl:207`; owner cache-invalidation decision). Keep open. |

---

## 4. Perf / Memory / Storage Impact

| Metric | Before (`eff989ea3424d`) | After (Wave 4b) | Delta |
|---|---:|---:|---:|
| `check-tracking-doc-registration.shs` wall time (warm) | `2.10s` (`1.82s` user, `0.15s` sys) | `2.45s` (`1.63s` user, `0.17s` sys) | `+0.35s` wall / `-0.17s` CPU (`O(1)` unchanged) |
| `check-tracking-doc-registration.shs` peak RSS (`/usr/bin/time -v`) | `45,872 KiB` | `45,816 KiB` | `-56 KiB` |
| `doc/08_tracking` directory size (`du -sb`) | `112,026,335 B` | `112,069,981 B` | `+43,646 B` (`~+42.6 KiB`) (17 header lines + this evidence doc; `0` `.sdn`/`.csm` churn) |
| `doc/08_tracking` file count (`find ... -type f`) | `20,212` files | `20,213` files | `+1` file (`rel100_c6_todo952_stale_headers_2026-12-30.md`) |
