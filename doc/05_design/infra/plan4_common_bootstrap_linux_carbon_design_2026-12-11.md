# Carbon Detail Design v1 — Plan 4: Common Bootstrap on Linux (`release/1.0.0`)

**Date:** 2026-12-11 (KST)
**Status:** Active Design (`release/1.0.0`, synced `f53641eedff`)
**Source Decision Plan:** [plan4_common_bootstrap_linux_plan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md)
**Carbon Replan:** [plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md)
**Carbon Architecture v1:** [plan4_common_bootstrap_linux_carbon_v1.md](../../04_architecture/infra/plan4_common_bootstrap_linux_carbon_v1.md)

---

## 1. Strict-V1 SDN Schemas (`sdn_parse_strict_v1`)

All Plan 4 stage telemetry, row closure receipts, and daily reconciliation tables follow `sdn_parse_strict_v1` (`schema_version: 1`, quoted scalars containing `:` or `=`, `d.keys().len()` in decoders, zero implicit JSON default).

### 1.1 Stage Receipt (`simple.plan4.stage-receipt/v1`)

```sdn
schema: "simple.plan4.stage-receipt/v1"
schema_version: 1
plan_id: "plan4-common-bootstrap-linux"
source_commit: "f53641eedff"
host_triple: "x86_64-unknown-linux-gnu"
backend: "llvm"
stage: "phase2"
producer_path: "build/stage2/simple"
producer_sha256: "<64-hex>"
hello_exit: 0
hello_stdout: "hello"
elapsed_seconds: 0
peak_rss_kib: 0
disk_bytes: 0
first_failure: ""
test_executed: 0
test_passed: 0
test_failed: 0
published_for_plans: "plan2,plan3"
```

### 1.2 Row Closure Receipt (`simple.plan4.row-closure/v1`)

```sdn
schema: "simple.plan4.row-closure/v1"
schema_version: 1
tracker: "Bug"
row_id: "parser_parity_if_expression_else_indent_2026-11-15"
owner: "plan4-w2"
source_commit: "<sha>"
artifact_sha256: "<sha256>"
host_backend: "x86_64-unknown-linux-gnu/llvm"
min_stage: "phase2"
reproducer_spec: "test/01_unit/compiler/10.frontend/parser_if_expr_indented_else_spec.spl"
prevention_spec: "test/01_unit/compiler/10.frontend/parser_if_expr_indented_else_prevention_spec.spl"
test_passed: 0
test_failed: 0
repair_cycles: 1
disposition: "fixed"
```

### 1.3 Daily Reconciliation Table (`simple.plan4.daily-reconcile/v1`)

```sdn
schema: "simple.plan4.daily-reconcile/v1"
schema_version: 1
reconcile_date: "2026-12-11"
baseline_commit: "f53641eedff"

entries |tracker, row_id, priority, status, routed_plan, reason|
    TODO, "1142", "P2", "open", "plan4", "remaining common bootstrap"
```

---

## 2. Complete 76-Record Audited Master Engineering Register (`26` TODOs + `50` Bugs)

Every open row from [plan4_common_bootstrap_linux_plan_2026-12-11.md](../../03_plan/release/1.0.0/plan4_common_bootstrap_linux_plan_2026-12-11.md) is accounted for exactly once below, grouped by minimum required stage / Carbon execution wave (`11 + 8 + 11 + 17 + 12 + 16 + 1 = 76` rows).

### 2.1 Wave `P4L-W0` / `W4` — Tracker Desync, Blocked, Stale & Cross-Host Tails (`11` Bugs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| Bug | `bootstrap_diagnostic_multifile_check_startup_blocker_2026-08-02` | P3 | `3 -> W4 (Close)` | `.md` already `Closed 2026-11-11 — SUPERSEDED` (`check_entry.spl` chunked workers); DB row still `open`. | `compiler_driver` | `src/app/cli/check_entry.spl`; close shard with distinct reproducer + prevention specs. |
| Bug | `docker_cross_language_profile_native_link_2026-06-08` | P3 | `3 -> W4 (Close)` | `.md` already `STALE 2026-11-11` (obsolete June wrapper premise); DB row still `open`. | Infra / Scripts | `scripts/check/`; close shard with distinct reproducer + prevention specs. |
| Bug | `interp_private_names_selfhost_check_2026-11-09` | P2 | `2 -> Blocked (Stage3/4)` | DB explicitly `BLOCKED-EVIDENCE` (awaits Stage-2/3 binary check of `module_import_resolution.spl`). | `compiler_hir` | `src/compiler/20.hir/module_import_resolution.spl`; eject to blocked/deferred until Stage-3 check runs. |
| Bug | `retained_manual_system_link_old_seed_abi_2026_10_25` | P2 | `4 -> Blocked (Stage4)` | `.md` `BLOCKED 2026-11-11` (`@workaround` route; awaits full Stage-4 ordinary linker proof). | `compiler_codegen` | `doc/08_tracking/bug/p4_retained_manual_route_2026_10_25.md`; retain until P4b link closure. |
| Bug | `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21` | P3 | `3 -> Blocked (Stage3)` | `.md` `BLOCKED 2026-11-11` (`p3-comp9`, awaiting Stage-3 HIR lowering trace). | `compiler_hir` / `compiler_driver` | `src/compiler/80.driver/`; retain until Stage-3 trace unblocks. |
| Bug | `stage3_no_gc_parse_hir_retention_2026-08-25` | P3 | `3 -> Blocked (Stage3)` | `.md` `BLOCKED` (stage-chain probe, `2026-11-11`); needs Stage-3 no-GC parse/HIR RSS run. | `compiler_front` / `compiler_hir` | `src/compiler/10.frontend/`, `20.hir/`; probe under `MemoryMax=64G`. |
| Bug | `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05` | P3 | `3 -> Blocked (Stage3)` | `.md` `BLOCKED 2026-11-11` (`p3-comp9`, worker killed non-OOM during typecheck). | `compiler_hir` | `src/compiler/30.types/`; retain until Stage-3 worker trace unblocks. |
| Bug | `vhdl_manifest_selfhosted_test_runtime_misrouted_2026-08-12` | P3 | `TBD -> Blocked (Stage4+VHDL)` | `.md` `BLOCKED` (`2026-11-11`, requires self-hosted test runtime + VHDL toolchain). | `compiler_codegen` | `src/compiler/70.backend/backend/vhdl*`; coordinate with VHDL/Stage-4 lane. |
| Bug | `gui_web_2d_vulkan_renderdoc_blockers_2026-06-23` | P2 | `TBD -> Cross-Host (P5+GPU)` | Needs live Vulkan + RenderDoc `.rdc` capture artifacts (`RDOC` magic). | `simple_gc_async_mut` / `app` | `scripts/setup/setup-gui-web-2d-vulkan-env.shs`; delegate to Vulkan host owner. |
| Bug | `tiny_ui_web_wm_integration_blockers_2026-08-14` | P3 | `TBD -> Cross-Host (P4+Targets)` | `.md` blockers B-1..B-14 require admitted pure-Simple runtime + H4/RV32/S0 targets. | `simple_common` / UI | Retain Plan 4 ownership; delegate target execution to Tiny/WM owner. |
| Bug | `starfive_dtb_policy_rv64_object_link_2026-08-20` | P3 | `TBD -> Cross-Host (RV64)` | Requires RV64 freestanding object emission & StarFive DTB target verification. | `compiler_codegen` | Delegate RV64 object/target execution to RISC-V owner. |

### 2.2 Wave `P4L-W1` — Phase-1 Rust Seed Crossover Batch (`8` Rows: `5` Bugs + `3` TODOs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| Bug | `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10` | P2 | `TBD -> P1 (W1)` | Open; sibling of `#15966`/`#15971` on write check (`stmt_lowering.rs:4474`). | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs`; `cargo test` + SPipe specs. |
| Bug | `seed_bound_closure_direct_call_not_checked_2026-12-10` | P2 | `TBD -> P1 (W1)` | Open; direct call of bound lambda local bypasses `fn_local_resolved_sigs` (`calls.rs:542`). | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`; `cargo test` + SPipe specs. |
| Bug | `seed_closure_alias_escapes_fn_signature_binding_2026-12-10` | P2 | `TBD -> P1 (W1)` | Open; `val g = e` copies signature separately (`control.rs:547`). | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/expr/control.rs` + `context.rs`; alias-origin map. |
| Bug | `seed_named_fn_array_literal_result_false_e1003_2026-12-10` | P2 | `TBD -> P1 (W1)` | Open; unannotated named fn returning `[]` fails `judge_pending_fn_result_checks` (`calls.rs:437`). | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs`; `literal_result_fits` check. |
| Bug | `jit_error_paths_followups_2026-12-03` | P2 | `TBD -> P1 (W1/W6)` | Open follow-ups: 3% perf bar, live array loop, tuple OOB, bootstrap verify. | Phase-1 Seed + Driver | `src/compiler_rust/compiler/src/codegen/` & `driver/`; verify perf + parity regressions. |
| TODO | `1121` | P3 | `1 -> P1 (W1)` | Open; partially narrowed by open PR `#15982` (untyped lambda boxing / function-wide unification). | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs:4241`; sync after `#15982`. |
| TODO | `1134` | P3 | `TBD -> P1 (W1)` | Open; narrow-int (`i8/i16/i32/u*`) range check missing at `let`, call args, `if`/`match` returns. | Phase-1 Seed | `src/compiler_rust/compiler/src/hir/lower/expr/calls.rs:1` & `stmt_lowering.rs`. |
| TODO | `1141` | P3 | `TBD -> P1 (W1)` | Open; bodied `@extern(runtime, rt_x) fn f(): <body>` diverges across native-build vs JIT/pure-Simple. | Phase-1 Seed + `compiler_mir` | `src/compiler_rust/compiler/src/pipeline/native_project/mangle.rs:454`; align or reject. |

### 2.3 Wave `P4L-W2` / `W3` — Phase-2 Trust Root, Parser, Borrow, Platform & Worker Pricing (`11` Rows: `8` Bugs + `3` TODOs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| Bug | `parser_parity_if_expression_else_indent_2026-11-15` | P2 | `2 -> P2 (W2 Fix)` | Open; pure-Simple parser rejects `else:` indented under `val`/`var` binding. | `compiler_front` | `src/compiler/10.frontend/core/parser_stmts.spl:2746`; fix + 2 SPipe specs. |
| Bug | `char_literal_lexer_switch_staged_2026-11-03` | P2 | `2,3 -> P2/P3 (W6)` | Implemented behind gate (OFF); activation awaits passing Stage-3 self-build. | `compiler_front` | `src/compiler/10.frontend/core/lexer*`; activate only after Stage-3 green. |
| Bug | `text_len_codepoint_switch_2026-11-03` | P2 | `2 -> P2/P3 (W6)` | Residual rule-2 `.len()` migration + Stage-2/3 parity open. | `simple_common` / `compiler_*` | `src/lib/` + `src/compiler/`; run codepoint switch parity suite. |
| Bug | `specs_assert_against_nonexistent_product_paths_2026-08-10` | P2 | `2 -> P2 (W5 Fix)` | Open; specs asserting on missing paths pass vacuously. | `test/` / Tooling | Audit & fix compiler/bootstrap spec product paths + path-existence spec. |
| Bug | `stage2_binary_vulkan_backend_init_segfault_2026-08-09` | P2 | `2 -> P2/Cross-Host` | Needs Stage-2/3 binary + Vulkan host to bisect `VulkanBackend.init` segfault. | `simple_gc_async_mut` / `compiler_codegen` | `src/lib/gc_async_mut/gpu/`; probe on Vulkan host once Stage-2/3 built. |
| Bug | `platform_module_shadowing_and_unknown_import_segv_2026-09-01` | P3 | `2 -> P2 (W3 Fix)` | Defects 2 & 3 fixed; Defect 1 (`platform.spl` vs `platform/__init__.spl`) still live. | `simple_nogc_sync_mut` | `src/lib/nogc_sync_mut/platform{.spl,/__init__.spl}`; unify + 2 SPipe specs. |
| Bug | `readonly_struct_receiver_copy_registry_exhaustion_2026-08-12` | P3 | `2 -> P2 (W6)` | Open; requires explicit receiver kind in Rust/Simple HIR or function-scoped copy ownership. | Phase-1 + `compiler_hir` | `src/compiler/20.hir/`, `src/compiler_rust/`; Stage-2/3 closure test. |
| Bug | `deployed_simple_runtime_missing_blocks_mcdc_rt_hal_2026-08-25` | P3 | `2,3 -> P2/P3 (W6)` | Deployment admission state blocking MC/DC RT-HAL verification. | Bootstrap / `simple_common` | Clears once Stage-2/3/4 pure-Simple `simple` deploys (`P4L-W6`). |
| TODO | `1129` | P2 | `2 -> P2 (W3)` | Open; Stage-2 `compiler_cli_build` failed on `sdn.spl`, `primary_attach_v1.spl`, `driver_public_compile_backends.spl`. | `compiler_codegen` / `compiler_driver` | Probe on Stage-2 `simple`, fix HIR/type errors, update row `1129`. |
| TODO | `881` | P2 | `2 -> P2 (W3 Fix)` | Open; `compiler_cli_build` 30 GiB worker estimate vs 12 GiB measured RSS hits 14,401s cap. | `app-cli` / `compiler_driver` | `src/app/cli/{file_worker_pool_refusal,shard_mem_clamp}.spl`; re-price to 12 GiB. |
| TODO | `439` | P2 | `2 -> P2 (W6)` | Open; `stage2_codegen_memory_per_module_todo_spec.spl` has 3 `fail()` assertions. | `compiler_codegen` / `compiler_driver` | Free per-module MIR/codegen arenas after object emission. |

### 2.4 Wave `P4L-W2` / `W6` — Phase-3 / P4a Self-Hosted Debug, Borrow, MIR & Stage-3 Bugs (`17` Rows: `14` Bugs + `3` TODOs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| TODO | `437` | P2 | `2,3 -> P3 (W6)` | `first_object_latency_stage2_spec` 8/8 PASS; `todo_spec` awaits `<= 10s` warm Stage-3/4 re-measure. | `compiler_driver` | `src/compiler/80.driver/` + SCV warm refresh; measure on Stage-3/4. |
| TODO | `440` | P2 | `3 -> P3 (W6)` | `large_array_literal_modules_todo_spec` has 4 `fail()` assertions (constant-global lowering). | `compiler_codegen` | `src/compiler/70.backend/`; implement linear constant-global array-aggregate lowering. |
| TODO | `923` | P2 | `3 -> P3 (W6)` | Only Stage-3 self-host/seed parity for top-level `@sffi resource` syntax (`resource_sffi_pilot_spec`). | `compiler_front` / `compiler_mir` | Execute `resource_sffi_pilot_spec.spl` on Stage-3 self-hosted compiler. |
| Bug | `cross_module_public_symbol_collisions_2026-08-16` | P3 | `3 -> P3 (W6)` | Residual rename/unify rows need Stage-3 symbol census. | `compiler_hir` / `compiler_codegen` | Run Stage-3 symbol collision census & fix remaining clashes. |
| Bug | `effect_glass_screenshot_specs_exceed_solo_timeout_2026-08-19` | P3 | `3 -> P3/P4 (W6)` | `test/02_integration/rendering/` W=400 H=300 exceeds 1800s solo timeout; no `@timeout_secs`. | `app` / Rendering | Optimize software/GPU loop or partition fixture + add bounded `@timeout_secs`. |
| Bug | `robust_lint_lane_scan_latency_2026-08-21` | P3 | `3 -> P3 (W6)` | Robust lint scan over `src/lib/nogc_async_mut` timed out before terminal verdict. | `compiler_codegen` (`90.tools/lint`) | Profile & bound `simple lint` directory scan complexity. |
| Bug | `simpleos_stage3_native_ast_mode_cache_segfault_2026-08-20` | P3 | `3 -> P3 (W6)` | Stage-3 native compiler corrupted cross-file parser state under AST mode cache. | `compiler_front` / `compiler_driver` | Verify with `FLAT_POOL_CODEC_VERSION` v20 (`PR #15983`) on Stage-3. |
| Bug | `stage2_per_module_codegen_scales_with_closure_2026-11-02` | P3 | `3 -> P3 (W6)` | Residual O(module) capsule MIR re-identity x3 per module; needs Stage-3 perf budget run. | `compiler_mir` / `compiler_driver` | Deduplicate capsule MIR re-identity and run Stage-3 perf spec. |
| Bug | `stage3_f030_final_parse_marker_rss_growth_2026-08-08` | P3 | `3 -> P3 (W6)` | Stalls after final parser-progress marker while RSS grows during Stage-3 self-host. | `compiler_front` / `compiler_hir` | Capture Stage-3 heap profile past `f030` under `MemoryMax=64G`. |
| Bug | `stage3_mir_runtime_error_trace_segv_2026-08-15` | P3 | `3 -> P3 (W6)` | Stage-3 MIR lowering SIGSEGV after `RuntimeError` call trace. | `compiler_mir` | Reproduce on Stage-2 (`stage2-admitted/simple`) & fix MIR error-trace frame. |
| Bug | `stage3_mir_values_equal_segv_after_full_hir_2026-08-25` | P3 | `3 -> P3 (W6)` | Stage-3 self-host SIGSEGV lowering `values_equal` after full HIR. | `compiler_mir` | Reproduce `values_equal` lowering on Stage-2 & fix aggregate copy/ABI. |
| Bug | `stage3_post_parse_surface_window_has_no_receipts_2026-08-17` | P3 | `3 -> P3 (W6)` | Receipts half fixed in `driver_source_parse_retained.spl`; post-parse progress hang open. | `compiler_driver` | Profile post-parse surface window on Stage-3 build. |
| Bug | `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25` | P3 | `3 -> P3 (W6)` | Stage-3 HIR import/materialization & nested-pattern lowering errors block MC/DC RT-HAL. | `compiler_hir` | Fix HIR surface freeze lowering & unblock MC/DC RT-HAL spec. |
| Bug | `bootstrap_stage3_surface_driver_segfault_2026-08-12` | P3 | `2,3 -> P3 (W6)` | Stage-2 segfaulted parsing Stage-3 driver surface in `packed-memory-build8`. | `compiler_front` / `compiler_driver` | Re-test with current Stage-2 `simple` (`MemoryMax=64G`). |
| Bug | `undeclared_imported_symbols_census` | P2 | `TBD -> P3 (W6)` | Hard-error gate waits on `2,501`-entry / `621`-file census burn-down (`35.semantics/resolve.spl`). | `compiler_hir` | Run `scripts/audit/undeclared-imported-symbols*` & burn down missing exports. |
| Bug | `resolve_methods_never_runs_on_real_compile_path_2026-09-01` | P3 | `TBD -> P3 (W6)` | Quiet pass gated behind `SIMPLE_RESOLVE_METHODS=1` (`driver_hir_pipeline_passes.spl:71`); default OFF. | `compiler_hir` / `compiler_driver` | Fix remaining diagnostics & enable `resolve_methods` by default. |
| TODO | `1138` | P3 | `TBD -> P3 (W2 Fix + W6)` | `(a)` prescan & surface callable-origin `@extern` link-name gaps + `(c)` pure-Simple `native-build` verify. | `compiler_mir` | `module_lowering.spl:2503` + `provider_metadata.spl:383` (W2 fix) + P3 native-build test. |

### 2.5 Wave `P4L-W4` / `W6` — Phase-4b Release Full-CLI, Link Closure & Retired Specs (`12` Rows: `7` Bugs + `5` TODOs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| Bug | `bootstrap_stage4_segfault_and_native_all_60s_file_timeout_2026-08-17` | P3 | `3,4 -> P4b (W6)` | Stage-4 `load_sources` segfault + 60s default per-file timeout in `native_all`. | `compiler_driver` | Re-verify under `phase4.shs` (`--file-worker-batch=64`) & adjust per-file budget. |
| Bug | `stage4_bootstrap_receipt_planner_unavailable_2026-08-15` | P3 | `3,4 -> P4b (W6)` | Open; needs Stage-4 planner verification against `bootstrap_planner_v2_verify`. | `compiler_driver` / Bootstrap | Verify `phase4.shs` `//bootstrap:stage4` receipt emission. |
| Bug | `stage4_cli_entry_closure_resolver_probe_unverified_2026-07-26` | P3 | `3,4 -> P4b (W6)` | Open; needs manifest-attested full CLI entry-closure resolver run. | `compiler_driver` | Run Stage-4 CLI closure probe & verify `CLI_MAIN_CLOSURE_CEILING <= 1669`. |
| Bug | `stage4_full_cli_unlinkable_579_unresolved_runtime_symbols_2026-09-01` | P3 | `3,4 -> P4b (W6)` | Open; 579 codegen-emitted runtime symbols undefined during Stage-4 full-CLI link. | `compiler_codegen` / `compiler_driver` | Reconcile with `v2-pure-simple` (`PR #15985`), `TODO 895`, & `#15974`. |
| Bug | `stage4_link_undefined_peer_symbols_2026-07-28` | P3 | `3,4 -> P4b (W6)` | Open; Stage-4 one-binary link undefined peer-code symbols post-archive. | `compiler_codegen` / `compiler_driver` | Verify under `phase4.shs` (`one-binary` + `StaticUnits` linkage). |
| Bug | `windows_scv_inventory_cold_init_memory_2026-11-07` | P2 | `3,4 -> P4b (Cross-Host)` | `native-build` child JIT-loads compiler closure (~4.9 GB / ~125s); blocked on P3 deploy. | `app-cli` / `compiler_driver` | Measure cold-init RSS after Stage-3/4 compiled worker deploy; confirm on Windows. |
| Bug | `ora_batch_aa_pre_existing_red_specs_2026-08-26` | P3 | `3,4 -> P4 (W6)` | Pre-existing red specs from sspec modernization batch awaiting Stage-3/4 runner. | `test/` | Re-run batch `ora_batch_aa` specs on admitted Stage-4 runner & fix regressions. |
| TODO | `171` | P3 | `4 -> P4 (W6)` | `FrontendFacetV1` still absent from `src/compiler/10.frontend/core/frontend.spl`. | `compiler_front` | Integrate `FrontendFacetV1` result-returning parse API + Stage-4 CLI test. |
| TODO | `976` | P3 | `TBD -> P4 (W6)` | Retired backend/file-rename ABI bootstrap spec examples await feature reland. | `test/` / `compiler_codegen` | Restore spec examples under `test/` once Stage-4 ABI lands. |
| TODO | `977` | P3 | `TBD -> P4 (W6)` | Retired HIR lowering & newunit pool reset bootstrap spec examples await reland. | `test/` / `compiler_hir` | Restore HIR lowering specs under `test/` and run on Stage-4. |
| TODO | `978` | P3 | `TBD -> P4 (W6)` | Retired module-surface streaming bootstrap spec examples await reland. | `test/` / `compiler_driver` | Restore streaming specs under `test/` and run on Stage-4. |
| TODO | `979` | P3 | `4 -> P4 (W6)` | Retired Stage-4 tooling bootstrap spec examples await reland. | `test/` / `app-cli` | Restore Stage-4 tooling specs under `test/` and run on Stage-4. |

### 2.6 Wave `P4L-W2` / `W4` / `W5` / `W6` — Phase-5 Essentials, Test Runner, Runtime & App Tails (`16` Rows: `8` Bugs + `8` TODOs)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| TODO | `1142` | P2 | `5 -> P5 (W2 Fix)` | `simple_build_runner` `nogc_strict` short-borrow escape at `verified_cas_store.spl:726,783,799`. | `compiler_mir` / `compiler_driver` | Fix in `borrow_check/mod.spl` / `verified_cas_store.spl` + SPipe spec + Stage-5 build. |
| TODO | `510` | P2 | `4 -> P5 (W6)` | `text_accum_release_v1` landed; P4 tiny-spec tree RSS `<= 3.5 GiB` awaits Stage-4/5 CLI. | `compiler_mir` / `app-test` | Run `systemd-run --user --scope -p MemoryMax=24G` `tiny_spec` gate on P4/P5 binary. |
| TODO | `895` | P2 | `TBD -> P4/P5 (W6)` | Drive `sffi_hir_call_rows` from CLI/driver across backends; run 3 specs on native binary. | `compiler_codegen` (`90.tools/sffi_audit`) | Wire driver CLI entrypoint & run 3 `sffi_hir_call_rows` specs natively. |
| TODO | `957` | P2 | `TBD -> P5 (W6)` | `compiler-sync-io-audit` closed (`PR #15953`); remaining packaging/perf/doc debt is runtime-held. | `compiler_*` / `doc/` | Reconcile remaining maintenance rows after Stage-4/5 runtime admission. |
| TODO | `324` | P3 | `TBD -> P5 (W4 Fix)` | `~29` non-mechanical check scripts & CI `SIMPLE_BIN` gating still lack `require-self-hosted.shs`. | `scripts/check/` | Convert fail-open check scripts (zero raw `uname`; seed exits `2`). |
| TODO | `330` | P3 | `4 -> P5 (W6/Cross-Host)` | macOS slice (`TODO 331`) closed; non-macOS REQ-005/006/007/011/014, live cgroup & Win Job rows open. | `app-test` / `simple_nogc_async_mut` | Qualify Linux live cgroup fixtures & Stage-4 manual regeneration. |
| TODO | `973` | P3 | `TBD -> P5 (W6/Cross-Host)` | OS keyring/DPAPI/Keychain store + live SSH enrollment + self-hosted specs pending. | `app/llm_caret` / Orchestration | Qualify Linux secret-service / SSH enrollment on Stage-4/5 binary. |
| TODO | `975` | P3 | `4 -> P5 (W6/Cross-Host)` | `rt_array_extend_i64` fixed on macOS (`PR #15960`); Linux Stage-4 interpreter & Win `wait_readable` open. | `app-test` / Runtime | Re-run piped stderr/process specs on Stage-4 Linux interpreter. |
| TODO | `988` | P3 | `TBD -> P5 (W6)` | Partial cleanup landed (`host_compositor_core.spl:2318`); minimized retention, SimpleOS offload & p50 open. | `simple_gc_async_mut` / GPU | Measure self-hosted p50 + cache release on Stage-4/5 binary. |
| TODO | `990` | P3 | `TBD -> P5 (W6)` | `hot_swap_pin.spl` landed; ABI-change state migration & OS-thread pin/reclaim stress spec open. | `compiler_driver` (`99.loader`) | Implement ABI migration + stress spec on non-seed Stage-4 runtime. |
| Bug | `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28` | P3 | `TBD -> P1/Runtime (W5 Fix)` | `rt_string_char_code_at` (`runtime_native.c:2731`) falls back to `O(i)` UTF-8 walk after 1st non-ASCII byte. | C Runtime + Rust Twin | Add TLS `(ptr, len, char_idx, byte_off)` resume cache + 2 SPipe specs + close shard. |
| Bug | `layout_gpu_semantic_device_boundary_2026-07-31` | P3 | `4 -> P5 (W6)` | Partial bounded device slices; complete GPU layout semantic/device boundary on Stage-4 runtime. | `simple_gc_async_mut` | `src/lib/gc_async_mut/gpu/browser_engine/`; qualify on GPU-capable Stage-4/5 host. |
| Bug | `formal_verification_2_0_execution_linkage_and_test_runtime` | P3 | `TBD -> P4/P5 (W6)` | Pure frontend retains formal metadata; execution linkage & test runtime await Stage-4/5. | `compiler_front` / `app-test` | Wire formal verification execution linkage & run SPipe suite on Stage-4/5. |
| Bug | `simple_frontend_profile_runtime_unavailable_2026-09-03` | P3 | `TBD -> P4/P5 (W6)` | Tiny frontend profiling unavailable in admitted release runtime. | `compiler_front` / `app-cli` | Verify frontend profile command against admitted Stage-4 release CLI. |
| Bug | `simpleos_native_performance_campaign_runtime_admission_blocked_2026-08-20` | P3 | `3,4 -> P5 (W6/Cross-Host)` | Needs receipt-admitted self-hosted Stage-4 runtime + NFR-002/003 op-count execution. | Runtime / SimpleOS | Execute native perf campaign once Stage-4 runtime is admitted. |
| Bug | `web_draw_ir_8k_frame_switch_native_build_timeout_2026-08-11` | P3 | `TBD -> P5 (W6)` | Partial fix landed (`compositor_engine2d.spl`); native 8K execution timed out. | `app` / Rendering | Profile native 8K frame-switch compile+run on admitted Stage-4/5 binary. |

### 2.7 Wave `P4L-W7` — Phase-6/7 Backend & Internal Linker (`1` Row: `TODO 804`)

| Tracker | ID | Prio | Snap Phase -> Resolved | Live `release/1.0.0` Audit State | Carbon Pack / Unit | Primary Source Owner & Gate |
|---|---|---|---|---|---|---|
| TODO | `804` | P2 | `TBD -> P7 (W7)` | **Live discovery:** `scripts/bootstrap/phase7.shs` already implements `SIMPLE_LINKER=internal` relinking of `simple`, `simple-debug`, Stage-5 tools, and `bootstrap_hello_world.spl` (stale note said unimplemented). | `compiler_driver` / `compiler_codegen` | Run `phase7.shs` on admitted P4 `simple` (`MEMORYMAX=64G`) & fix any linker defect surfaced. |

---

## 3. Stage Execution, Worktree Cache Seeding & Batch Bisection Algorithms

### 3.1 Canonical Linux x86-64 Producer Commands (`bootstrap.shs`)

1. Pre-flight check (zero compile):
   - `sh scripts/check/fast-verify-bootstrap-scripts.shs`
   - `sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --dry-run`
   - `sh scripts/bootstrap/bootstrap.shs --from=1 --to=7 --with-p6 --with-p7 --path-check`
2. Phased build execution inside `systemd-run --user --scope -p MemoryMax=64G`:
   - Phase 1–2 (only when Rust seed changed in `P4L-W1`): `sh scripts/bootstrap/bootstrap.shs --from=1 --to=2 --output=/tmp/plan4-goal/boot`
   - Phase 3–5 (pure-Simple debug/spy, release CLI, dynlibs, essentials): `sh scripts/bootstrap/bootstrap.shs --from=3 --to=5 --output=/tmp/plan4-goal/boot`
   - Optional Phase 6–7 (when Cranelift or `TODO 804` internal linker row is active): `sh scripts/bootstrap/bootstrap.shs --from=6 --to=7 --with-p6 --with-p7 --output=/tmp/plan4-goal/boot`

### 3.2 Worktree Cache Reuse & Sole-Writer Locking

- Never wipe an existing producer-matched cache when running incremental waves on the same `(producer_sha256, backend, composition)`.
- Before starting any stage into `--output=<out>`, inspect `<out>.lock/pid` via `ps -o pid,etime,rss,command -p "$(cat <out>.lock/pid)"` and `pgrep -P <pid>`; abort rather than deleting a live lock.
- On low-root-disk hosts (`/dev/sda2 < 10 GiB` free), bind `--output` and `CARGO_TARGET_DIR` to `tmpfs` (`/tmp/plan4-goal/`) and verify `df -h / /tmp` before each phase.

### 3.3 Batched Cohort Binary-Split Bisection (`O(log N)`)

When a batch of `N` pure-Simple commits (`N <= 8`) passes unit specs but fails a Stage-2/3/4 build:
1. Retain the passing baseline cache snapshot (CoW copy) and first failing log (`timing`, `peak_rss_kib`, `first_failure`).
2. Bisect the `N` independent commits at midpoint `M = floor(N / 2)` (`<= 3` rebuilds for `N = 8`), stopping immediately when the culprit commit is isolated or the 6-cycle cap is reached.

---

## 4. Canonical Tracker Closure & Daily Precedence Tooling Protocol

1. **Before Fixing a Bug:**
   - `sh scripts/check/bug-claim.shs reap`
   - `sh scripts/check/bug-claim.shs show <bug_id> --intent for_fixing --session <session_id>` (if `exit 3`, another live session holds it — stop and pick another row).
2. **Closing a Bug Shard (`doc/08_tracking/bug/db/<bug_id>.sdn`):**
   - Author two **distinct** executable SPipe specs (`*_spec.spl`) under `test/` (one reproducer, one prevention) plus mirrored `.md` manuals under `doc/06_spec/`.
   - Retire any `@workaround bug=<bug_id>` source marker (`simple run src/app/bug/workaround_autoretire_cli.spl ...`).
   - Update `doc/08_tracking/bug/db/<bug_id>.sdn` (`status: fixed`, `reproducible_by`, `updated_at`, and `bug_investigation_logs` containing `close_evidence reproducer=<path1>_spec.spl prevention=<path2>_spec.spl` + token/cohort receipt).
   - Seal the shard (`.csm`) via `sh scripts/check/bug-db-shard.shs write` or `sh scripts/check/reseal-sdn-crc32.shs` and release/complete claim (`bug-claim.shs done <bug_id> <session_id> --pr <n>`).
   - Gate check before commit/push: `sh scripts/check/bug-db-shard.shs check && sh scripts/check/check-bug-close-evidence.shs origin/release/1.0.0..HEAD`.
3. **Updating `doc/08_tracking/todo/todo_db.sdn`:**
   - Update row status (`closed` or narrow `open`/`blocked` addendum) in `todo_db.sdn`, then run `sh scripts/check/reseal-sdn-crc32.shs doc/08_tracking/todo/todo_db.sdn && sh scripts/check/check-sdn-crc32-sealed.shs`.
4. **Daily Reconciliation (`REQ-P4L-016`):**
   - Re-run the 5-plan first-match precedence classifier across newly added/reopened `open` unreserved records daily and append `simple.plan4.daily-reconcile/v1` entries without dropping or double-assigning any ID.

---

## 5. Waves 1–5 Execution & Closure Receipt Ledger (2026-12-11)

- **Baseline & Accounting (`76 = 26 TODO + 50 Bug`):** All `76` Plan 4 IDs remain uniquely accounted for with zero drops and zero double-assignments.
- **Merged PR Chain on `release/1.0.0`:** `#15990` (Wave 1), `#15997` (Wave 2), `#15999` (Wave 4), `#16003` (Wave 3), plus Wave 5 PR.
- **Closed (`8`):** `TODO 1142`, `parser_parity_if_expression_else_indent_2026-11-15`, `platform_module_shadowing_and_unknown_import_segv_2026-09-01`, `seed_array_literal_lambda_into_typed_fn_local_false_e1003_2026-12-10`, `seed_bound_closure_direct_call_not_checked_2026-12-10`, `seed_closure_alias_escapes_fn_signature_binding_2026-12-10`, `seed_named_fn_array_literal_result_false_e1003_2026-12-10`, `string_char_code_at_o_index_fallback_on_non_ascii_text_2026-08-28`.
- **Source-Advanced (`5` open):** `TODO 1138`, `TODO 881`, `TODO 1129`, `TODO 324`, `specs_assert_against_nonexistent_product_paths_2026-08-10`.
- **Retained Dispositions (`63` open):** Split between `runtime-held` Stage 2–7 Linux producer gates (pending full 64 GiB bootstrap build) and `cross-host` platform/daemon lanes (Windows, Vulkan/RenderDoc GPU, Docker daemon, SimpleOS, StarFive RV64); detailed ID list recorded in `plan4_common_bootstrap_linux_carbon_review_replan_2026-12-11.md` §5.
