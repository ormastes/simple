# Essential Bugs Fixable Without Bootstrap or QEMU — 2026-12-24

- **Base:** `ormastes/simple` `release/1.0.0` @ `df04307608f` (`2026-12-24T09:58:38+09:00`)
- **Source set:** the 238 essential bugs of
  `p3_p4_sdk_important_bugs_fix_plan_2026-12-23.md` (SDK ∪ Phase 3/4 ∪ P0/P1/Important).
- **Essential status now:** `closed 24`, `verification_pending 187`, `open 26`, `in_progress 1`.
- **This document:** triage of the 27 essential `open`/`in_progress` rows by what a
  Linux `aarch64` host can verify **without** a rebuilt Stage 2/3/4 compiler, QEMU,
  another OS, CI, or a release publication.
- **Method:** read each row's `bug_scope_selectors`, description and latest
  investigation log in `doc/08_tracking/bug/db/<id>.sdn`. No row was re-run for
  this triage; each lane must reproduce first.

## Summary

| Tier | Meaning | Count |
|---|---|---:|
| **E1** | Closable on this host (seed interpreter / JIT / seed native-build / formal check) | 6 |
| **E2** | Source fix here; full closure also needs a Stage 2/3 measurement | 5 |
| **X** | Not closable here (bootstrap, QEMU, other OS, CI, release) | 16 |

## E1 — Closable on this host

| Pri | Bug id | Owner area | Verify with | Notes |
|---|---|---|---|---|
| Important | `ownership_flow_transfer_refinement_verification_2026-11-07` | formal / traceability | formal model + solver twin | No stage selector; verification obligation only. |
| P1 | `native_u8_array_oob_read_returns_zero_2026-12-23` | `src/runtime/runtime_native.c` | seed native-build spec | One read path. **Needs a language decision**: `[u8]` out-of-range / negative index should stop like `[i64]`. Find callers relying on `0`. |
| P1 | `optional_bool_condition_is_presence_when_compiled_2026-12-23` | seed JIT, `src/compiler/50.mir` | seed `SIMPLE_EXECUTION_MODE=jit` spec | `Some(false)` taken as true in `if v != None and v`. |
| P1 | `duplicate_public_symbols_differing_return_types_jit_misdispatch_2026-08-09` | `src/compiler/10.frontend/core/interpreter/eval_tables.spl` | seed JIT + interpreter spec | `eval_tables.spl:243` only warns today. |
| P1 | `native_dropped_array_never_freed_rc78_2026-12-23` | native reclaim | seed native-build RSS spec | **Claimed** (`rel100-p3p4-sdk`, `fixing`). Do not start a second lane. |
| P2 | `char_literal_lexer_switch_staged_2026-11-03` | lexer + codemod | seed interpreter lexer specs | No stage selector. |

## E2 — Source fix here, Stage 2/3 measurement still required

| Pri | Bug id | Fixable here | Remaining for closure |
|---|---|---|---|
| P1 | `selfhosted_u64_divide_and_order_signed_2026-12-23` | seed JIT u64 ordering (`u64_divide_order.spl` prints `false false false`); interpreter mode is already right | Stage 2 selector |
| P1 | `enum_bare_name_collision_registry_2026-08-01` | pure-Simple MIR last-wins vs interpreter first-wins; flat `named_type_register` | Stage 2 LLVM + Cranelift selectors |
| P1 | `mcp_native_source_form_gaps_2026_10_11` | brace StructLit, `array.extend`, aggregate `Result.map`, `f64.to_int` lowering via seed | Stage 2 native MCP build |
| P1 | `full_cli_unresolved_rt_cli_and_hosted_runtime_symbols_2026-11-30` | hand-link `src/app/cli/main.spl` against core-C runtime with seed + clang (34 `rt_cli*`, 13 hosted, 3 core symbols) | full-CLI Phase 4 qualification |
| P1 | `caret_cs_jit_lane_never_frees_rss_growth_2026-11-14` | JIT-lane RSS measurement with seed | scope unclear; confirm before starting |

## X — Not closable on this host

| Blocker | Bugs |
|---|---|
| Bootstrap Stage 2/3/4 | `stage2_cranelift_codegen_scope_default_off_2026-11-07` (one Stage 2 run, needs user approval), `stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12`, `pure_simple_returned_object_scope_parity_2026-12-11`, `stage3_no_gc_parse_hir_retention_2026-08-25`, `stage3_surface_freeze_segv_blocks_mcdc_rt_hal_verification_2026-08-25`, `simple_frontend_profile_runtime_unavailable_2026-09-03`, `stage4_cli_entry_closure_resolver_probe_unverified_2026-07-26`, `stage4_full_cli_pure_runtime_provider_authority_missing_2026-12-14`, `full_cli_static_fast_path_link_closure_2026-09-03`, `rc74_spk_runtime_missing_spl_cranelift_new_aot_module_config_v2_2026_12_12`, `app_launchers_no_admitted_runtime_aarch64_linux_2026_10_19` |
| QEMU | `sosix_qemu_matrix_remaining_owners_2026-08-14` |
| Other OS | `windows_p4_scv_admission_compiler_import_rss_2026_11_30`, `bootstrap_portability_stale_owner_contracts_2026_10_12` |
| CI / release | `release_stage1_native_build_worker_sigsegv_2026_10_20`, `sdk_downloads_point_at_deleted_release_no_published_release_2026-12-21` (needs a published release; user approval) |

## Lane rules

- Reproduce first; record the result in `bug_investigation_logs` with host, source SHA and seed SHA.
- E1 closure needs distinct passing `reproducer=` and `prevention=` `_spec.spl` files
  (`check-bug-close-evidence.shs`) and a synced `Status:` header in the companion `.md`.
- E2 rows move only to `verification_pending` (awaiting Stage 2/3), never `closed`.
- Memory: `MemAvailable >= 15 GiB`; wrap `simple`/`cargo`/`clang` in
  `systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 180`.
- One `carbon_lib_packs.sdn` bump per PR; reseal `.sdn` files with
  `scripts/check/reseal-sdn-crc32.shs`, one `.csm` per `.sdn`.
- Land each fix through a `work/*` PR into `release/1.0.0`.
