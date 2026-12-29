# Phase 4b (`0cab0412b8886e9c`) Verified TODO Closures — Batch T4 (2026-12-29)

## Verification Environment & Artifacts

- **Host:** `linux_x86_64` (`x86_64-unknown-linux-gnu`)
- **Source SHA (bootstrap P4a/P4b):** `903f4d0145` (containing `43bdb49edb`, `7f44d1bd78`, `2c4cee8277`)
- **P4a Debug CLI (`simple-debug`):** `114,781,744` bytes, `sha256=39d35631a6334059c68cd28314a25c418d5d27da346c01d123d975e3c702f561` (`G-P4A-DYN-SPY-SANITY` PASS) + 9/9 debug backend dynlibs
- **P4b Release CLI (`simple`):** `54,234,432` bytes, `sha256=0cab0412b8886e9ccb4e320bea38ee8e56e44a77e63d925c07504747406108b1` (`Simple v1.0.0-rc.1`, Hello ELF PASS, `check-simple-core-runtime-smoke.shs` 8/8 PASS) + 9/9 release backend dynlibs, built in canonical `--compile-mode=file` without `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`.

## Verified TODO Closures (8 TODOs: 2 P1, 6 P3)

1. **`#1405` (P3, bootstrap):** Linked bug `stage3_driver_hir_lowering_spins_after_parse_fix_2026-09-21` is `closed`; full Stage 4 `P4a` + `P4b` driver HIR lowering completed cleanly on `linux_x86_64` under bounded RAM (`SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=120000000`) with real module-by-module HIR progress receipts.
2. **`#1406` (P3, bootstrap):** Linked bug `stage3_f030_final_parse_marker_rss_growth_2026-08-08` is `closed`; full Stage 4 `P4a` + `P4b` self-build completed cleanly with bounded RSS and `native_build_phase_profile_launch_contract_spec.spl` PASS.
3. **`#1407` (P3, bootstrap):** Linked bug `stage3_mir_runtime_error_trace_segv_2026-08-15` is `closed`; full Stage 4 `P4a` + `P4b` MIR lowering completed cleanly (0 SIGSEGV/abort, exit 0) with 9/9 debug + 9/9 release dynlibs.
4. **`#1408` (P3, bootstrap):** Linked bug `stage3_mir_values_equal_segv_after_full_hir_2026-08-25` is `closed`; full Stage 4 `P4a` + `P4b` MIR lowering lowered `values_equal` cleanly without signal or crash (exit 0).
5. **`#1410` (P3, bootstrap):** Linked bug `stage3_post_parse_surface_window_has_no_receipts_2026-08-17` is `closed`; full Stage 4 `P4a` + `P4b` builds emitted ordered `phase2:surface:file:released` and `[build] phase=hir` progress receipts between parse and HIR entry.
6. **`#1412` (P3, bootstrap):** Linked bug `stage3_worker_reaped_silently_in_hir_typecheck_2026-09-05` is `closed`; `native_build_bootstrap_lane_contract_spec.spl` 8/8 PASS + Stage 4 `P4a`/`P4b` HIR typecheck completed cleanly and explicitly reported worker failures when a worker exited non-zero.
7. **`#1484` (P1, app):** Linked bug `native_build_one_worker_pool_oom_14_modules_6gb_2026-12-16` is `closed`; `P4b native-build --backend=llvm --entry-closure --threads 1 test/02_integration/compiler/allocation_owner_identity_native_probe.spl` succeeded (`build_rc=0`, `run_rc=0`) at **`695,496 KiB`** (~679 MiB, 9x under 6 GiB cap).
8. **`#1536` (P1, seed):** Linked bug `stage2_lexer_per_token_lexer_copy_quadratic_parse_rss_2026-12-16` closed in PR #21902; rebuilt `P4b` parses 500 3-line fns at `490,672 KiB` (~479 MiB vs pre-fix 3.29 GiB), `core_lexer_receiver_capability_source_spec.spl` 4/4 PASS, and full `P4b` `src/app/cli/main.spl` native build completed cleanly.
