# Agent Tasks — Conceptual Interface, SDN Contracts, SSpec Help & Configuration Architecture (Carbon)

**Date:** 2026-12-10 (KST)
**Synchronized Base:** `origin/release/1.0.0` at `6510f4de3fb`
**Sidecar Disposition:** `N/A` — executed directly on the primary highest-capability Carbon lane with isolated `work/*` worktree, mandatory unit-graph / Carbon pack / audit gates, and pre-merge exact-diff review.
**Merge Owner:** Current session (`release/1.0.0` PR -> `--admin --merge`)
**Final Reviewer Gate:** Verify `GATE >= 95` / `SCAN >= 95` (`0` blockers, `0` stubs), Stage-2 native binary + `--deliberate-red` receipt, `check-lib-unit-graph.shs` + `check-compiler-app-unit-graph.shs`, `build-carbon-libs.shs --check-versions`, and exact `gh pr diff` (`P0=0`, `P1=0`).

---

## Task Breakdown & Ownership

| Task | Scope | Owner / Lane | Verification Gate |
|---|---|---|---|
| `T0` | Sync `release/1.0.0`, repair `help_surface_generated_data.spl`, `cli_help_alignment_spec.spl`, and stale `doc/06_spec/` mirrors | Primary Carbon lane | `STAGE2_SIMPLE --help` clean; `cli_help_alignment_spec` green |
| `T1` | Lossless SDN patcher (`lossless_patch_v1.spl`), pure CID domain + strict codec (`cid_types_v1.spl`, `cid_sdn_codec_v1.spl`) | Primary Carbon lane | `lossless_patch_v1_spec.spl`, `cid_contract_and_sync_spec.spl` |
| `T2` | 3-way sync (`cid_sync_v1.spl`), grouped config single-flight runtime (`cid_config_runtime_v1.spl`) | Primary Carbon lane | `cid_config_async_runtime_spec.spl`, 100-waiter 1-load check |
| `T3` | `spipe_docgen` `# @manual_section` & help tags fix, `HelpCatalogV1` (`cid_help_catalog_v1.spl`) | Primary Carbon lane | `manual_section_and_help_tags_spec.spl` |
| `T4` | UI Access SDN (`ACCESS_OUTPUT_SDN`), `UiAccessAdapterRegistry.adapt`, `SemanticUiRecentEvent` | Primary Carbon lane | `access_sdn_and_adapter_spec.spl`, `semantic_contract_spec.spl` |
| `T5` | 8-state trace verifier (`cid_trace_verify_v1.spl`), compiler `IFTR001..IFTR010` lint registration, `strictness_tiers.md` update | Primary Carbon lane | `cid_trace_lint_suppression_spec.spl` |
| `T6` | 5 §11.1 pilot contracts (`config/interface/pilots/**`), `src/app/interface/main.spl`, E2E SSpec + native Stage-2 probe | Primary Carbon lane | Integration/E2E specs, `sspec-score-seed-lane.shs`, native Stage-2 receipt |
| `T7` | `carbon_lib_packs.sdn`, `compiler_app_unit_{map,deps}.txt`, all repo audits, PR review & merge | Primary Carbon lane | All CI/local gates PASS; PR merged onto `release/1.0.0` |
