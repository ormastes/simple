# SStack State: dsl-frontend-backend-plugin

## Status: HOST-IMPLEMENTABLE MILESTONES COMPLETE (M1–M7 landed including M6; M0/M8 full-CLI cross-host baselines gated) — 2026-12-02 (base `release/1.0.0`)

## User Request
> with spipe skill, on release/1.0.0 impl dsl, front and backend plugin complete.
> (design: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md`)

## Task Type
feature

## Refined Goal
> Make Simple and passive SDN the only built-in grammars, route every other DSL
> through imported source profiles on the existing session catalog, share those
> services between compiler and LSP, and admit frontend/backend pairs against
> actual provider descriptors while keeping backend V1 intact.

## Acceptance Criteria
- [x] AC-1 (plan 20.2 #1, #8): domain-free compilation loads no optional domain
      provider; the core registry and outline lexer carry no hardcoded DSL names
      (`#13545`, `#13603`, `#13630`; Rust seed `use lazy` deferral limitation tracked
      in `seed_use_lazy_loads_eagerly_2026-11-29.md`).
- [x] AC-2 (#2): a foreign DSL (SQL) gives equivalent normalized results as an
      inline `sql{...}` block and as an external `.sql` file (SRC-01, CAP-01/02;
      `#13500`, `#13545`, `sql_block_file_parity_spec.spl` 13/13, `sql_lazy_provider_spec.spl` 6/6).
- [x] AC-3 (#3, #4): a Simple-compatible DSL (UI) reuses the Simple parser and is
      checked by bounded SDN rules bound to resolved identity (SRC-03, RULE-01/02;
      `#13585`, `ui_element_profile_spec.spl` 13/13).
- [x] AC-4 (#5): compiler and LSP consume the same catalog, parse services, source
      maps, semantic identities and diagnostics; complete-source analysis agrees
      (LSP-01, LSP-02, LSP-08; `#13610`, 56/56 across 6 LSP specs).
- [x] AC-5 (#6, #7): host pair admission uses actual descriptors, rejects wrong
      identity/target/IR before emission, and V1 fixtures still pass (PAIR-01,
      ABI-01; `#13449`, `#13479`, `#13611`, `#13777`, `#13782`). `wsffi.rs`
      Windows `spl_backend_plugin_describe_v1` (`#13777`), rebuilt local seed
      `simple-local-20261202-carbon.exe` (`79c37ff9937`), default-ON flip and
      un-tagged `dynamic_real_descriptor_spec.spl` `2/2` (`#13782`),
      `dynamic_aot_admitted_parity_spec.spl` `3/3`, and
      `m6_frontend_backend_pairing_spec.spl` `7/7` all pass; `#13811` enables
      Windows `spl_backend_plugin_run_v1` and fixes `_dynlib_lifetime_gate_v1`
      (fresh release `simple.exe`, `--mode=interpreter`, `SIMPLE_ALLOW_UNRESOLVED_IMPORTS=1`: `dynamic_loader_spec` `7/7`). Unix host
      `describe`/`run` execution remains Unix CI / Linux verification.
- [ ] AC-6 (#9): unit, parity, LSP, catalog, and pairing specs pass (`#13545`,
      `#13580`, `#13585`, `#13603`, `#13610`, `#13611`, `#13630`, `#13777`,
      `#13782`); full-CLI binary closure, link-map, runtime load-trace, and
      startup/RSS/incremental benchmarks vs M0 (`M0`/`M8`) remain open until
      deployed pure-Simple full CLI & cross-host perf baselines.

## Phase Checklist
- [x] 1-dev — 2026-12-01 (plan doc saved verbatim)
- [x] 2-research — 2026-12-01/02 M0, M2, M3, M4, M5, M7 inventories (`doc/01_research/compiler/dsl_plugin/*.md`)
- [x] 3/4-arch+design — plan doc + per-milestone contracts (`#13397`, `#13463`, `#13580`, `#13585`, `#13610`, `#13611`, `#13630`)
- [x] 5-implement — host-implementable M1–M7 slices landed (`#13500`, `#13545`, `#13580`, `#13585`, `#13603`, `#13610`, `#13611`, `#13630`, `#13777`, `#13782`)
- [x] 6-refactor — unified `dsl_profile_catalog.spl`, `region_kinds.spl`, `language_service.spl` (`#13630`)
- [ ] 7-verify — unit/contract/M6 specs green; full-CLI M0/M8 closure & Linux `describe` / cross-host perf baselines pending deployed full CLI
- [ ] 8-ship — pending M0/M8 deployed pure-Simple full-CLI closure & cross-host perf gates

## Milestones
| M | Status | PRs | Notes |
|---|---|---|---|
| M0 | partial | #13397, #13437, #13469, #13486, #13487, #13695 | inventory + owned fixes landed; static source-closure baseline recorded (`doc/10_metrics/perf/slim_core_closure_baseline_2026-12-02.md`: `cli/main.spl` 4,318 files, `bootstrap_main.spl` 1,756) with opt-in `simple.core-closure-attribution/v1`. Still open: link maps and startup/RSS/compile perf baselines on a deployed full CLI, CUDA produced-export check |
| M1 | complete | #13463, #13491, #13603 | contract split, isolated `SessionBlockCatalog` + `SessionBlockBinding`, and production `TreeSitter`/`outline_lexer` consumer landed (`treesitter_session_catalog_spec` 4/4, `session_catalog_spec` 5/5) |
| M2 | complete | #13580 | `source_view.spl` (`Expression`/`Suite`/`Module` sub-range parse via `core.parser` + `flat_ast_bridge`, `base_col==1` indentation check) and `passive_sdn_profile.spl` (`max_text_bytes` container/table budget); `source_view_parser_spec` 7/7, `passive_sdn_profile_spec` 6/6 |
| M3 | complete | #13500, #13545 | shared `sql_query_profile` inline/file parity (`13/13`) + `builtin_blocks_sql.spl` + `use lazy` `LazySqlBlock` (`sql_lazy_provider_spec` 6/6; Rust seed eager `use lazy` tracked in `seed_use_lazy_loads_eagerly_2026-11-29.md`) |
| M4 | complete | #13585 | bounded `config/compiler/ui_element_rules.sdn`, pure `std.common.ui.element`, `ui_element_profile.spl` / `ui_simple_validator.spl`, lazy `query_engine.spl` context completions/hover (`ui_element_profile_spec` 13/13) |
| M5 | complete | #13610 | shared `language_service.spl` (bounded cache w/ defensive cloning, `AnalysisCompletenessV1`), lazy passive `sql_language_provider.spl`, `lsp_dsl_service.spl`, `has_potential_domain_region_v1` fast-path (`dsl_language_service_spec` 6/6, `lsp_dsl_routing_spec` 6/6, 56/56 across 6 LSP specs) |
| M6 | complete | #13449, #13479, #13611, #13777, #13782, #13811 | C bridge `targets_wire`, `wsffi.rs` Windows `spl_backend_plugin_describe_v1` (`#13777`), rebuilt local seed `simple-local-20261202-carbon.exe` (`79c37ff9937`), default-ON flip + un-tagged `dynamic_real_descriptor_spec.spl` `2/2` (`#13782`), host pairing receipt, Normal-MIR + `BackendPortV1` + Retained-Domain-IR (`simple.hwir.vhdl_catalog` v1), pre-emission checks, cancellation & `BackendOwnedResultBufferV1` (#13811 enables Windows `spl_backend_plugin_run_v1` and fixes `_dynlib_lifetime_gate_v1`: on a fresh release `simple.exe` `dynamic_loader_spec` 7/7, `dynamic_aot_admitted_parity_spec` 3/3, `dynamic_real_descriptor_spec` 2/2, `m6_frontend_backend_pairing_spec.spl` `7/7`; fixture `describe`/`run` on ubuntu + macOS CI via #13873; a real LLVM/Cranelift provider on Linux remains open) |
| M7 | complete | #13419, #13486, #13487, #13630 | 29-entry `dsl_profile_catalog.spl` (`m7_migration_inventory_2026-12-02.md`), core/LSP table migration, math `SyntaxFeatures`/`LexerConfig` moved to `builtin_blocks_math.spl`, explicit legacy compat profiles (`m7_dsl_profile_migration_spec` 5/5, 10 specs 58/58) |
| M8 | partial | #13710, #13728, #13744, #13873, #13907 | static closure cut landed: `default_composition.spl` registers only `sh` (optional blocks in `legacy_optional_blocks_composition.spl`), source closure 161 -> 26 files (#13710); `cli/main.spl` closure 4,305 -> 2,217 files with non-host backends via `BackendPortV1` + `PLUG-E-NOTFOUND` (#13728); `driver_aot_native_output` slimmed + ELF section_gc/link attribution (#13744). Fixture-level bridge `describe`/`run` green on ubuntu + macOS CI (`backend-plugin-bridge.yml`, #13873); `default_composition.spl` static closure ratcheted at <= 26 files (`slim_core_closure_ratchet_spec.spl`, #13907). Still open (tracked in `doc/08_tracking/todo/dsl_plugin_m0_m8_cross_host_remaining_2026-12-03.md`): runtime load-trace and cold/warm/incremental startup/RSS benchmarks vs M0 on a deployed full CLI, cross-host (Linux CI); proposed `scripts/check/check-dsl-plugin-closure` |
