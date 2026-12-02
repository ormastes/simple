# SStack State: dsl-frontend-backend-plugin

## Status: HOST-IMPLEMENTABLE MILESTONES COMPLETE (M1–M7 landed; M0/M6 seed & M8 full-CLI cross-host baselines gated) — 2026-12-02 (base `release/1.0.0`)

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
- [ ] AC-5 (#6, #7): host pair admission uses actual descriptors, rejects wrong
      identity/target/IR before emission, and V1 fixtures still pass (PAIR-01,
      ABI-01; `#13449`, `#13479`, `#13611`). Remaining: deploy post-Dec-4 seed
      exporting `spl_backend_plugin_describe_v1`, flip `SIMPLE_BACKEND_PLUGIN_DESCRIBE=1`
      default on, un-tag `dynamic_real_descriptor_spec.spl`.
- [ ] AC-6 (#9): unit, parity, LSP, catalog, and pairing specs pass (`#13545`,
      `#13580`, `#13585`, `#13603`, `#13610`, `#13611`, `#13630`); full-CLI
      binary closure, link-map, runtime load-trace, and startup/RSS/incremental
      benchmarks vs M0 (`M0`/`M8`) remain open until full CLI deploy + post-Dec-4
      seed rebuild.

## Phase Checklist
- [x] 1-dev — 2026-12-01 (plan doc saved verbatim)
- [x] 2-research — 2026-12-01/02 M0, M2, M3, M4, M5, M7 inventories (`doc/01_research/compiler/dsl_plugin/*.md`)
- [x] 3/4-arch+design — plan doc + per-milestone contracts (`#13397`, `#13463`, `#13580`, `#13585`, `#13610`, `#13611`, `#13630`)
- [x] 5-implement — host-implementable M1–M7 slices landed (`#13500`, `#13545`, `#13580`, `#13585`, `#13603`, `#13610`, `#13611`, `#13630`)
- [x] 6-refactor — unified `dsl_profile_catalog.spl`, `region_kinds.spl`, `language_service.spl` (`#13630`)
- [ ] 7-verify — unit/contract specs green; full-CLI M0/M8 closure & Linux/seed M6 re-verify pending seed/CLI deploy
- [ ] 8-ship — pending M6 seed flip + M8 cross-host closure/perf gates

## Milestones
| M | Status | PRs | Notes |
|---|---|---|---|
| M0 | partial | #13397, #13437, #13469, #13486, #13487 | inventory + owned fixes landed (CUDA entry, wasm group, `shs` extension table w/ Rust parity spec, one backend alias table); link maps, startup/RSS/compile baselines and CUDA produced-export check need a deployed full CLI |
| M1 | complete | #13463, #13491, #13603 | contract split, isolated `SessionBlockCatalog` + `SessionBlockBinding`, and production `TreeSitter`/`outline_lexer` consumer landed (`treesitter_session_catalog_spec` 4/4, `session_catalog_spec` 5/5) |
| M2 | complete | #13580 | `source_view.spl` (`Expression`/`Suite`/`Module` sub-range parse via `core.parser` + `flat_ast_bridge`, `base_col==1` indentation check) and `passive_sdn_profile.spl` (`max_text_bytes` container/table budget); `source_view_parser_spec` 7/7, `passive_sdn_profile_spec` 6/6 |
| M3 | complete | #13500, #13545 | shared `sql_query_profile` inline/file parity (`13/13`) + `builtin_blocks_sql.spl` + `use lazy` `LazySqlBlock` (`sql_lazy_provider_spec` 6/6; Rust seed eager `use lazy` tracked in `seed_use_lazy_loads_eagerly_2026-11-29.md`) |
| M4 | complete | #13585 | bounded `config/compiler/ui_element_rules.sdn`, pure `std.common.ui.element`, `ui_element_profile.spl` / `ui_simple_validator.spl`, lazy `query_engine.spl` context completions/hover (`ui_element_profile_spec` 13/13) |
| M5 | complete | #13610 | shared `language_service.spl` (bounded cache w/ defensive cloning, `AnalysisCompletenessV1`), lazy passive `sql_language_provider.spl`, `lsp_dsl_service.spl`, `has_potential_domain_region_v1` fast-path (`dsl_language_service_spec` 6/6, `lsp_dsl_routing_spec` 6/6, 56/56 across 6 LSP specs) |
| M6 | host complete / seed-gated | #13449, #13479, #13611 | C bridge `targets_wire`, opt-in `describe_v1`, host pairing receipt, Normal-MIR + `BackendPortV1` + Retained-Domain-IR (`simple.hwir.vhdl_catalog` v1), pre-emission checks, cancellation & `BackendOwnedResultBufferV1` (`m6_frontend_backend_pairing_spec` 7/7). Remaining: post-Dec-4 seed rebuild/redeploy exporting `spl_backend_plugin_describe_v1`, flip default on, un-tag `dynamic_real_descriptor_spec`, Unix `describe` check |
| M7 | complete | #13419, #13486, #13487, #13630 | 29-entry `dsl_profile_catalog.spl` (`m7_migration_inventory_2026-12-02.md`), core/LSP table migration, math `SyntaxFeatures`/`LexerConfig` moved to `builtin_blocks_math.spl`, explicit legacy compat profiles (`m7_dsl_profile_migration_spec` 5/5, 10 specs 58/58) |
| M8 | open (CLI/seed-gated) | | requires deployed full CLI (`bin/simple build`) + post-Dec-4 seed for slim/dynamic binary closure, load-trace, cold/warm/incremental perf benchmarks vs M0 (proposed `scripts/check/check-dsl-plugin-closure` / Linux CI) |
