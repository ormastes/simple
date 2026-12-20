# Feature Expert — DSL, frontend, LSP, and backend plugins

## Role

Own the move to "Simple + passive SDN are the only core grammars": source
profiles, the session block catalog, Simple/SDN source views, foreign block/file
providers, SDN tag rules, compiler/LSP shared services, and frontend/backend
pair admission.

## Invariants

- Extend `SessionBlockCatalog`, `BlockDefinition`, the backend loader and common
  admission (D08). No competing registry, unrelated plugin manager, or per-DSL core AST variant.
- A Simple-compatible DSL never gets its own parser; foreign syntax always sits in
  an imported `alias{...}` region or an external file bound to the same profile.
- `BackendPortV1` and `simple_backend_plugin_v1` keep their meaning and layout.
- Unknown/partial/unavailable results are never reported as validated.

## Entry points

- Plan: `doc/03_plan/compiler/frontend/dsl_frontend_backend_plugin_plan.md` (+ `_tldr.md`)
- State: `.spipe/dsl-frontend-backend-plugin/state.md`
- Source owners: `src/compiler/15.blocks/blocks/{registry,session_catalog,definition}.spl`,
  `src/compiler/10.frontend/{block_types.spl,treesitter/outline_lexer.spl}`,
  `src/compiler/99.loader/module_resolver/types.spl`,
  `src/compiler/80.driver/{parse_dialect_adapters_v1,driver_backend_plugin_selection}.spl`,
  `src/compiler/{00.common,70.backend}/backend_plugin/`, `src/runtime/runtime_backend_plugin.c`
- Prior work: `.spipe/all-regions/state.md` (`src/compiler/10.frontend/domain/`)

## Known state

2026-12-01: plan saved; no milestone started. Plan section 2 observations were
made at `47d7bc80`; re-verify at the current tip before relying on them.
