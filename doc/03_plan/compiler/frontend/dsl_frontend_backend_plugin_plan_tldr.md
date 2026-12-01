# TL;DR — DSL, Frontend, LSP, and Backend Plugin Plan

Full plan: `dsl_frontend_backend_plugin_plan.md` (owner design, 2026-12-01).
State: `.spipe/dsl-frontend-backend-plugin/state.md`.

- Core grammars are Simple and passive SDN only. Every other DSL is a domain
  provider reached through an imported `alias{...}` block or an external file
  bound to the same source profile.
- DSLs that already parse as Simple reuse the Simple parser; they get domain
  checks from bounded SDN rules or typed callbacks bound to resolved identity.
- Extend the existing `SessionBlockCatalog`, `BlockDefinition`, loader and
  admission seams (D08). No second registry, no per-DSL core AST node.
- Compiler and LSP share parsers, rules, identities, source maps, diagnostics.
- `BackendPortV1` and `simple_backend_plugin_v1` are preserved; new frontend
  and domain-IR operations are separately versioned.
- Milestones: M0 baseline/inventory, M1 profiles+catalog, M2 Simple/SDN
  source views, M3 SQL block/file, M4 UI semantic provider, M5 shared LSP,
  M6 frontend/backend pairing, M7 migrate remaining DSLs, M8 slim composition.
