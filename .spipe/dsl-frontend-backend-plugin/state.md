# SStack State: dsl-frontend-backend-plugin

## Status: ACTIVE — 2026-12-01 (base `release/1.0.0`)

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
- [ ] AC-1 (plan 20.2 #1, #8): domain-free compilation loads no optional domain
      provider; the core registry and outline lexer carry no hardcoded DSL names.
- [ ] AC-2 (#2): a foreign DSL (SQL) gives equivalent normalized results as an
      inline `sql{...}` block and as an external `.sql` file (SRC-01, CAP-01/02).
- [ ] AC-3 (#3, #4): a Simple-compatible DSL (UI) reuses the Simple parser and is
      checked by bounded SDN rules bound to resolved identity (SRC-03, RULE-01/02).
- [ ] AC-4 (#5): compiler and LSP consume the same catalog, parse services, source
      maps, semantic identities and diagnostics; complete-source analysis agrees
      (LSP-01, LSP-02, LSP-08).
- [ ] AC-5 (#6, #7): pair admission uses actual descriptors, rejects wrong
      identity/target/IR before emission, and V1 fixtures still pass (PAIR-01, ABI-01).
- [ ] AC-6 (#9): binary closure, runtime loading, semantic parity, editor behavior
      and performance have measured evidence (plan 18.2, 18.3) against the M0
      baseline; per spipe, rows this host cannot produce stay open with a resume plan.

## Phase Checklist
- [x] 1-dev — 2026-12-01 (plan doc saved verbatim)
- [x] 2-research — 2026-12-01 M0 source inventory: `doc/01_research/compiler/dsl_plugin/m0_inventory_2026-12-01.md` (binary baselines still open)
- [ ] 3/4-arch+design — plan doc covers; per-milestone deltas recorded below
- [ ] 5-implement — one PR per milestone slice, each wiring a real consumer
- [ ] 6-refactor
- [ ] 7-verify
- [ ] 8-ship

## Milestones
| M | Status | PRs | Notes |
|---|---|---|---|
| M0 | partial | #13397, #13437, #13469, #13486, #13487 | inventory + owned fixes landed (CUDA entry, wasm group, shs extension table w/ Rust parity spec, one backend alias table); link maps, startup/RSS/compile baselines and CUDA produced-export check need a built full CLI (resume: after Phase 4 CLI deploy) |
| M1 | in progress | #13463, #13491 | contract split landed; session catalog: seeded isolated sessions + typed rejection of invalid alias/metadata (this PR). Remaining: production consumer — thread catalog through outline_lexer TreeSitter (replaces BlockRegistry field, 3 ctors) |
| M2 | open | | |
| M3 | open | | |
| M4 | open | | |
| M5 | open | | |
| M6 | in progress | #13449, #13479 (landed); work/dsl-plugin-m6-pairing (ready) | C bridge matches targets_wire; describe_v1 reports the real descriptor and loader admits it (opt-in SIMPLE_BACKEND_PLUGIN_DESCRIBE=1); host pairing receipt, output-role/IR-capability matching, BackendPortV1 compatibility, versioned retained-domain-IR route, cancellation, batch/buffer lifetime enforcement, and lightweight target analysis landed. Seed redeploy / SIMPLE_BACKEND_PLUGIN_DESCRIBE default-flip / un-tagging dynamic_real_descriptor_spec remain gated on post-Dec-4 seed rebuild; unix describe untested |
| M7 | in progress | #13419 (landed) | slice 1 landed: one region-kind table (parser, outline, W-STR-BRACE-001); shs table (#13486) and backend alias table (#13487) landed; next: catalog-driven region kinds |
| M8 | open | | needs cross-host closure/perf rows |
