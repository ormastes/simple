# Parallel Agent Task Breakdown: `carbon_immutable_async_sharing`

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Plan:** [carbon_immutable_async_sharing_plan_2026-12-08.md](file:///home/yoon/dev/simple-carbon-immutable-async/doc/03_plan/compiler/data/carbon_immutable_async_sharing_plan_2026-12-08.md)
**System Test Plan:** [carbon_immutable_async_sharing.md](file:///home/yoon/dev/simple-carbon-immutable-async/doc/03_plan/sys_test/carbon_immutable_async_sharing.md)

---

## 1. Governance, Merge Owner & Reviewer Policy

- **Merge Owner:** `Carbon-Principal-Architect` (root integration worktree -> PR on `work/carbon-immutable-async-*` -> `gh pr merge --admin --merge` only after all lane gates and Carbon `pro` review pass).
- **Final Reviewer:** `Carbon-Reviewer (pro-model)` — mandatory independent adversarial review of every lane's diff, Carbon 16-pack DAG hygiene, slim-core closure ratchet, `parallel-ownership` compliance, SPipe assertions (no `pass_todo` / no dummy matchers), and Windows+POSIX parity before merge.
- **Sidecar Policy:**
  - **Lanes 1, 2, 3, 5, 6 (`N/A` for lower-model sidecars on core concurrency, atomics, capability soundness, and mmap security):** Must be authored and verified by full-capability models; no lower-model sidecar may approve CAS ordering, borrow/escape proofs, or Carbon review gates.
  - **Lane 4 (`# DESUGARED` mechanical migration across `src/compiler/`):** May optionally use a lower-model sidecar (`Codex Spark` / `Claude Haiku` / `Sonnet`) **only** for mechanical per-module `has_<f>` -> `T?` census/edit drafts, **strictly gated** by normal/pro capability verification (`bin/simple check`, Stage 2/3 bootstrap compile) and `Carbon-Reviewer (pro-model)` sign-off before merge.

---

## 2. Disjoint Parallel Lanes & Write Authority

```mermaid
flowchart TD
    L0["Lane 0: Architecture, Reqs, Plans & Frozen Test Helpers\n(This Worktree)"] --> L1["Lane 1: Runtime Wait/Wake & AsyncInitWaitPortV1"]
    L0 --> L2["Lane 2: Kind ID 6 Codec, .spab & FPT1 MAP_SHARED"]
    L0 --> L3["Lane 3: HIR/Import Metadata, Statement await & Capability Gates"]
    L3 --> L4["Lane 4: Compiler # DESUGARED Migration & Default-On Gate Flip"]
    L1 --> L5["Lane 5: REV-01 SCV Pins & AST/HIR/TLDR Adoption"]
    L2 --> L5
    L4 --> L6["Lane 6: SPipe System Acceptance, Stage 2/3 & Perf Verification"]
    L5 --> L6
```

### Lane Ownership Matrix (Zero Overlapping Write Paths)

| Lane | Work Branch | Disjoint Owned Write Paths | Read-Only Dependencies | Assigned Carbon (`pro`) Reviewer |
|---|---|---|---|---|
| **Lane 0 (Current)** | `work/carbon-immutable-async-plan-20261208` | `doc/01_research/{local,domain}/carbon_immutable_async_sharing.md`<br>`doc/02_requirements/{feature,nfr}/carbon_immutable_async_sharing.md`<br>`doc/04_architecture/compiler/carbon_immutable_async_sharing.md`<br>`doc/05_design/compiler/data/carbon_immutable_async_sharing_design_v1.md`<br>`doc/03_plan/compiler/data/carbon_immutable_async_sharing_plan_2026-12-08.md`<br>`doc/03_plan/sys_test/carbon_immutable_async_sharing.md`<br>`doc/03_plan/agent_tasks/carbon_immutable_async_sharing.md` | Existing `src/compiler/`, `src/lib/`, `src/runtime/`, existing plans | **Carbon-Reviewer (`pro`)** |
| **Lane 1: `AsyncInitWaitPortV1`** | `work/ias-lane1-async-wait-port` | `src/runtime/runtime_thread.c`, `src/runtime/runtime_thread.h` (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1` over inline `uint32_t` subwords)<br>`src/runtime/test/rt_phase_cell_wait_selfcheck.c`<br>`src/lib/nogc_sync_mut/atomic.spl` (wait-port bridge)<br>`src/lib/nogc_async_mut/async/async_init_wait_port_v1.spl`<br>`src/lib/nogc_async_mut/async_host/{waker,scheduler}.spl` (waker wakeup hook)<br>`src/lib/common/task_runner/fiber_scheduler.spl` (`fiber_sched_wake` hook)<br>`src/compiler/00.common/data/async_init_registry_v1.spl` (numeric-ID indexing + wait port wiring; preserves `phase_cell_*_v1` transitions)<br>`test/01_unit/compiler/data/async_init_wait_port_v1_spec.spl` | `src/compiler/00.common/data/node_lifecycle_contracts.spl` (FROZEN V1 owner; do not duplicate) | **Carbon-Concurrency-Reviewer (`pro`)** |
| **Lane 2: `Kind 6` & `MAP_SHARED`** | `work/ias-lane2-kind6-mmap` | `src/compiler/00.common/cache_contract/canonical_cache_codec_v1.spl` (`kind id 6` enc/dec)<br>`src/compiler/80.driver/cache/cas/verified_cas_kind_registry_v1.spl` (`_legacy_kind_tag_v1`, `verified_cas_kind_known_v1`, `verified_cas_verify_kind_bytes_v1` for `kind id 6`)<br>`src/compiler/80.driver/cache/cas/verified_cas_store.spl` (`kind id 6` CAS tag)<br>`src/lib/nogc_sync_mut/io/read_only_file_view.spl` (additive handle refcount/bounds)<br>`src/runtime/runtime_file_view.c` (refcount & cross-process safety)<br>`src/runtime/test/rt_file_view_selfcheck.c`<br>`test/01_unit/compiler/cache/verified_cas_kind_registry_v1_spec.spl`<br>`test/01_unit/compiler/cache/rev02_frozen_kind6_mmap_spec.spl` | `src/compiler/00.common/data/frozen_immutable_codec_v1.spl` (FROZEN V1 SDN)<br>`src/compiler/10.frontend/core/flat_pool_packed_v1.spl`<br>`src/compiler/20.hir/frozen_provider_mmap_v1.spl` (PR `#15374`) | **Carbon-Memory-Safety (`pro`)** |
| **Lane 3: HIR/Import & Capability Gates** | `work/ias-lane3-hir-capability` | `src/compiler/20.hir/hir_lowering/types.spl`<br>`src/compiler/20.hir/hir_lowering/statements.spl`<br>`src/compiler/20.hir/hir_lowering/required_field_init_v1.spl` (non-async/cached-interface `sites_unjudged -> 0`, callable readiness, cached `init_capability_escape_mode_reload_v1()`)<br>`src/compiler/20.hir/hir_lowering/module_surface_types.spl`, `src/compiler/20.hir/hir_lowering/module_surface_declarations.spl`, `src/compiler/20.hir/hir_lowering/_Items/module_import_registration.spl`, `src/compiler/20.hir/hir_codec.spl`, `src/compiler/20.hir/abi_interface.spl`<br>`src/compiler/10.frontend/core/parser_stmts.spl`<br>`src/compiler/10.frontend/core/_ParserStmt/` (`match_type_pattern.spl`)<br>`src/compiler/55.borrow/borrow_check/{hir_ownership,hir_ownership_facts,ownership_flow,mod}.spl` (disjoint capability escape bridge)<br>`test/01_unit/compiler/hir/immutable_async_completeness_spec.spl` | Lane 0 design docs; `data_schema_*_v3.spl`; `test/01_unit/compiler/hir/required_field_init_v1_spec.spl` | **Carbon-Type-Safety (`pro`)** |
| **Lane 4: `# DESUGARED` Migration & Flip** | `work/ias-lane4-desugared-migration` | `src/compiler/00.common/{effects,predicate}.spl`<br>`src/compiler/10.frontend/{ast,block_types,parser_types,parser_types_expr,treesitter_types}.spl`, `src/compiler/10.frontend/desugar/`, `src/compiler/10.frontend/parser/recovery.spl`, `src/compiler/10.frontend/treesitter/outline_lexer.spl`<br>`src/compiler/15.blocks/blocks/{builder,definition,easy,value}.spl`<br>`src/compiler/20.hir/hir_definitions.spl`, `src/compiler/20.hir/hir_lowering/{_Expressions/expression_core,async_errors}.spl`<br>`src/compiler/30.types/{_TypeLayout/layout_core,type_system/effects}.spl`<br>`src/compiler/35.semantics/{lint/primitive_api,macro_contracts,macro_check/{hygiene,mod,template}}.spl`<br>`src/compiler/55.borrow/borrow_check/{borrow_graph,lifetime,nll}.spl`, `src/compiler/55.borrow/gc_analysis/{barriers,escape}.spl`<br>`src/compiler/70.backend/{arch_rules,backend/{backend_selector,backend_types,llvm_backend},linker/obj_taker,sffi}.spl`<br>`src/compiler/80.driver/{driver_hir_cache,init}.spl`, `src/compiler/80.driver/cache/worker/three_payload_worker_io_v1.spl`<br>`src/compiler/90.tools/async_integration.spl`<br>`src/compiler/99.loader/loader/{compiler_sffi,jit_instantiator}.spl`, `src/compiler/99.loader/module_resolver/types.spl`<br>`src/lib/nogc_sync_mut/unsafe/maybe_uninit.spl`, `src/lib/gc_async_mut/pure/data/dataloader.spl` | Lane 3 verifier gates | **Carbon-Compiler-Bootstrap (`pro`)** |
| **Lane 5: `REV-01` & AST/HIR/TLDR** | `work/ias-lane5-rev01-adoption` | `src/lib/scv/compile_snapshot_retention_v1.spl` (mapped-handle guard + pin bind)<br>`src/app/simple_lsp_mcp/` (session pin wiring via `scv_compile_snapshot_lease_pin_v1`)<br>`src/compiler/10.frontend/snapshot/ast_pool_snapshot_v1.spl`<br>`src/compiler/20.hir/hir_column_arena_v1.spl`<br>`src/compiler/20.hir/frozen_provider_table_v1.spl` (`ProviderPinLeaseV1` bind)<br>`src/compiler/00.common/cache_contract/generic_tldr_view_v1.spl`<br>`test/02_integration/compiler/data/rev01_ast_hir_tldr_sharing_spec.spl` | Lane 1, Lane 2, Lane 3 contracts; `frozen_provider_mmap_v1.spl` | **Carbon-LSP-Cache (`pro`)** |
| **Lane 6: System SPipe & Perf Gate** | `work/ias-lane6-system-verify` | `test/03_system/compiler/data/carbon_immutable_async_sharing_helpers.spl`<br>`test/03_system/compiler/data/carbon_immutable_async_sharing_spec.spl`<br>`doc/06_spec/03_system/compiler/data/carbon_immutable_async_sharing_spec.md` (generated Markdown only)<br>`test/05_perf/compiler/data/carbon_immutable_async_sharing_perf_spec.spl` | Merged Lanes 1–5; read-only `test/05_perf/compiler/data/node_storage_footprint_probe_spec.spl` | **Carbon-Release-Gate (`pro`)** |

---

## 3. Mandatory Per-Lane Verification Checklist Before PR Ready

Every lane MUST attach the following command receipts in its PR before `Carbon-Reviewer (pro)` signs off:
1. `sh scripts/audit/direct-env-runtime-guard.shs --working` (0 violations).
2. `sh scripts/build/build-carbon-libs.shs --check-versions` (0 Carbon 16-pack DAG cycles).
3. `SIMPLE_LIB=src bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` (`DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`, `CLI_MAIN_CLOSURE_CEILING = 1669` preserved).
4. `find doc/06_spec -name '*_spec.spl' | wc -l` == `0`.
5. Lane-owned unit/integration tests pass with zero `pass_todo` and built-in matchers only on both Linux and Windows (or explicit `UNAVAILABLE` receipt if Windows runner absent, resolved before Lane 6).
