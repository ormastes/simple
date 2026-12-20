# Local Research: `Immutable<T>` / `RevisionImmutable<T>` / `FrozenImmutable<T>` & `@support_async_immutable` Zero-Copy Concurrent Sharing

**Date:** 2026-12-08
**Feature Slug:** `carbon_immutable_async_sharing`
**Worktree:** `/home/yoon/dev/simple-carbon-immutable-async` (`work/carbon-immutable-async-plan-20261208`, rebased on `origin/release/1.0.0` @ `614996471ee`, incl. PR `#15374`)
**Scope:** Local source, existing plan reconciliation, tracking, and runtime audit for completing `P1..P7` (`W2b`, `W2c`, `W3b`, `W8`, `C4`, `REV-01`, `REV-02`, `IMM-01..04`, `ASY-01..08`, `ATTR-01..05`, `PERF-01..02`).

---

## 1. Authoritative Existing Plans & Owner Decisions Bound 1:1

This feature extends and completes six existing repository plans/decisions without creating parallel state machines, codecs, or lease tables:

1. **`doc/03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md` (`P0..P7`; `IMM-01..04`, `ASY-01..08`, `ATTR-01..05`, `REV-01..02`, `PROF-01..03`, `PERF-01..02`):**
   - **Line 28 rule:** *"P3 builds its per-`(arena, generation, node, attr)` gate on this API [`phase_cell_*_v1` in `node_lifecycle_contracts.spl`] by name; it must not add a second once-only state machine."*
   - **Line 164 owner decision (`REV-01`):** Named SCV pins (`owner option 1 + cap SIMPLE_SCV_PIN_MAX + over-retention warning`).
   - **P1 census & Default-On Gate:** `SIMPLE_REQUIRED_INIT_CHECK` defaults to `"off"` due to 146 compiler rows / 58 sites / 26 classes.
2. **`doc/05_design/compiler/data/immutable_views_async_init_p0_inventory_2026-11-13.md`:**
   - **Row A.11 (`REV-02`):** Frozen pointer-free payload = `canonical_cache_codec_v1.spl` **kind id 6** + encode/decode + CAS tag (`verified_cas_store.spl`) + pointer-free spec.
3. **`doc/08_tracking/data_attributes_program_progress_2026-11-07.md`:**
   - Tracks `W2b`, `W2c`, `W3b`, `W8`, the binding **Default-On Rule (lines 111–120)** (pure-Simple specs green, off-identity proven, Phase-3 bootstrap with wall time & peak RSS recorded = `PERF-01`), and Wave 1–7 PRs (`#12599`, `#12600`, `#12606`, `#12609`, `#12621`, `#12626`).
4. **`doc/08_tracking/bug/immutable_async_open_questions_2026-11-15.md`:**
   - **§4 Owner Decision (2026-11-15):** Producer input to `async_init(...)` must be immutable at assignment; landed default-off in `InitCapabilityScanV1` (`#9311`, 12/12).
   - **§3:** Statement-start `await x.f` does not lower to `HirExprKind.Await`, causing false-positive `E_ATTR_NOT_READY`.
   - **§2:** `E_ATTR_NOT_READY` still lacks alias/view (`b.immutable()`) and exported callable readiness flow.
   - **§5:** `REV-01` SCV pin exists (`6/6`), `REV-02` `FileAstV1` codec pinned (`5/5`), generic `FrozenImmutable<T>` kind id `6` & handle lease binding remain open.
5. **`doc/03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md` (lines 71–97):**
   - Reuse `data_schema_contracts_v3.spl`, `data_schema_resolver_v3.spl`, `data_schema_sdn_v3.spl`, and `DataSemanticTypeIdentityV1`.
   - **Do NOT duplicate `async_init_registry_v1.spl`'s lifecycle state machine** — extend/back it with numeric-ID indexing and runtime wait/wake without creating a second state machine.
   - Complete imported constructor metadata (default presence, requiredness, async eligibility) across the import surface so `sites_unjudged -> 0`, implement exported callable readiness across module/generic/trait boundaries, and enforce terminal failure per attempt (retry requires owner authority + fresh identity).
6. **`doc/03_plan/compiler/cache/pseudo_immutable_cache_impl_plan.md` & `doc/05_design/compiler/cache/pseudo_immutable_cache_async_build_design.md` (`C1..C5`, `S1-1..S3-7`):**
   - `C4` pseudo-immutable write-once scalar/dense-array/sparse-hash slots; `.spab` `0x0900` set-once bitmap (`flat_pool_packed_v1.spl`), `.sphb` (HIR), `.spmb` (MIR), and `FPT1` (`frozen_provider_table_v1.spl`) / `frozen_provider_mmap_v1.spl` (PR `#15374`) / `FPT2`/`TLDRP1` slabs.

---

## 2. Existing Plan Reconciliation & Landed-vs-Remaining Delta

| Area | Already Landed on `origin/release/1.0.0` (`614996471ee`) | Remaining Work (Scoped to `P1..P7` / `IMM-*` / `ASY-*` / `REV-*` / `C4`) |
|---|---|---|
| **Write-once phase cells & node lifecycle** | `#8829`: `PhaseCellStateV1`, `PhaseCellTableV1`, `phase_cell_*_v1`, `NodeConstructionFactsV1` (`node_lifecycle_contracts.spl`). Wave 3 PR `#12606`: `NotInitNodeV1<T>` / `NodeRegionTableV1`. `async_init_registry_v1.spl` (11/11). | Add `AsyncInitWaitPortV1` (`rt_phase_cell_wait_u32_v1` / `rt_phase_cell_wake_v1` + `async_host` `Waker` / `fiber_sched_wake`) and numeric-ID slot indexing **underneath** `AsyncInitRegistryV1` + `phase_cell_*_v1` (zero duplicate state machine). |
| **Required-init & capability escape** | `#8860` / `#8881`: `required_field_init_v1.spl`, `SIMPLE_REQUIRED_INIT_CHECK` gate, `@required_init(error\|warning)`. `#9311`: `InitCapabilityScanV1` (`E_INIT_CAPABILITY_ESCAPE`, 12/12, default off). Imported async-managed constructor checks already landed via `ModuleSurfaceField.has_default`, `ModuleSurfaceComposite.async_immutable` / `async_immutable_fields` (`module_surface_types.spl:64,74-75`), `module_import_registration.spl:29`, and `required_field_init_v1_spec.spl:143-166`. | (a) Complete non-async & cached-interface (`hir_codec.spl`, `abi_interface.spl`, `module_surface_declarations.spl`) constructor metadata so `sites_unjudged -> 0` + exported callable readiness; (b) statement-start `await x.f` parser/HIR fix (`parser_stmts.spl`); (c) `E_ATTR_NOT_READY` across `Immutable<T>`/aliases; (d) cached `init_capability_escape_mode_reload_v1()`; (e) migrate ~146 `# DESUGARED` compiler rows (`206` markers) + 9 plain classes -> `0`, then pass Phase-3 `PERF-01` before default-on flip. |
| **Read-only capability projection (`W2c`)** | `types.spl` (`Immutable<T>`/`RevisionImmutable<T>`/`FrozenImmutable<T>` lower to `T`); `statements.spl` (`E_IMMUTABLE_WRITE`, `E_FROZEN_ALIAS`, `val` alias propagation); Wave 3 PR `#12606` (`me` method rejection). | Add `.immutable()` / `.snapshot()` / `.frozen_copy()` detached-copy producers for classes and propagate capability tracking across return/field positions (`IMM-01..04`). |
| **`FrozenImmutable<T>` codecs & `MAP_SHARED` (`REV-02`)** | `frozen_immutable_codec_v1.spl` (canonical SDN + SHA-256 seal); `canonical_cache_codec_v1.spl` (kinds 1–5); `flat_pool_packed_v1.spl` (`.spab` `SPLARTF1`, `0x0900` set-once bitmap); PR `#15374` `frozen_provider_table_v1.spl` (`FPT1`) + `frozen_provider_mmap_v1.spl` (`PersistentMappedFileViewV1`); `read_only_file_view.spl` + `runtime_file_view.c` (`MAP_SHARED` / `CreateFileMappingW`). | Implement `canonical_cache_codec_v1.spl` **kind id `6`** + CAS tag (`P0` row A.11) and pointer-free `.spab` (`0x0900`) / `FPT1`/`FPT2`/`TLDRP1` `MAP_SHARED` integration via `frozen_provider_mmap_v1.spl` + `PersistentMappedFileViewV1` (no duplicate binary format). |
| **Multi-revision reader leases (`REV-01`)** | `compile_snapshot_retention_v1.spl`: `scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1` (`receipts/<rev>.pin.<pid>`), `SIMPLE_SCV_PIN_MAX` (default 16), `scv_compile_snapshot_pin_warning_v1` (6/6), plus `ProviderPinLeaseV1` (`frozen_provider_table_v1.spl`). | Bind `RevisionImmutable<T>` handles and `src/app/simple_lsp_mcp/` document sessions directly to `scv_compile_snapshot_lease_pin_v1` / `..._unpin_v1` and `ProviderPinLeaseV1` (no separate lease table). |
| **AST / HIR / TLDR adoption** | Wave 5 PR `#12621` (`HirColumnArenaV1`), `AstPoolSnapshotV1` (`ast_pool_snapshot_v1.spl`), `GenericTemplateEntryV1.open_needs` (`#12420` S3-F1, `generic_tldr_view_v1.spl`), `DirectoryTldrSourceSnapshotV2`. | Adopt `@support_async_immutable` + `AsyncInitRegistryV1` wait port + `FrozenImmutable<T>` (`kind id 6` / `.spab` `MAP_SHARED`) on `AstPoolSnapshotV1`, `HirColumnArenaV1`, and `GenericTemplateEntryV1.open_needs` / `DirectoryTldrSourceSnapshotV2`. |

---

## 3. `# DESUGARED` Census Breakdown in `src/compiler/`

A direct scan of `src/compiler/` confirms **206 `# DESUGARED` comments** (corresponding to the 146 `E_ATTR_REQUIRED_UNINIT` rows / 58 sites / 26 classes reported in the 2026-11-13 census, where 130/149 rows were `has_<f>: bool` + `<f>: T` pairs):
- `src/compiler/20.hir/hir_definitions.spl`: 33
- `src/compiler/10.frontend/treesitter_types.spl`: 27
- `src/compiler/10.frontend/parser_types.spl`: 23
- `src/compiler/10.frontend/parser_types_expr.spl`: 15
- `src/compiler/35.semantics/macro_contracts.spl`: 9
- `src/compiler/55.borrow/borrow_check/lifetime.spl`: 9
- `src/compiler/55.borrow/borrow_check/borrow_graph.spl`: 8
- `src/compiler/35.semantics/macro_check/hygiene.spl`: 8
- `src/compiler/15.blocks/blocks/definition.spl`: 6
- `src/compiler/10.frontend/ast.spl`: 5
- Remaining ~63 across `00.common`, `10.frontend/desugar`, `15.blocks`, `30.types`, `35.semantics`, `55.borrow/gc_analysis`, `70.backend`, `90.tools/async_integration.spl`, `99.loader/loader/compiler_sffi.spl`, `99.loader/module_resolver/types.spl`, plus 9 plain-field classes (`LlvmBackend`, `BlockBuilder`, `TensorSuffix`, `MaybeUninit`, `DataLoaderIterator`, `JitExecutionEngine`, `LoaderInstantiationRecord`, `ThreePayloadObjectReadEvidenceV1`).

---

## 4. Key Architectural & Build Constraints

1. **Carbon 16-Pack DAG (`config/build/carbon_lib_packs.sdn`):** `simple_common` has `deps: none`; `simple_nogc_sync_mut` depends on `simple_common + simple_nogc_sync_immut + simple_nogc_async_mut`; `compiler_hir` (`20.hir..35.semantics`) depends strictly on `compiler_front + simple_common`; `src/lib/scv/` is standalone outside the 16 packs.
2. **Slim-Core Closure Ratchet (`test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl`):** `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26` (`src/compiler/15.blocks/blocks/default_composition.spl`) and `CLI_MAIN_CLOSURE_CEILING = 1669` (`src/app/cli/main.spl`) must not grow.
3. **Seed & Runtime Parity:** Pure-Simple implementation works on Linux, macOS, FreeBSD, and Windows (`CreateFileMappingW`/`MapViewOfFile`, `WaitOnAddress`/`WakeByAddressAll` vs. POSIX `mmap`/`futex` on inline 32-bit `uint32_t` subwords).
