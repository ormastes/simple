# Simple Bootstrap Redesign & GitHub Release Alignment (`release/1.0.0`)

**Date:** 2026-12-06  
**Branch baseline:** `origin/release/1.0.0` @ `bff9d912b8e` (synced past PR #14743..#14805)  
**Machine-readable inventory:** [bootstrap_redesign_inventory_2026-12-06.sdn](bootstrap_redesign_inventory_2026-12-06.sdn)

---

## 1. Deduplication Against Already-Landed `release/1.0.0` Work

| Proposal Area | Already Landed on `release/1.0.0` | Remaining Gap Addressed Here / Next |
|---|---|---|
| Library-unit planner, iface digests, archive/receipt, dynlib, static `.a` | `library_unit_{plan,manifest,iface,archive,dynlib,static,graph,link,role,digest,drift}_v1.spl` (incl. PR #14743 `StaticUnits`, `whole-archive` flags, `driver_aot_optional_packaging_v1`) | Compiler layers still form 1 SCC (`00.common` 18 upward edges, `10.frontend` 16 upward edges) before `10.frontend/simple.sdn` can be split. |
| Per-file pipeline & fiber/worker execution | PR #14743 & #14772 (`native_file_worker_v1.spl` default `"1"`, `.hir-done`/`.mir-done` stamps, `native_file_unit_loop_v1.spl`, `file_fiber_v1.spl`) | **PR A (this change):** eliminate 2-3x full-file `split("\n")` on 128 MiB incremental manifests, short-circuit scope mismatch before row parse, emit `hir_start_ms` + `worker_pid`/`library_id`/`cache_result`/`wait_reason` telemetry on batched receipts. |
| Bootstrap entrypoints | `scripts/bootstrap/bootstrap.shs` + `phase1.shs`..`phase7.shs`, `bootstrap_main_retired_spec.spl` (todo 932), PR #14770 | 446 files under `scripts/bootstrap/` (32 `.pl`, 31 `.py`, 5 `.ps1`, 9 `.sh`, 3 `.cmd`, 1 `.bat`, 279 callers of `bootstrap-from-scratch.sh`). Protected scripts gated by `check-protected-bootstrap-user-permission.shs`. |
| Slim-core source closure | `slim_core_1000_replan_2026-12-05.md` + PR #14788 (`slim_core_closure_ratchet_spec.spl`: `1,443` `main.spl` / `1,475` `bootstrap_main.spl`) | Tracked separately via WP-1..WP-6 toward `<=1,200` and `<=1,000`. |
| GitHub RC & tools release | PR #14713, #14743 (`--file-workers`, `--link-mode`, `--library-units` in `.shs` scripts), PR #14771/#14798/#14805 (`QualificationReceiptV2`, `promote_matrix_v2_cli`), `stage-immutable-draft-assets.shs` | **PR B (next):** remove hardcoded `--file-workers 0` in `platform-wide-rc.yml` / `platform-wide-tools-rc.yml`, wire `--link-mode`, and support independent `compiler-v*` / `tools-v*` draft-verify-promote release tags. |

## 2. Compiler Source Ownership, Manifests & Real Import Graph

Total `.spl` files under `src/compiler/`: **2966** across 16 numbered layers plus root/adapter directories.

### Layer File Counts

| Layer | `.spl` Files | Layer | `.spl` Files |
|---|---:|---|---:|
| `00.common` | 250 | `85.mdsoc` | 162 |
| `10.frontend` | 229 | `90.tools` | 334 |
| `15.blocks` | 45 | `95.interp` | 23 |
| `20.hir` | 140 | `99.loader` | 88 |
| `25.traits` | 11 | `<other:bootstrap_admission>` | 20 |
| `30.types` | 73 | `<other:kernel_plugin_adapter>` | 5 |
| `35.semantics` | 251 | `<other:test>` | 7 |
| `50.mir` | 202 | `<other:test_module>` | 2 |
| `55.borrow` | 17 | `<other:test_pkg>` | 3 |
| `60.mir_opt` | 102 | `<other:weaving>` | 1 |
| `70.backend` | 483 | `<root>` | 6 |
| `80.driver` | 512 | | |

### Existing `src/**/simple.sdn` Manifests (8 total)

| Manifest | `project.name` | `project.type` | Dependencies | Excludes |
|---|---|---|---|---|
| `src/app/simple.sdn` | `simple-app` | `application` | `../compiler, ../lib, ../compiler_rust` | `(none)` |
| `src/compiler/00.common/simple.sdn` | `simple-compiler-common` | `library` | `../../lib` | `(none)` |
| `src/compiler/simple.sdn` | `simple-compiler` | `library` | `./00.common, ../lib, ../compiler_rust` | `["00.common/**"]` |
| `src/compiler_rust/simple.sdn` | `simple-rust-runtime` | `runtime` | `(none)` | `(none)` |
| `src/lib/simple.sdn` | `simple-std` | `library` | `../compiler_rust` | `(none)` |
| `src/package_ownership/simple.sdn` | `simple-cold-package-ownership-policy` | `metadata` | `(none)` | `(none)` |
| `src/plugins/backend_wasm/simple.sdn` | `simple-backend-wasm` | `plugin` | `(none)` | `(none)` |
| `src/runtime/simple.sdn` | `simple.runtime` | `library` | `(none)` | `(none)` |

### Strongly Connected Components (Tarjan over 16 Numbered Layers)

Observed SCC count: **1** — all 16 numbered layers currently form a single cycle:
`00.common, 10.frontend, 15.blocks, 20.hir, 25.traits, 30.types, 35.semantics, 50.mir, 55.borrow, 60.mir_opt, 70.backend, 80.driver, 85.mdsoc, 90.tools, 95.interp, 99.loader`

Because splitting `10.frontend` into its own `simple.sdn` library unit before breaking its upward dependencies would create a package-level cycle (`library_unit_plan_v1` rightly refuses cyclic unit graphs), **PR 1 leaves `10.frontend` inside `simple-compiler`** and records the exact cycle-breaking edges below.

### Exact Cycle-Breaking Edges Required for `00.common` (18 imports)

| Source (`file:line`) | Target Layer | Import |
|---|---|---|
| `src/compiler/00.common/attributes.spl:34` | `10.frontend` | `use compiler.frontend.parser_types.{Attribute}` |
| `src/compiler/00.common/attributes.spl:35` | `10.frontend` | `use compiler.frontend.parser_types_expr.{Expr}` |
| `src/compiler/00.common/compilation_context.spl:14` | `90.tools` | `use compiler.tools.aop.{AopWeaver}` |
| `src/compiler/00.common/compiler_services.spl:15` | `70.backend` | `use compiler.backend.backend_port.{BackendPort}` |
| `src/compiler/00.common/compiler_services.spl:16` | `70.backend` | `use compiler.backend.backend_types.{BackendResult, BackendError}` |
| `src/compiler/00.common/compiler_services.spl:17` | `20.hir` | `use compiler.hir.hir_types.{HirModule}` |
| `src/compiler/00.common/driver_core_types.spl:27` | `70.backend` | `pub use compiler.backend.backend_types.{BackendCompileOptions}` |
| `src/compiler/00.common/runtime_value_v1.spl:4` | `20.hir` | `use compiler.hir.hir_definitions.{HirExpr, HirParam}` |
| `src/compiler/00.common/runtime_value_v1.spl:5` | `20.hir` | `use compiler.hir.hir_types.{SymbolId, HirModule}` |
| `src/compiler/00.common/runtime_value_v1.spl:6` | `50.mir` | `use compiler.mir.mir_types.{MirType, MirTypeKind}` |
| `src/compiler/00.common/assurance/representation_manifest_v1.spl:5` | `35.semantics` | `use compiler.semantics.symbol_id.stable_id.{SymbolComponents}` |
| `src/compiler/00.common/cache_contract/hir_cache_envelope_reader_v1.spl:10` | `10.frontend` | `use compiler.frontend.core.flat_pool_codec.{FlatPoolReader, flat_pool_unescape}` |
| `src/compiler/00.common/_Attributes/decl_attrs.spl:23` | `10.frontend` | `use compiler.frontend.parser_types.{Attribute}` |
| `src/compiler/00.common/_Attributes/decl_attrs.spl:24` | `10.frontend` | `use compiler.frontend.parser_types_expr.{Expr, ExprKind, expr_kind}` |
| `src/compiler/00.common/_Attributes/decl_attrs.spl:25` | `30.types` | `use compiler.types.type_layout.{` |
| `src/compiler/00.common/_Attributes/layout_attrs.spl:23` | `10.frontend` | `use compiler.frontend.parser_types.{Attribute}` |
| `src/compiler/00.common/_Attributes/layout_attrs.spl:24` | `10.frontend` | `use compiler.frontend.parser_types_expr.{Expr, ExprKind, expr_kind}` |
| `src/compiler/00.common/_Attributes/layout_attrs.spl:25` | `30.types` | `use compiler.types.type_layout.{` |

### Exact Cycle-Breaking Edges Required for `10.frontend` (16 imports, excluding internal `compiler.core.*`)

| Source (`file:line`) | Target Layer | Import |
|---|---|---|
| `src/compiler/10.frontend/facet_static_binding.spl:33` | `20.hir` | `use compiler.hir.hir_types.{HirModule}` |
| `src/compiler/10.frontend/parser_types.spl:14` | `15.blocks` | `use compiler.blocks.value.{ResolvedBlock}` |
| `src/compiler/10.frontend/parser_types_expr.spl:34` | `15.blocks` | `use compiler.blocks.value.{BlockValue}` |
| `src/compiler/10.frontend/core/representation_declarations_v1.spl:6` | `35.semantics` | `use compiler.semantics.symbol_id.stable_id.{SymbolComponents, stable_symbol_id}` |
| `src/compiler/10.frontend/core/hir/lowering.spl:17` | `20.hir` | `use compiler.hir.hir_lowering.types.{` |
| `src/compiler/10.frontend/core/hir/lowering.spl:20` | `20.hir` | `use compiler.hir.hir_lowering.items.*` |
| `src/compiler/10.frontend/core/hir/lowering.spl:21` | `20.hir` | `use compiler.hir.hir_lowering.expressions.*` |
| `src/compiler/10.frontend/core/hir/lowering.spl:22` | `20.hir` | `use compiler.hir.hir_lowering.statements.*` |
| `src/compiler/10.frontend/core/mir/lowering.spl:11` | `50.mir` | `use compiler.mir._MirLowering.bootstrap_globals.{bootstrap_lower_hir_globals_to_mir_module_for_target}` |
| `src/compiler/10.frontend/desugar/collection_desugar.spl:30` | `15.blocks` | `use compiler.blocks.sugar_registry.{` |
| `src/compiler/10.frontend/generated/ast_semantic_value.spl:6` | `15.blocks` | `use compiler.blocks.value.*` |
| `src/compiler/10.frontend/treesitter/outline.spl:18` | `15.blocks` | `use compiler.blocks.definition.{BlockDefinition}` |
| `src/compiler/10.frontend/treesitter/outline_lexer.spl:13` | `15.blocks` | `use compiler.blocks.session_catalog.{SessionBlockCatalog}` |
| `src/compiler/10.frontend/treesitter/outline_lexer.spl:14` | `15.blocks` | `use compiler.blocks.registry.{block_registry_to_session_catalog}` |
| `src/compiler/10.frontend/_FlatAstBridge/convert_nodes.spl:61` | `15.blocks` | `use compiler.blocks.value.{BlockValue}` |
| `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl:27` | `35.semantics` | `use compiler.semantics.layer_dag_checker.{LayerDagRegistry, check_layer_dag}` |

## 3. Bootstrap Scripts & Caller Inventory

- Total files under `scripts/bootstrap/`: **446**
- By extension: `.awk`: 1, `.bat`: 1, `.c`: 1, `.cmd`: 3, `.csm`: 1, `.json`: 1, `.pl`: 32, `.pm`: 8, `.ps1`: 5, `.py`: 31, `.sdn`: 3, `.sh`: 9, `.shs`: 317, `.spl`: 22, `.stderr`: 1, `.stdout`: 6, `.tsv`: 3, `.txt`: 1
- Options parsed in `scripts/bootstrap/bootstrap.shs`: **95**
- Legacy Python/Perl/PowerShell/batch/sh files under `scripts/bootstrap/`: `.pl`=32, `.py`=31, `.sh`=9, `.ps1`=5, `.cmd`=3, `.bat`=1

### Top Referenced Bootstrap Files (across `.github/workflows/`, `scripts/`, `test/`, `config/`)

| Script | Referencing Files |
|---|---:|
| `scripts/bootstrap/bootstrap-from-scratch.sh` | 279 |
| `scripts/bootstrap/phase4.shs` | 57 |
| `scripts/bootstrap/run-process-group-timeout.shs` | 57 |
| `scripts/bootstrap/resume-stage3-from-admitted.sh` | 55 |
| `scripts/bootstrap/bootstrap-phase-verification.shs` | 50 |
| `scripts/bootstrap/build-phase3-phase4.sh` | 46 |
| `scripts/bootstrap/build-phase3-phase4.shs` | 44 |
| `scripts/bootstrap/bootstrap.sh` | 30 |
| `scripts/bootstrap/bootstrap.shs` | 29 |
| `scripts/bootstrap/run-process-group-bounded-log-windows.py` | 24 |
| `scripts/bootstrap/bootstrap-windows.sh` | 23 |
| `scripts/bootstrap/build-phase3-phase4.bat` | 23 |
| `scripts/bootstrap/produce-bootstrap-planner-admission-v2.shs` | 20 |
| `scripts/bootstrap/bootstrap-cache-lineage.shs` | 19 |
| `scripts/bootstrap/phase2-runtime-capsule.shs` | 19 |

## 4. CI RC & Release Publisher Inventory

Recent `platform-wide-rc.yml` runs (`47488513345`, `47566232501`) failed with HIR aggregate blocks (`--file-workers 0` forced in workflow YAML despite PR #14713 flipping script defaults to `1`) and 5h40m timeouts on macOS/host jobs. `platform-wide-tools-rc.yml` also hardcodes `--file-workers 0` on lines 332, 444, and 583.

| Workflow | Creates/Publishes Release |
|---|---|
| `.github/workflows/aot-lane-fences.yml` | `True` |
| `.github/workflows/build-binaries.yml` | `True` |
| `.github/workflows/candidate.yml` | `True` |
| `.github/workflows/directx-d3d11-lifecycle.yml` | `True` |
| `.github/workflows/macos-arm64-p4-ci.yml` | `True` |
| `.github/workflows/phase-ladder.yml` | `True` |
| `.github/workflows/platform-wide-rc.yml` | `True` |
| `.github/workflows/platform-wide-tools-rc.yml` | `True` |
| `.github/workflows/publish.yml` | `False` |
| `.github/workflows/release-convergence-checkpoint.yml` | `False` |
| `.github/workflows/release.yml` | `True` |
| `.github/workflows/simpleos-guest-command-owner-check.yml` | `True` |
| `.github/workflows/t32-tools-build.yml` | `True` |
| `.github/workflows/t32-tools-release.yml` | `False` |
| `.github/workflows/whole-test-lanes.yml` | `True` |

## 5. Delivery Sequence Tracker (6 Changes Across 3 PRs)

| Change | Scope | PR / Status |
|---|---|---|
| 1. Inventory & baseline | Real import graph, manifests, slim baseline, bootstrap callers, release publishers | **PR A (this change)** |
| 2. Compiler library slice | Static `--library-units` + `library_unit_static_v1.spl` landed in PR #14743; cycle edges documented in Change 1 | **Landed (PR #14743) / cycle edges recorded** |
| 3. Compiler partition | Break `00.common` (18 edges) and `10.frontend` (16 edges) cycles and add `10.frontend/simple.sdn` + downstream units | Follow-up PR |
| 4. Async single-file pipeline & optimization | Eliminate 3x manifest splits, short-circuit scope mismatch, batched `hir_start_ms` + `worker_pid` receipt telemetry | **PR A (this change)** |
| 5. Consolidate entrypoints | Retire remaining non-`.shs`/`.spl` bootstrap helpers after caller migration + protected-script manifest update | Separate protected-bootstrap PR |
| 6. CI RC for `simple` and `tools` | Wire `--file-workers=1`, `--link-mode`, immutable `compiler-v*` / `tools-v*` draft-verify-promote tags in `platform-wide-rc.yml` & `platform-wide-tools-rc.yml` | **PR B (next)** |
