# Release 1.0.0 Compile Hot-File Proxy Investigation & Safe Cleanups — TODO `#758` (2026-12-30)

- **Worktree / Branch:** `/home/yoon/dev/wt-rel100-c3-758` (`work/rel100-c3-todo758-hot-proxies-20261230`)
- **Base Commit (`origin/release/1.0.0`):** `c1654610edda58be623fd486cf67ef8461369052`
- **Plan Reference:** `doc/03_plan/compiler/perf/compile_hot_file_optimization_2026-12-02.md` (§ "Historical Linux per-file diagnostic" line 42, § "Source inventory (fallback proxies, not compile times)", `HOT-04`..`HOT-07`)
- **Environment:** `linux_aarch64` (`Linux 6.17.0-1032-nvidia aarch64`)
- **Verification Runner:** `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple` (`rust_seed --mode=interpreter`, SHA-256 `60980a2cfab66e2bebc0577320c6d8957388314f3dbceda0153a3347b407bc21`)

---

## 1. Full-Tree Proxy Measurements at `c1654610edda5` (`src/compiler/` + `src/lib/`)

Inventory scope covers all **`13,101`** production `.spl` files under `src/compiler/` and `src/lib/` (excluding vendored sources):
- `src/compiler/`: **`3,321`** `.spl` files, **`1,133,623`** lines, **`55,016,355`** bytes
- `src/lib/`: **`9,780`** `.spl` files, **`1,942,280`** lines, **`85,736,769`** bytes

### 1A. Top 5 Largest `.spl` Source Files (`src/compiler/` + `src/lib/`)

**By bytes:**

| Rank | Path | Lines | Bytes | Direct `use` | Unique Owners | Dup `use` Rows | Unused Imported Syms | Fan-In (`src/` / `src+test`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_layout_engine.spl` | 10,073 | 637,815 | 23 | 12 | 12 | 15 | 5 / 7 |
| 2 | `src/lib/nogc_sync_mut/js/engine/interpreter_native.spl` | 11,549 | 615,325 | 44 | 29 | 16 | 24 | 3 / 7 |
| 3 | `src/lib/gc_async_mut/web/browser_session.spl` | 8,738 | 467,684 | 45 | 48* | 1 | 21 | 32 / 185 |
| 4 | `src/lib/gc_async_mut/gpu/engine2d/engine.spl` | 7,637 | 401,556 | 60 | 60 | 0 | 5 | 86 / 387 |
| 5 | `src/compiler/50.mir/_MirLowering/module_lowering.spl` *(excluded `50.mir`)* | 6,430 | 388,143 | 111 | 109 | 2 | 10 | 67 / 717 |

*\*`browser_session.spl` also carries `pub use` / `export use` re-export edges.*

**By lines:** `#1` `interpreter_native.spl` (`11,549` L, `615,325` B), `#2` `simple_web_html_layout_renderer_layout_engine.spl` (`10,073` L, `637,815` B), `#3` `browser_session.spl` (`8,738` L, `467,684` B), `#4` `src/lib/gc_async_mut/web/browser_session_runtime.spl` (`8,380` L, `384,045` B, `42` `use`, fan-in `24 / 154`), `#5` `engine.spl` (`7,637` L, `401,556` B).

**Top 5 Largest `.spl` Source Files in `src/compiler/` only:**

| Rank | Path | Lines | Bytes | Direct `use` | Unique Owners | Dup `use` Rows | Fan-In (`src/` / `src+test`) |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | `src/compiler/50.mir/_MirLowering/module_lowering.spl` *(excluded `50.mir`)* | 6,430 | 388,143 | 111 | 109 | 2 | 67 / 717 |
| 2 | `src/compiler/80.driver/driver_aot_native_output.spl` *(already pinned)* | 4,936 | 286,001 | 80 | 80 | 0 | 4 / 25 |
| 3 | `src/compiler/50.mir/array_move/mir_m6_ownership_v1.spl` *(excluded `50.mir`)* | 4,866 | 276,450 | 7 | 7 | 0 | 14 / 14 |
| 4 | `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl` *(cleaned)* | 4,528 | 272,601 | 28 -> **26** | 26 | 2 -> **0** | 0 / 0 *(re-exported by `mir_to_llvm.spl`)* |
| 5 | `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl` | 4,131 | 268,923 | 32 | 28 | 4 | 2 / 9 |

### 1B. Top 5 Most Import-Heavy `.spl` Files (Direct `use ` Count)

**Overall (`src/compiler/` + `src/lib/`):**

| Rank | Path | Direct `use` | Unique Owners | Dup `use` Rows | Unused Imported Syms | Lines | Bytes | Fan-In (`src/` / `src+test`) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| 1 | `src/compiler/10.frontend/core/parser_stmts.spl` *(cleaned)* | 115 -> **18** | 18 | 97 -> **0** | 32 -> **0** | 3,819 | 183,350 | 11 / 30 |
| 2 | `src/compiler/50.mir/_MirLowering/module_lowering.spl` *(excluded `50.mir`)* | 111 | 109 | 2 | 10 | 6,430 | 388,143 | 67 / 717 |
| 3 | `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` *(cleaned)* | 101 -> **84** | 86 -> **84** | 15 -> **0** | 13 -> **0** | 3,580 | 246,712 | 4 / 15 |
| 4 | `src/compiler/50.mir/_MirLoweringExpr/calls_direct_invoke_v1.spl` *(excluded `50.mir`)* | 97 | 91 | 6 | 36 | 2,169 | 145,634 | 54 / 54 |
| 5 | `src/compiler/50.mir/_MirLoweringExpr/switch_enum_match_flat_v1.spl` *(excluded `50.mir`)* | 96 | 90 | 6 | 48 | 2,101 | 146,216 | 54 / 54 |

*(Tied at 96 direct `use` in excluded `50.mir/_MirLoweringExpr/`: `switch_option_handles_v1.spl`, `calls_lambda_lift_v1.spl`, `calls_lambda_capture_v1.spl`.)*

**Top 5 Editable Import-Heavy `.spl` Files (outside `30.types` / `40.mono` / `50.mir` / `99.loader`):**
1. `src/compiler/10.frontend/core/parser_stmts.spl` (`115 -> 18` `use`, `18` owners, `3,819` L, `183,350` B, fan-in `11 / 30`)
2. `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` (`101 -> 84` `use`, `86 -> 84` owners, `3,580` L, `246,712` B, fan-in `4 / 15`; Rank #20 in historical Linux 1,716-file timing table at `28.9 s` wall / `24.26 s` HIR)
3. `src/compiler/10.frontend/core/parser.spl` (`82` `use`, `25` owners, `1,917` L, `95,252` B, fan-in `77 / 583`)
4. `src/compiler/80.driver/driver_source_parse_selected.spl` (`82` `use`, `76` owners, `759` L, `49,780` B, fan-in `4 / 7`)
5. `src/compiler/10.frontend/core/_ParserDecls/fn_struct_decls.spl` (`81` `use`, `21` owners, `1,715` L, `82,232` B, fan-in `2 / 3`)

### 1C. Macro and Aspect Owner Files in `src/compiler/`

`src/compiler/` contains **`27` macro owner files** and **`47` aspect/AOP owner files**.

**Top 10 Macro Owners in `src/compiler/` (by bytes):**

| Rank | Path | Lines | Bytes | Direct `use` | Unique Owners | Fan-In (`src/` / `src+test`) |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `src/compiler/10.frontend/cache_artifact/macro_reference_projector.spl` *(optimized)* | 724 -> **731** | 33,730 | 3 | 3 | 3 / 11 |
| 2 | `src/compiler/10.frontend/cache_artifact/macro_category_projection_v2.spl` | 427 | 25,019 | 12 | 12 | 4 / 6 |
| 3 | `src/compiler/00.common/cache_contract/macro_reference_manifest_v1.spl` | 565 | 24,962 | 4 | 4 | 11 / 26 |
| 4 | `src/compiler/10.frontend/cache_artifact/macro_source_from_parse_v1.spl` | 465 | 19,790 | 5 | 5 | 3 / 8 |
| 5 | `src/compiler/30.types/macro_checker.spl` *(excluded `30.types`)* | 642 | 19,415 | 1 | 1 | 0 / 0 |
| 6 | `src/compiler/80.driver/cache/macro_forward_transport_v1.spl` | 292 | 15,725 | 8 | 8 | 1 / 2 |
| 7 | `src/compiler/00.common/cache_contract/macro_rr_contract_v1.spl` | 295 | 13,825 | 2 | 2 | 5 / 8 |
| 8 | `src/compiler/80.driver/cache/macro_rr_inventory_v1.spl` | 268 | 13,700 | 5 | 5 | 3 / 6 |
| 9 | `src/compiler/35.semantics/macro_check/hygiene.spl` | 366 | 13,018 | 0 | 0 | 1 / 2 |
| 10 | `src/compiler/10.frontend/parser/macro_registry.spl` | 341 | 12,067 | 0 | 0 | 3 / 13 |

**Top 10 Aspect / AOP Owners in `src/compiler/` (by bytes & import fan-out):**

| Rank (Bytes) | Path | Lines | Bytes | Direct `use` | Unique Owners | Fan-In (`src/` / `src+test`) |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `src/compiler/50.mir/mir_aop_denial_release.spl` *(excluded `50.mir`)* | 1,341 | 65,639 | 3 | 3 | 1 / 1 |
| 2 | `src/compiler/50.mir/mir_aop_injection.spl` *(excluded `50.mir`)* | 1,132 | 57,593 | 11 | 11 | 9 / 28 |
| 3 | `src/compiler/10.frontend/core/aop.spl` | 791 | 31,296 | 1 | 1 | 11 / 38 |
| 4 | `src/compiler/50.mir/hwir/aspects.spl` *(excluded `50.mir`)* | 487 | 26,176 | 3 | 3 | 6 / 15 |
| 5 | `src/compiler/00.common/cache_contract/aspect_match_shard_v1.spl` *(optimized)* | 571 -> **572** | 25,528 | 6 | 6 | 19 / 58 |
| 6 | `src/compiler/10.frontend/aspect_registry.spl` | 538 | 24,567 | 0 | 0 | 17 / 32 |
| 7 | `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl` *(already pinned)* | 401 | 20,623 | 15 | 15 | 5 / 12 |
| 8 | `src/compiler/70.backend/backend/interpreter_aop_weave.spl` *(cleaned)* | 389 | 19,149 | 12 -> **10** | 10 | 0 / 0 *(wildcard-imported by `interpreter_calls.spl`)* |
| 9 | `src/compiler/00.common/cache_contract/aspect_decl_section_v1.spl` | 381 | 18,771 | 4 | 4 | 2 / 6 |
| 10 | `src/compiler/35.semantics/aspect_seal/facet_model.spl` | 468 | 18,734 | 3 | 3 | 3 / 8 |

**Top Import-Heavy Aspect Owners in `src/compiler/`:**
- `#1` `src/compiler/80.driver/driver_pipeline_aop.spl` (`19 -> 18` `use`, `19 -> 18` owners, `343` L, `17,914` B, fan-in `2 / 4`)
- `#2` `src/compiler/80.driver/cache/aspect_tldr_section_writer_v1.spl` (`17` `use`, `17` owners, `281` L, `13,122` B, fan-in `1 / 5`)
- `#3` `src/compiler/80.driver/cache/aop_match_cache_driver_v1.spl` (`15` `use`, `15` owners, `401` L, `20,623` B, fan-in `5 / 12`)
- `#4` `src/compiler/70.backend/backend/interpreter_aop_weave.spl` (`12 -> 10` `use`, `10` owners, `389` L, `19,149` B)
- `#5` `src/compiler/80.driver/cache/directory_aspect_semantic_v2.spl` (`12` `use`, `12` owners, `159` L, `11,533` B, fan-in `2 / 7`)
- `#7` `src/compiler/10.frontend/core/_ParserDecls/bitfield_aop_arch_decls.spl` (`11 -> 7` `use`, `11 -> 7` owners, `269` L, `11,283` B, fan-in `2 / 2`)

*Note on `aspect_validation.spl:246` and `aspect_weave.spl:234`:* both retain an intentional trailing `use compiler.hir.hir_types.{HirModule}` alongside `use compiler.hir.hir_types.*` with the comment `explicit: a glob is not an import-origin for surface projection`; those explicit surface-origin edges were preserved untouched.

---

## 2. Zero-Risk Cleanups Applied (No API Changes)

| File | Category (`#758`) | Change Applied | Impact |
|---|---|---|---|
| `src/compiler/10.frontend/core/parser_stmts.spl` | `#1` import-heavy overall (`HOT-05`) | Consolidated 114 top-header `use` rows into 17 owner blocks (+1 existing mid-file owner = 18 total) and pruned 32 unused symbol bindings (`0` external/glob callers across repo) | **`115 -> 18` `use` rows (`-84.3%`, `-97` duplicate TLDR/HIR import rows, `-32` dead bindings)** |
| `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` | `#3` import-heavy overall & `#20` Linux HIR hotspot (`HOT-05`) | Consolidated 7 duplicate owners (`driver_hir_cache` `8->1`, `driver_log_helpers` `3->1`, `hir_codec` `3->1`, `driver_core_types` `2->1`, `native_mir_shard` `2->1`, `driver_phase_gates` `2->1`, `hir_lowering.items` `2->1`), severed 2 dead provider edges (`compiler.frontend.frontend`, `compiler.common.diagnostics.span`), pruned 10 unused bindings | **`101 -> 84` `use` rows (`-17` rows, `-2` false cross-module invalidation edges)** |
| `src/compiler/70.backend/backend/_MirToLlvm/core_codegen.spl` | `#4` largest in `src/compiler/` (`HOT-04`/`HOT-05`) | Consolidated duplicate `compiler.mir.mir_instruction_support` (`2->1`) and `std.nogc_async_mut.io.env_ops` (`2->1`) rows while keeping 100% of imported symbols for `mir_to_llvm.*` | **`28 -> 26` `use` rows (`0` duplicate owners)** |
| `src/compiler/80.driver/driver_tldr_import_route_v1.spl` | Per-file TLDR import route owner (`HOT-05`) | Consolidated duplicate `compiler.driver.cache.tldr_summary_v1` (`2->1`) rows | **`10 -> 9` direct `use` rows (`0` duplicate owners)** |
| `src/compiler/10.frontend/cache_artifact/macro_reference_projector.spl` | `#1` largest macro owner (`HOT-06`) | (1) Deduplicated `_member_root(members)` SHA-256 hash inside `_entry_without_keys`; (2) precomputed active `local_entries` on `_KeyCtxV1` so `_project_active_v1`, `_key_of_local`, `_use_of`, and `_members_of_ctx` run `_entry_without_keys` once per active macro instead of twice and reuse cached member names/roots across invocations; (3) converted `macro_bound_name_index_v2` from `O(|unique_names| * |bindings|)` nested scan to single-pass `Dict<text, [text]>` grouping | **`2x -> 1x` active macro entry SHA-256 passes; `O(N^2) -> O(N)` bound-name indexing; bit-exact digests** |
| `src/compiler/00.common/cache_contract/aspect_match_shard_v1.spl` | `#2` editable aspect owner, fan-in `58` (`HOT-07`) | Computed `val canon = _canon(r.nodes, r.node)` once in `pointcut_selector_parse_v1` instead of recursively serializing the selector AST twice (0 added branches, preserving AW-0b MC/DC decision/condition inventory) | **`2x -> 1x` recursive selector canonicalization; bit-exact selector digest** |
| `src/compiler/80.driver/driver_pipeline_aop.spl` | `#1` import-heavy aspect owner (`HOT-05`/`HOT-07`) | Removed trailing dead `use compiler.common.diagnostics.span.{Span}` and 2 unused `mir_aop_injection` bindings | **`19 -> 18` `use` rows (`-1` false `span` invalidation edge)** |
| `src/compiler/70.backend/backend/interpreter_aop_weave.spl` | `#4` import-heavy aspect owner (`HOT-05`/`HOT-07`) | Consolidated 3 `compiler.hir.hir_types` `use` rows into 1 and pruned unused `SymbolId` | **`12 -> 10` `use` rows (`0` duplicate owners)** |
| `src/compiler/80.driver/cache/directory_aspect_semantic_v2.spl` | `#5` import-heavy aspect owner (`HOT-05`/`HOT-07`) | Pruned unused `HirType` binding | **`-1` dead type binding (`0` duplicate owners)** |
| `src/compiler/10.frontend/core/_ParserDecls/bitfield_aop_arch_decls.spl` | `#7` import-heavy aspect owner (`HOT-05`/`HOT-07`) | Removed 4 completely dead `use` rows left over from `parser_decls` extraction (`lexer`, `parser_expr`, `parser_stmts`, `parser_cli`) | **`11 -> 7` `use` rows (`-4` false cross-module dependency/cycle edges)** |

Across the 7 import-cleaned compiler files, direct `use` rows dropped from **`296 -> 174` (`-122` rows, `-41.2%`)** and **`7` dead cross-module invalidation edges** were eliminated.

### Remaining / Deferred Follow-Up Lanes
- Excluded compiler lanes (`src/compiler/50.mir/_MirLoweringExpr/*.spl` carrying `83–97` `use` rows with `33–63` split-leftover unused bindings each, `src/compiler/50.mir/_MirLowering/module_lowering.spl` at `111` `use`, and `src/compiler/30.types/macro_checker.spl`) were intentionally not edited to avoid active peer ownership collisions.
- `src/lib/` largest files (`simple_web_html_layout_renderer_layout_engine.spl` `12` dup rows, `interpreter_native.spl` `16` dup rows) were measured and left untouched in this compiler lane to avoid cross-pack stdlib churn.
- End-to-end rebuilt self-hosted Stage-4 per-file compile timings (`crit_todo758_proxy_perf`) continue to await admitted Stage-4 CLI (`todo:725`).

---

## 3. Verification Receipts (`rust_seed --mode=interpreter` + `/usr/bin/time -v`)

All specs executed with `SIMPLE_LIB=/home/yoon/dev/wt-rel100-c3-758/src` on `/home/yoon/.cache/vp-close-20261230/cargo-target/bootstrap/simple`:

| Spec | Verdict | User / Sys Time | Wall Time | Max RSS (`KiB`) |
|---|---|---:|---:|---:|
| `test/01_unit/compiler/80.driver/aot_native_output_import_edges_spec.spl` | **`4/4 PASS`** | `1.65s / 0.16s` | `0:21.53` | `150,860` |
| `test/01_unit/compiler/cache/macro_reference_projector_spec.spl` | **`13/13 PASS`** | `0.45s / 0.09s` | `0:03.53` | `150,860` |
| `test/01_unit/compiler/aop/aspect_match_shard_v1_spec.spl` | **`36/36 PASS`** | `0.52s / 0.10s` | `0:02.09` | `150,728` |
| `test/01_unit/compiler/cache/directory_aspect_semantic_v2_spec.spl` | **`14/14 PASS`** | `2.15s / 0.12s` | `0:25.86` | `151,404` |
| `test/01_unit/compiler/interpreter/interpreter_aop_weave_spec.spl` | **`15/15 PASS`** | `1.04s / 0.13s` | `0:05.37` | `150,740` |
| `test/01_unit/compiler/driver/tldr_import_route_comment_triple_quote_regression_spec.spl` | **`2/2 PASS`** | `5.43s / 1.04s` | `0:07.37` | `750,076` |
| `test/01_unit/compiler/frontend/parser_stmt_assign_decode_spec.spl` | **`4/4 PASS`** | `2.59s / 0.53s` | `0:03.19` | `359,256` |
| `test/01_unit/compiler/parser/bitfield_bare_width_spec.spl` | **`4/4 PASS`** | `2.17s / 0.49s` | `0:02.77` | `359,584` |

**Total Unit Spec Assertions:** **`92/92 PASS`, `0 FAIL`**.

- **Runtime Env / Process Guard:**
  - `sh scripts/audit/direct-env-runtime-guard.shs --working`: **`STATUS: PASS direct-env-runtime-guard`**
  - `sh scripts/audit/direct-env-runtime-guard.shs --staged`: **`STATUS: PASS direct-env-runtime-guard`**
- **Carbon Library Version Check (`sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`):**
  - All 10 `simple_*` stdlib packs: `UP_TO_DATE`
  - Top-level `use` consolidation updates `iface_sha` in 3 compiler packs (`version_bump_required: 3`: `compiler_front 1.82.0`, `compiler_codegen 2.131.0`, `compiler_driver 1.136.0`; dependent `compiler_hir`, `compiler_mir`, `compiler_interp`: `REBUILD_AND_RELINK`); `config/build/carbon_lib_packs.sdn` left untouched for single-writer coordinator bump.

---

## 4. Perf / Memory / Storage Impact

- **Perf (CPU / Latency):**
  - **Import-edge & invalidation fan-out reduction:** Reduced direct `use` rows across the 7 cleaned hot/aspect/driver/codegen files from **`296 -> 174` (`-41.2%`)** — including **`115 -> 18` (`-84.3%`)** in `#1` import-heavy `parser_stmts.spl`, **`101 -> 84`** in `#20` HIR hotspot `driver_hir_pipeline_lowering.spl`, and **`11 -> 7`** in `bitfield_aop_arch_decls.spl` — avoiding repeated per-row TLDR summary/export-table scans and severing **7 false cross-module invalidation edges** (`compiler.frontend.frontend`, `2x compiler.common.diagnostics.span`, `lexer`, `parser_expr`, `parser_stmts`, `parser_cli`).
  - **Macro & Aspect pass microbenchmark (`rust_seed` interpreter, 24 chained macros + 96 invocations + 120 import bindings x15 iterations; compound boolean AOP selector x200 iterations):**
    - `macro_reference_projector` 15x batch: `24,007 ms -> 23,577 ms` (`-430 ms`), with bit-identical `surface_digest` (`sha256:6448dfc14202ccffdb27358fb4f247f466674055e3be295c46d0d5e112936df8`) and `candidate_root` (`sha256:8a89b77974bf0bff328b3de6e7446687fc576586a73eeebe32bfaed031d58ed7`).
    - `pointcut_selector_parse_v1` 200x batch: `1,023 ms -> 989 ms` (`-34 ms`, `-3.3%`), with bit-identical `selector_digest` (`sha256:a1c5569042cdc8a285e185db44756cf8f2e3667f5afb0771db957535ba8160f1`).
- **Memory (RSS / Allocations):**
  - Peak RSS across the primary import-edge, macro, and aspect unit suites remained flat at **`150,728 – 151,404 KiB`** (`~147.2 – 147.9 MiB`); full before/after `bench_758` RSS was unchanged within noise (`734,088 KiB` baseline vs `734,888 KiB` after, `+0.11%`). `_KeyCtxV1.local_entries` holds only the `<=256` active `MacroDefinitionEntryV1` structs already allocated by `_project_active_v1` and releases them at function return (no global caches or unbounded tables).
- **Storage (Disk / Cache Footprint):**
  - Net source size across modified compiler `.spl` files decreased by ~4.3 KiB (`-103` net lines of duplicated `use` declarations); `0 B` temp or build artifacts left in worktree or `/tmp`.
